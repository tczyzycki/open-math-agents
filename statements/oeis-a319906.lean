import Mathlib

/-!
# A319906: Number of prime numbers of the form k^2 + k + 41 below 10^n.

Source: https://oeis.org/A319906
Hardy-Littlewood constant A221712: https://oeis.org/A221712
Credit: @tczyzycki

Conjecture (Hardy and Littlewood, Conjecture F, 1923):
`a(n) ~ 2 * C * 10^(n / 2) / (n * log 10)` as `n → ∞`, where
`C = ∏_{p > 2 prime} (1 - (-163 / p) / (p - 1)) ≈ 3.31977317747...`
is the Hardy-Littlewood constant for `x^2 + x + 41` (A221712).

Note: the Euler product for `C` converges conditionally in prime order (so it is defined as
`limUnder Filter.atTop` of the partial products over odd primes `3 ≤ p ≤ N`), and
`jacobiSym (-163 : ℤ) p` agrees with the Legendre symbol `(-163 / p)` for every odd prime `p`.
-/

namespace OMA.S_oeis_a319906

/-- `A319906(n)`: the number of natural numbers `k` such that `k^2 + k + 41` is prime and
    strictly less than `10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun k =>
    k ^ 2 + k + 41 < 10 ^ n ∧ (k ^ 2 + k + 41).Prime).card

/-- The partial Euler product up to `N` for the Hardy-Littlewood constant A221712 of
    `x^2 + x + 41` (discriminant `-163`). -/
noncomputable def partialHLProd (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
    (1 - (jacobiSym (-163 : ℤ) p : ℝ) / ((p : ℝ) - 1))

/-- The Hardy-Littlewood constant `C ≈ 3.31977317747...` (A221712) for `x^2 + x + 41`. -/
noncomputable def hardyLittlewoodC : ℝ :=
  Filter.limUnder Filter.atTop partialHLProd

/-- Hardy and Littlewood's Conjecture F for `k^2 + k + 41`:
    `a(n) ~ 2 * C * 10^(n / 2) / (n * log 10)` as `n → ∞`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ =>
        (a n : ℝ) /
          (2 * hardyLittlewoodC * (10 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) * Real.log 10)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a319906

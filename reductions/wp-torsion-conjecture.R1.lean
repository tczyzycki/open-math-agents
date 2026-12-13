import OMAStatements.S_wp_torsion_conjecture

/-!
# Reduction of the Torsion Conjecture to Prime-Order, Primary-Exponent, and n-Torsion Bounds

Splits `OMA.S_wp_torsion_conjecture.main` (uniform boundedness of rational torsion on
`g`-dimensional abelian varieties over a fixed number field `K`) into the three classical
components of the theory, stated cleanly at universe level `Type`:

* `H1` (Merel-type prime-order bound): for each number field `K : Type` and dimension `g`,
  there is a uniform prime cutoff `P` such that no `g`-dimensional proper geometrically
  integral group scheme `A / K` admits a `K`-rational point of prime order `p > P`.
* `H2` (Manin-type `p`-primary exponent bound): for each `K : Type`, `g`, and prime `p`,
  there is a uniform exponent `e` such that every `K`-rational point of `p`-power order on
  `A` is killed by `p ^ e`.
* `H3` (classical `n`-torsion cardinality bound, Mumford): for each `K : Type`, `g`, and
  `n > 0`, the `n`-torsion subset of `A(K)` has cardinality at most `n ^ (2 * g)`.

To bridge the universe-polymorphic target (`K : Type u`) down to the `Type 0` hypotheses, we
construct a fully faithful, pullback-preserving universe-lifting functor
`uliftScheme : Scheme.{0} ⥤ Scheme.{u}`, prove that every proper geometrically integral
scheme over a number field `K : Type u` has `Small.{0}` underlying topological space and
`Small.{0}` rings of sections, construct an isomorphic `Type 0` model `A₀ / K₀` reflecting
`IsProper`, `GeometricallyIntegral`, `topologicalKrullDim`, and `GrpObj` (with isomorphic
groups of rational points), and combine `H1`, `H2`, and `H3` via a non-commutative global
exponent lemma.
-/

namespace OMA.R_wp_torsion_conjecture_R1

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- Merel-type uniform prime-order bound: no `K`-rational point of prime order `p > P`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ),
    ∃ P : ℕ,
      ∀ (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
        [IsProper A.hom] [GeometricallyIntegral A.hom],
        topologicalKrullDim A.left = (g : WithBot ℕ∞) →
        ∀ (p : ℕ), Nat.Prime p → P < p →
          ∀ (x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A),
            x ^ p = 1 → x = 1

/-- Manin-type uniform `p`-primary exponent bound: every `p`-power torsion point is killed by
`p ^ e`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (p : ℕ),
    Nat.Prime p →
    ∃ e : ℕ,
      ∀ (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
        [IsProper A.hom] [GeometricallyIntegral A.hom],
        topologicalKrullDim A.left = (g : WithBot ℕ∞) →
        ∀ (x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A) (k : ℕ),
          x ^ (p ^ k) = 1 → x ^ (p ^ e) = 1

/-- Classical `n`-torsion cardinality bound: a `g`-dimensional abelian variety over `K` has at
most `n ^ (2 * g)` rational `n`-torsion points. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (n : ℕ),
    0 < n →
    ∀ (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
      [IsProper A.hom] [GeometricallyIntegral A.hom],
      topologicalKrullDim A.left = (g : WithBot ℕ∞) →
      ({x : (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A) | x ^ n = 1} : Set _).encard
        ≤ ((n ^ (2 * g) : ℕ) : ℕ∞)

section Helpers

open CategoryTheory.Limits TopologicalSpace Opposite

universe u

/-- Universe-lifting functor on commutative rings from `Type 0` to `Type u`. -/
private noncomputable def uliftCommRing : CommRingCat.{0} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (ULift.{u} R)
  map f := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id R := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

private lemma uliftCommRing_map_apply {R S : CommRingCat.{0}} (f : R ⟶ S) (x : ULift.{u} R) :
    uliftCommRing.{u}.map f x = ULift.up (f x.down) := rfl

private noncomputable def uliftCommRingFullyFaithful :
    uliftCommRing.{u}.FullyFaithful where
  preimage {R S} g :=
    CommRingCat.ofHom (ULift.ringEquiv.toRingHom.comp (g.hom.comp ULift.ringEquiv.symm.toRingHom))
  map_preimage {R S} g := by
    ext x
    cases x
    rfl
  preimage_map {R S} f := by
    ext x
    rfl

private instance : uliftCommRing.{u}.Full := uliftCommRingFullyFaithful.full
private instance : uliftCommRing.{u}.Faithful := uliftCommRingFullyFaithful.faithful

private lemma isUnit_iff_of_ringEquiv {R : Type*} {S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : R) : IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩

private lemma isLocalHom_of_isIso {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso f] :
    IsLocalHom f.hom :=
  ⟨fun a ha => by
    have h1 : IsUnit ((inv f).hom (f.hom a)) := ha.map (inv f).hom
    have h2 : (inv f).hom (f.hom a) = a := by
      change (f ≫ inv f) a = a
      simp
    rwa [h2] at h1⟩

private lemma isLocalHom_uliftCommRing {R S : CommRingCat.{0}} (f : R ⟶ S)
    [hf : IsLocalHom f.hom] : IsLocalHom (uliftCommRing.{u}.map f).hom :=
  ⟨fun a ha => by
    have ha' : IsUnit (f.hom a.down) :=
      (isUnit_iff_of_ringEquiv (ULift.ringEquiv.{0, u} (R := S))
        ((uliftCommRing.{u}.map f).hom a)).mpr ha
    have hu : IsUnit a.down := hf.map_nonunit a.down ha'
    exact (isUnit_iff_of_ringEquiv (ULift.ringEquiv.{0, u} (R := R)) a).mp hu⟩

/-- `uliftCommRing` commutes with the forgetful functor to `Type`. -/
private noncomputable def uliftCommRingForgetIso :
    uliftCommRing.{u} ⋙ forget CommRingCat.{u} ≅
      forget CommRingCat.{0} ⋙ CategoryTheory.uliftFunctor.{u, 0} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

private instance : PreservesLimitsOfSize.{0, 0} uliftCommRing.{u} := by
  constructor
  intro J _
  constructor
  intro F
  have _ : ReflectsLimit (F ⋙ uliftCommRing.{u}) (forget CommRingCat.{u}) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  have _ : PreservesLimit F (forget CommRingCat.{0} ⋙ CategoryTheory.uliftFunctor.{u, 0}) :=
    inferInstance
  have _ : PreservesLimit F (uliftCommRing.{u} ⋙ forget CommRingCat.{u}) :=
    preservesLimit_of_natIso F uliftCommRingForgetIso.symm
  exact preservesLimit_of_reflects_of_preserves uliftCommRing.{u} (forget CommRingCat.{u})

private instance : PreservesFilteredColimitsOfSize.{0, 0} uliftCommRing.{u} := by
  constructor
  intro J _ _
  constructor
  intro F
  have _ : PreservesColimit (F ⋙ uliftCommRing.{u}) (forget CommRingCat.{u}) :=
    preservesColimit_of_preserves_colimit_cocone
      (CommRingCat.FilteredColimits.colimitCoconeIsColimit.{0, u} (F ⋙ uliftCommRing.{u}))
      (Types.TypeMax.colimitCoconeIsColimit ((F ⋙ uliftCommRing.{u}) ⋙ forget CommRingCat.{u}))
  have _ : ReflectsColimit (F ⋙ uliftCommRing.{u}) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  have _ : PreservesColimit F (forget CommRingCat.{0} ⋙ CategoryTheory.uliftFunctor.{u, 0}) :=
    inferInstance
  have _ : PreservesColimit F (uliftCommRing.{u} ⋙ forget CommRingCat.{u}) :=
    preservesColimit_of_natIso F uliftCommRingForgetIso.symm
  exact preservesColimit_of_reflects_of_preserves uliftCommRing.{u} (forget CommRingCat.{u})

/-- Order isomorphism between opens of `ULift X` and opens of `X`. -/
private noncomputable def uliftOpensEquiv (X : TopCat.{0}) :
    Opens (TopCat.of (ULift.{u} X)) ≃o Opens X where
  toFun U := ⟨Homeomorph.ulift.symm ⁻¹' U.1, U.2.preimage Homeomorph.ulift.symm.continuous⟩
  invFun V := ⟨Homeomorph.ulift ⁻¹' V.1, V.2.preimage Homeomorph.ulift.continuous⟩
  left_inv U := by
    ext x
    cases x
    rfl
  right_inv V := by
    ext x
    rfl
  map_rel_iff' := by
    intro U V
    constructor
    · intro h x hx
      cases x with
      | up x => exact h hx
    · intro h x hx
      exact h hx

/-- Functor `Opens (ULift X) ⥤ Opens X` with definitional object action. -/
private noncomputable def uliftOpensFunctor (X : TopCat.{0}) :
    Opens (TopCat.of (ULift.{u} X)) ⥤ Opens X where
  obj U := uliftOpensEquiv.{u} X U
  map f := homOfLE ((uliftOpensEquiv.{u} X).monotone f.le)

/-- Lifted presheaf on `TopCat.of (ULift X)`. -/
private noncomputable def uliftPresheaf {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) :
    TopCat.Presheaf CommRingCat.{u} (TopCat.of (ULift.{u} X)) :=
  (uliftOpensFunctor.{u} X).op ⋙ F ⋙ uliftCommRing.{u}

private lemma uliftPresheaf_isSheaf {X : TopCat.{0}} {F : TopCat.Presheaf CommRingCat.{0} X}
    (hF : F.IsSheaf) : (uliftPresheaf.{u} F).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover] at hF ⊢
  intro I U
  let e := uliftOpensEquiv.{u} X
  let I₀ : Type 0 := Set.range (fun i : I => e (U i))
  let U₀ : I₀ → Opens X := Subtype.val
  have hsup : iSup U₀ = e (iSup U) := by
    apply le_antisymm
    · refine iSup_le ?_
      rintro ⟨V, i, rfl⟩
      exact e.monotone (le_iSup U i)
    · rw [map_iSup]
      exact iSup_le fun i => le_iSup U₀ ⟨e (U i), i, rfl⟩
  let eqv : TopCat.Presheaf.SheafCondition.OpensLeCover U ≌
      TopCat.Presheaf.SheafCondition.OpensLeCover U₀ :=
    { functor :=
        { obj := fun V => ⟨e V.obj, by
            obtain ⟨i, hi⟩ := V.property
            exact ⟨⟨e (U i), i, rfl⟩, e.monotone hi⟩⟩
          map := fun f => ⟨(e.monotone f.hom.le).hom⟩ }
      inverse :=
        { obj := fun V => ⟨e.symm V.obj, by
            obtain ⟨⟨_, i, rfl⟩, hi⟩ := V.property
            exact ⟨i, (e.symm_apply_le).mpr hi⟩⟩
          map := fun f => ⟨(e.symm.monotone f.hom.le).hom⟩ }
      unitIso := NatIso.ofComponents (fun V => Iso.mk
        ⟨(le_of_eq (e.symm_apply_apply V.obj).symm).hom⟩
        ⟨(le_of_eq (e.symm_apply_apply V.obj)).hom⟩)
      counitIso := NatIso.ofComponents (fun V => Iso.mk
        ⟨(le_of_eq (e.apply_symm_apply V.obj)).hom⟩
        ⟨(le_of_eq (e.apply_symm_apply V.obj).symm).hom⟩) }
  have hlim₀ : Nonempty (IsLimit (F.mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U₀).op)) :=
    hF U₀
  have hlim₁ : IsLimit ((F ⋙ uliftCommRing.{u}).mapCone
      (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U₀).op) :=
    isLimitOfPreserves uliftCommRing.{u} hlim₀.some
  refine ⟨?_⟩
  let cU := (uliftPresheaf.{u} F).mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U).op
  let cU₀ := (F ⋙ uliftCommRing.{u}).mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U₀).op
  let cWhisk := (Cone.whiskering eqv.functor.op).obj cU₀
  have hlim₂ : IsLimit cWhisk := IsLimit.whiskerEquivalence hlim₁ eqv.op
  refine IsLimit.ofIsoLimit hlim₂ ?_
  refine Cone.ext ((F ⋙ uliftCommRing.{u}).mapIso (eqToIso (congrArg op hsup))) ?_
  intro V
  have hmap : ∀ {A B C : (Opens X)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C),
      uliftCommRing.{u}.map (F.map h) =
        uliftCommRing.{u}.map (F.map f) ≫ uliftCommRing.{u}.map (F.map g) := by
    intro A B C f g h
    rw [← uliftCommRing.{u}.map_comp, ← F.map_comp]
    congr 2
  exact hmap _ _ _

/-- Natural stalk isomorphism for `uliftPresheaf`. -/
private noncomputable def uliftPresheafStalkIso {X : TopCat.{0}}
    (F : TopCat.Presheaf CommRingCat.{0} X) (x : ULift.{u} X) :
    (uliftPresheaf.{u} F).stalk x ≅ uliftCommRing.{u}.obj (F.stalk x.down) := by
  let e := uliftOpensEquiv.{u} X
  let eqv : OpenNhds x ≌ OpenNhds x.down :=
    { functor :=
        { obj := fun U => ⟨e U.1, U.2⟩
          map := fun f => homOfLE (e.monotone f.le) }
      inverse :=
        { obj := fun V => ⟨e.symm V.1, V.2⟩
          map := fun f => homOfLE (e.symm.monotone f.le) }
      unitIso := NatIso.ofComponents (fun U => Iso.mk
        (homOfLE (show U.1 ≤ e.symm (e U.1) from le_of_eq (e.symm_apply_apply U.1).symm))
        (homOfLE (show e.symm (e U.1) ≤ U.1 from le_of_eq (e.symm_apply_apply U.1))))
      counitIso := NatIso.ofComponents (fun V => Iso.mk
        (homOfLE (show e (e.symm V.1) ≤ V.1 from le_of_eq (e.apply_symm_apply V.1)))
        (homOfLE (show V.1 ≤ e (e.symm V.1) from le_of_eq (e.apply_symm_apply V.1).symm))) }
  have hcolim₀ : IsColimit (colimit.cocone ((OpenNhds.inclusion x.down).op ⋙ F)) :=
    colimit.isColimit _
  have hcolim₁ : IsColimit (uliftCommRing.{u}.mapCocone
      (colimit.cocone ((OpenNhds.inclusion x.down).op ⋙ F))) :=
    isColimitOfPreserves uliftCommRing.{u} hcolim₀
  let hcolim₂ : IsColimit ((Cocone.whiskering eqv.functor.op).obj
      (uliftCommRing.{u}.mapCocone (colimit.cocone ((OpenNhds.inclusion x.down).op ⋙ F)))) :=
    IsColimit.whiskerEquivalence hcolim₁ eqv.op
  exact colimit.isoColimitCocone ⟨_, hcolim₂⟩

private lemma uliftPresheafStalkIso_germ {X : TopCat.{0}}
    (F : TopCat.Presheaf CommRingCat.{0} X) (x : ULift.{u} X)
    (U : Opens (TopCat.of (ULift.{u} X))) (hx : x ∈ U) :
    (uliftPresheaf.{u} F).germ U x hx ≫ (uliftPresheafStalkIso.{u} F x).hom =
      uliftCommRing.{u}.map (F.germ (uliftOpensEquiv.{u} X U) x.down hx) := by
  let U' : OpenNhds x := ⟨U, hx⟩
  exact colimit.isoColimitCocone_ι_hom (F := (OpenNhds.inclusion x).op ⋙ uliftPresheaf.{u} F) _ (op U')

private noncomputable def uliftTopMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.of (ULift.{u} X) ⟶ TopCat.of (ULift.{u} Y) :=
  TopCat.ofHom ⟨fun x => ULift.up (f x.down),
    Homeomorph.ulift.symm.continuous.comp (f.hom.continuous.comp Homeomorph.ulift.continuous)⟩

private noncomputable abbrev uliftPresheafedObj (X : LocallyRingedSpace.{0}) :
    PresheafedSpace CommRingCat.{u} where
  carrier := TopCat.of (ULift.{u} X.carrier)
  presheaf := uliftPresheaf.{u} X.presheaf

private noncomputable def uliftPresheafedMap {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) :
    uliftPresheafedObj.{u} X ⟶ uliftPresheafedObj.{u} Y where
  base := uliftTopMap.{u} f.base
  c :=
    { app := fun U => uliftCommRing.{u}.map (f.c.app (op (uliftOpensEquiv.{u} Y.carrier U.unop)))
      naturality := fun U V i => by
        ext s
        have h := ConcreteCategory.congr_hom
          (f.c.naturality (op (homOfLE ((uliftOpensEquiv.{u} Y.carrier).monotone i.unop.le)))) s.down
        exact congrArg ULift.up h }

private lemma uliftPresheafedMap_stalkMap {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y)
    (x : ULift.{u} X.carrier) :
    (uliftPresheafedMap.{u} f).stalkMap x ≫ (uliftPresheafStalkIso.{u} X.presheaf x).hom =
      (uliftPresheafStalkIso.{u} Y.presheaf (ULift.up (f.base x.down))).hom ≫
        uliftCommRing.{u}.map (f.stalkMap x.down) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  have h1 := PresheafedSpace.stalkMap_germ (uliftPresheafedMap.{u} f) U x hU
  have h2 : (uliftPresheaf.{u} Y.presheaf).germ U ((uliftPresheafedMap.{u} f).base x) hU ≫
      (uliftPresheafedMap.{u} f).stalkMap x ≫ (uliftPresheafStalkIso.{u} X.presheaf x).hom =
      (uliftPresheafedMap.{u} f).c.app (op U) ≫
        ((uliftPresheaf.{u} X.presheaf).germ ((Opens.map (uliftPresheafedMap.{u} f).base).obj U) x hU ≫
          (uliftPresheafStalkIso.{u} X.presheaf x).hom) := by
    rw [← Category.assoc, h1, Category.assoc]
  have h2b : (uliftPresheafedMap.{u} f).c.app (op U) ≫
        ((uliftPresheaf.{u} X.presheaf).germ ((Opens.map (uliftPresheafedMap.{u} f).base).obj U) x hU ≫
          (uliftPresheafStalkIso.{u} X.presheaf x).hom) =
      (uliftPresheafedMap.{u} f).c.app (op U) ≫
        uliftCommRing.{u}.map (X.presheaf.germ
          (uliftOpensEquiv.{u} X.carrier ((Opens.map (uliftPresheafedMap.{u} f).base).obj U)) x.down hU) :=
    congrArg ((uliftPresheafedMap.{u} f).c.app (op U) ≫ ·)
      (uliftPresheafStalkIso_germ.{u} X.presheaf x _ hU)
  have h3 : (uliftPresheaf.{u} Y.presheaf).germ U (ULift.up (f.base x.down)) hU ≫
      (uliftPresheafStalkIso.{u} Y.presheaf (ULift.up (f.base x.down))).hom ≫
      uliftCommRing.{u}.map (f.stalkMap x.down) =
      uliftCommRing.{u}.map (Y.presheaf.germ (uliftOpensEquiv.{u} Y.carrier U) (f.base x.down) hU) ≫
      uliftCommRing.{u}.map (f.stalkMap x.down) := by
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (uliftPresheafStalkIso_germ.{u} Y.presheaf (ULift.up (f.base x.down)) U hU)
  refine (h2.trans h2b).trans (Eq.trans ?_ h3.symm)
  ext s
  have h4 := ConcreteCategory.congr_hom
    (PresheafedSpace.stalkMap_germ f.toHom (uliftOpensEquiv.{u} Y.carrier U) x.down hU) s.down
  exact congrArg ULift.up h4.symm

private lemma lrs_hom_ext_heq {X Y : LocallyRingedSpace.{u}} (α β : X ⟶ Y)
    (w : α.base = β.base) (h : ∀ U : (Opens Y.carrier)ᵒᵖ, HEq (α.c.app U) (β.c.app U)) :
    α = β := by
  rcases α with ⟨⟨b1, c1⟩, p1⟩
  rcases β with ⟨⟨b2, c2⟩, p2⟩
  dsimp at w h
  subst w
  have hc : c1 = c2 := NatTrans.ext (funext fun U => eq_of_heq (h U))
  subst hc
  rfl

/-- Universe-lifting functor on `LocallyRingedSpace`. -/
private noncomputable def uliftLRS : LocallyRingedSpace.{0} ⥤ LocallyRingedSpace.{u} where
  obj X :=
    { toPresheafedSpace := uliftPresheafedObj.{u} X
      IsSheaf := uliftPresheaf_isSheaf.{u} X.IsSheaf
      isLocalRing := fun x => by
        have e1 : (uliftPresheaf.{u} X.presheaf).stalk x ≃+* ULift.{u} (X.presheaf.stalk x.down) :=
          (uliftPresheafStalkIso.{u} X.presheaf x).commRingCatIsoToRingEquiv
        have e2 : ULift.{u} (X.presheaf.stalk x.down) ≃+* X.presheaf.stalk x.down :=
          ULift.ringEquiv
        exact (e1.trans e2).symm.isLocalRing }
  map {X Y} f :=
    { toHom := uliftPresheafedMap.{u} f
      prop := fun x => by
        let x' : ULift.{u} X.carrier := x
        have hcomm := uliftPresheafedMap_stalkMap.{u} f x'
        have _ : IsLocalHom (f.stalkMap x'.down).hom := f.prop x'.down
        have _ : IsLocalHom (uliftCommRing.{u}.map (f.stalkMap x'.down)).hom :=
          isLocalHom_uliftCommRing (f.stalkMap x'.down)
        have _ : IsLocalHom (uliftPresheafStalkIso.{u} Y.presheaf (ULift.up (f.base x'.down))).hom.hom :=
          isLocalHom_of_isIso _
        have _ : IsLocalHom (uliftPresheafStalkIso.{u} X.presheaf x').inv.hom :=
          isLocalHom_of_isIso _
        have hEq :
            (uliftPresheafedMap.{u} f).stalkMap x' =
            (uliftPresheafStalkIso.{u} Y.presheaf (ULift.up (f.base x'.down))).hom ≫
              uliftCommRing.{u}.map (f.stalkMap x'.down) ≫
              (uliftPresheafStalkIso.{u} X.presheaf x').inv := by
          have h1 : (uliftPresheafedMap.{u} f).stalkMap x' =
              ((uliftPresheafedMap.{u} f).stalkMap x' ≫
                (uliftPresheafStalkIso.{u} X.presheaf x').hom) ≫
                (uliftPresheafStalkIso.{u} X.presheaf x').inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          exact h1.trans ((congrArg (· ≫ _) hcomm).trans (Category.assoc ..))
        change IsLocalHom ((uliftPresheafedMap.{u} f).stalkMap x').hom
        rw [hEq]
        change IsLocalHom (((uliftPresheafStalkIso.{u} X.presheaf x').inv.hom.comp
          (uliftCommRing.{u}.map (f.stalkMap x'.down)).hom).comp
          (uliftPresheafStalkIso.{u} Y.presheaf (ULift.up (f.base x'.down))).hom.hom)
        infer_instance }
  map_id X := by
    refine lrs_hom_ext_heq _ _ (by ext x; cases x; rfl) (fun U => ?_)
    rcases U with ⟨U⟩
    change HEq (uliftCommRing.{u}.map (𝟙 (X.presheaf.obj (op (uliftOpensEquiv.{u} X.carrier U)))))
      (𝟙 ((uliftPresheaf.{u} X.presheaf).obj (op U)))
    rw [uliftCommRing.{u}.map_id]
    exact HEq.rfl
  map_comp f g := by
    refine lrs_hom_ext_heq _ _ (by ext x; rfl) (fun U => ?_)
    exact HEq.rfl

private noncomputable def uliftLRSFullyFaithful :
    uliftLRS.{u}.FullyFaithful where
  preimage {X Y} g :=
    let baseMap : X.toTopCat ⟶ Y.toTopCat :=
      TopCat.ofHom ⟨fun x => (g.base (ULift.up x)).down,
        Homeomorph.ulift.continuous.comp (g.base.hom.continuous.comp Homeomorph.ulift.symm.continuous)⟩
    let pHom : X.toPresheafedSpace ⟶ Y.toPresheafedSpace :=
      { base := baseMap
        c :=
          { app := fun U => uliftCommRingFullyFaithful.{u}.preimage
              (g.c.app (op ((uliftOpensEquiv.{u} Y.carrier).symm U.unop)))
            naturality := fun U V i => by
              ext s
              have hnat := ConcreteCategory.congr_hom
                (g.c.naturality (op (homOfLE ((uliftOpensEquiv.{u} Y.carrier).symm.monotone i.unop.le))))
                (ULift.up s)
              exact congrArg ULift.down hnat } }
    { toHom := pHom
      prop := fun x => by
        let ux : ULift.{u} X.carrier := ULift.up x
        let uy : ULift.{u} Y.carrier := g.base ux
        let isoY : (uliftPresheaf.{u} Y.presheaf).stalk uy ≅
            uliftCommRing.{u}.obj (Y.presheaf.stalk uy.down) :=
          uliftPresheafStalkIso.{u} Y.presheaf uy
        let isoX : (uliftPresheaf.{u} X.presheaf).stalk ux ≅
            uliftCommRing.{u}.obj (X.presheaf.stalk x) :=
          uliftPresheafStalkIso.{u} X.presheaf ux
        let gStalk : (uliftPresheaf.{u} Y.presheaf).stalk uy ⟶ (uliftPresheaf.{u} X.presheaf).stalk ux :=
          g.stalkMap ux
        have hcomm : isoY.hom ≫ uliftCommRing.{u}.map (pHom.stalkMap x) = gStalk ≫ isoX.hom := by
          apply TopCat.Presheaf.stalk_hom_ext
          intro U hU
          have hg := PresheafedSpace.stalkMap_germ g.toHom U ux hU
          have hL : (uliftPresheaf.{u} Y.presheaf).germ U uy hU ≫ isoY.hom ≫
              uliftCommRing.{u}.map (pHom.stalkMap x) =
              uliftCommRing.{u}.map (Y.presheaf.germ (uliftOpensEquiv.{u} Y.carrier U) uy.down hU) ≫
              uliftCommRing.{u}.map (pHom.stalkMap x) := by
            rw [← Category.assoc]
            exact congrArg (· ≫ _) (uliftPresheafStalkIso_germ.{u} Y.presheaf uy U hU)
          have hR : (uliftPresheaf.{u} Y.presheaf).germ U uy hU ≫ gStalk ≫ isoX.hom =
              g.c.app (op U) ≫
              uliftCommRing.{u}.map (X.presheaf.germ
                (uliftOpensEquiv.{u} X.carrier ((Opens.map g.base).obj U)) x hU) := by
            have hR1 : (uliftPresheaf.{u} Y.presheaf).germ U uy hU ≫ gStalk ≫ isoX.hom =
                ((uliftPresheaf.{u} Y.presheaf).germ U uy hU ≫ gStalk) ≫ isoX.hom :=
              (Category.assoc ..).symm
            have hR2 : ((uliftPresheaf.{u} Y.presheaf).germ U uy hU ≫ gStalk) ≫ isoX.hom =
                (g.c.app (op U) ≫ (uliftPresheaf.{u} X.presheaf).germ ((Opens.map g.base).obj U) ux hU) ≫
                isoX.hom := congrArg (· ≫ isoX.hom) hg
            have hR3 : (g.c.app (op U) ≫
                (uliftPresheaf.{u} X.presheaf).germ ((Opens.map g.base).obj U) ux hU) ≫ isoX.hom =
                g.c.app (op U) ≫
                ((uliftPresheaf.{u} X.presheaf).germ ((Opens.map g.base).obj U) ux hU ≫ isoX.hom) :=
              Category.assoc ..
            exact hR1.trans (hR2.trans (hR3.trans
              (congrArg (g.c.app (op U) ≫ ·) (uliftPresheafStalkIso_germ.{u} X.presheaf ux _ hU))))
          rw [hL, hR]
          ext s
          have h1 := ConcreteCategory.congr_hom
            (PresheafedSpace.stalkMap_germ pHom (uliftOpensEquiv.{u} Y.carrier U) x hU) s.down
          have hU' : (uliftOpensEquiv.{u} Y.carrier).symm (uliftOpensEquiv.{u} Y.carrier U) = U :=
            (uliftOpensEquiv.{u} Y.carrier).symm_apply_apply U
          have h2 : ((uliftCommRing.{u}.map (pHom.c.app (op (uliftOpensEquiv.{u} Y.carrier U)))) s) =
              (g.c.app (op ((uliftOpensEquiv.{u} Y.carrier).symm (uliftOpensEquiv.{u} Y.carrier U)))) s :=
            ConcreteCategory.congr_hom (uliftCommRingFullyFaithful.{u}.map_preimage _) s
          have hU2 : uliftOpensEquiv.{u} X.carrier ((Opens.map g.base).obj U) =
              (Opens.map baseMap).obj (uliftOpensEquiv.{u} Y.carrier U) := by
            ext z
            rfl
          have h3 : (g.c.app (op U) s).down = (pHom.c.app (op (uliftOpensEquiv.{u} Y.carrier U))) s.down := by
            have := congrArg ULift.down h2
            cases hU'
            exact this.symm
          change ULift.up ((Y.presheaf.germ (uliftOpensEquiv.{u} Y.carrier U) uy.down hU ≫
              pHom.stalkMap x) s.down) =
            ULift.up (X.presheaf.germ (uliftOpensEquiv.{u} X.carrier ((Opens.map g.base).obj U)) x hU
              (g.c.app (op U) s).down)
          apply congrArg ULift.up
          refine h1.trans ?_
          change X.presheaf.germ ((Opens.map baseMap).obj (uliftOpensEquiv.{u} Y.carrier U)) x hU
              (pHom.c.app (op (uliftOpensEquiv.{u} Y.carrier U)) s.down) = _
          rw [← h3]
          cases hU2
          rfl
        have hEq : uliftCommRing.{u}.map (pHom.stalkMap x) = isoY.inv ≫ gStalk ≫ isoX.hom := by
          rw [← hcomm, Iso.inv_hom_id_assoc]
        have _ : IsLocalHom gStalk.hom := g.prop ux
        have _ : IsLocalHom isoY.inv.hom := isLocalHom_of_isIso _
        have _ : IsLocalHom isoX.hom.hom := isLocalHom_of_isIso _
        have hloc : IsLocalHom (uliftCommRing.{u}.map (pHom.stalkMap x)).hom := by
          rw [hEq]
          change IsLocalHom ((isoX.hom.hom.comp gStalk.hom).comp isoY.inv.hom)
          infer_instance
        constructor
        intro a ha
        have ha' : IsUnit ((uliftCommRing.{u}.map (pHom.stalkMap x)).hom (ULift.up a)) :=
          (isUnit_iff_of_ringEquiv (ULift.ringEquiv.{0, u} (R := X.presheaf.stalk x))
            (ULift.up (pHom.stalkMap x a))).mp ha
        have hu : IsUnit (ULift.up a) := hloc.map_nonunit (ULift.up a) ha'
        exact (isUnit_iff_of_ringEquiv (ULift.ringEquiv.{0, u} (R := Y.presheaf.stalk (baseMap x)))
          (ULift.up a)).mpr hu }
  map_preimage {X Y} g := by
    refine lrs_hom_ext_heq _ _ (by ext x; cases x; rfl) (fun U => ?_)
    rcases U with ⟨U⟩
    have hU : (uliftOpensEquiv.{u} Y.carrier).symm (uliftOpensEquiv.{u} Y.carrier U) = U :=
      (uliftOpensEquiv.{u} Y.carrier).symm_apply_apply U
    have h1 : uliftCommRing.{u}.map (uliftCommRingFullyFaithful.{u}.preimage
        (g.c.app (op ((uliftOpensEquiv.{u} Y.carrier).symm (uliftOpensEquiv.{u} Y.carrier U))))) =
        g.c.app (op ((uliftOpensEquiv.{u} Y.carrier).symm (uliftOpensEquiv.{u} Y.carrier U))) :=
      uliftCommRingFullyFaithful.{u}.map_preimage _
    refine (heq_of_eq h1).trans ?_
    cases hU
    exact HEq.rfl
  preimage_map {X Y} f := by
    refine lrs_hom_ext_heq _ _ (by ext x; rfl) (fun U => ?_)
    rcases U with ⟨U⟩
    have hU : uliftOpensEquiv.{u} Y.carrier ((uliftOpensEquiv.{u} Y.carrier).symm U) = U :=
      (uliftOpensEquiv.{u} Y.carrier).apply_symm_apply U
    have h1 : uliftCommRingFullyFaithful.{u}.preimage (uliftCommRing.{u}.map
        (f.c.app (op (uliftOpensEquiv.{u} Y.carrier ((uliftOpensEquiv.{u} Y.carrier).symm U))))) =
        f.c.app (op (uliftOpensEquiv.{u} Y.carrier ((uliftOpensEquiv.{u} Y.carrier).symm U))) :=
      uliftCommRingFullyFaithful.{u}.preimage_map _
    refine (heq_of_eq h1).trans ?_
    cases hU
    exact HEq.rfl

private instance : uliftLRS.{u}.Full := uliftLRSFullyFaithful.full
private instance : uliftLRS.{u}.Faithful := uliftLRSFullyFaithful.faithful

/-- A morphism of locally ringed spaces whose base is a homeomorphism and whose stalk maps are
isomorphisms is an isomorphism. -/
private lemma lrs_isIso_of_base_and_stalks {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    [IsIso f.base] (hstalk : ∀ x : X, IsIso (f.stalkMap x)) : IsIso f := by
  let h : X.toTopCat ≃ₜ Y.toTopCat := TopCat.homeoOfIso (asIso f.base)
  let sf : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf := ⟨f.c⟩
  have hst : ∀ y : Y, IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} y).map sf.hom) := by
    intro y
    let x : X := h.symm y
    have hfx : f.base x = y := h.apply_symm_apply y
    have h1 : IsIso (f.stalkMap x) := hstalk x
    have h2 : IsIso (X.presheaf.stalkPushforward CommRingCat.{u} f.base x) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat.{u}
        h.isInducing X.presheaf x
    have h3 : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map sf.hom) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ (X.presheaf.stalkPushforward CommRingCat.{u} f.base x) h2 h1
    rwa [hfx] at h3
  have _ : IsIso sf := (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso sf).mpr hst
  have _ : IsIso f.c := (TopCat.Sheaf.forget CommRingCat.{u} Y.toTopCat).map_isIso sf
  have _ : IsIso (SheafedSpace.forgetToPresheafedSpace.map f.toShHom) :=
    PresheafedSpace.isIso_of_components (f.toHom : X.toPresheafedSpace ⟶ Y.toPresheafedSpace)
  have _ : IsIso (LocallyRingedSpace.forgetToSheafedSpace.map f) :=
    isIso_of_fully_faithful (SheafedSpace.forgetToPresheafedSpace (C := CommRingCat.{u})) f.toShHom
  exact isIso_of_reflects_iso f LocallyRingedSpace.forgetToSheafedSpace

/-- Canonical morphism `uliftLRS (Spec R₀) ⟶ Spec (uliftCommRing R₀)`. -/
private noncomputable def uliftLRSSpecHom (R₀ : CommRingCat.{0}) :
    uliftLRS.{u}.obj (Spec.locallyRingedSpaceObj R₀) ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} R₀)) :=
  (uliftLRS.{u}.obj (Spec.locallyRingedSpaceObj R₀)).toΓSpec ≫
    Spec.locallyRingedSpaceMap (uliftCommRing.{u}.map (StructureSheaf.globalSectionsIso R₀).hom)

private instance uliftLRSSpecHom_isIso (R₀ : CommRingCat.{0}) :
    IsIso (uliftLRSSpecHom.{u} R₀) := by
  let X := uliftLRS.{u}.obj (Spec.locallyRingedSpaceObj R₀)
  let α : CommRingCat.of (ULift.{u} R₀) ⟶ LocallyRingedSpace.Γ.obj (op X) :=
    uliftCommRing.{u}.map (StructureSheaf.globalSectionsIso R₀).hom
  have hbase_eq : ∀ x : X,
      (uliftLRSSpecHom.{u} R₀).base x = PrimeSpectrum.comap ULift.ringEquiv.toRingHom x.down := by
    intro x
    apply PrimeSpectrum.ext
    ext r
    have hmem : r ∈ ((uliftLRSSpecHom.{u} R₀).base x).asIdeal ↔
        α r ∈ (X.toΓSpecFun x).asIdeal := Iff.rfl
    rw [hmem, ← not_iff_not, LocallyRingedSpace.notMem_prime_iff_unit_in_stalk]
    have hgerm : (uliftPresheafStalkIso.{u} (Spec.locallyRingedSpaceObj R₀).presheaf x).hom
        (X.presheaf.Γgerm x (α r)) =
        ULift.up (StructureSheaf.toStalk R₀ x.down r.down) :=
      ConcreteCategory.congr_hom
        (uliftPresheafStalkIso_germ.{u} (Spec.locallyRingedSpaceObj R₀).presheaf x ⊤ trivial) (α r)
    have hIff1 : IsUnit (X.presheaf.Γgerm x (α r)) ↔
        IsUnit (ULift.up (StructureSheaf.toStalk R₀ x.down r.down)) := by
      have htmp := (isUnit_iff_of_ringEquiv
        (uliftPresheafStalkIso.{u} (Spec.locallyRingedSpaceObj R₀).presheaf x).commRingCatIsoToRingEquiv
        (X.presheaf.Γgerm x (α r))).symm
      erw [hgerm] at htmp
      exact htmp
    have hIff2 : IsUnit (ULift.up (StructureSheaf.toStalk R₀ x.down r.down)) ↔
        IsUnit (StructureSheaf.toStalk R₀ x.down r.down) :=
      (isUnit_iff_of_ringEquiv
        (ULift.ringEquiv.{0, u} (R := (Spec.locallyRingedSpaceObj R₀).presheaf.stalk x.down)) _).symm
    let p₀ : PrimeSpectrum R₀ := x.down
    have _ : p₀.asIdeal.IsPrime := p₀.isPrime
    exact hIff1.trans (hIff2.trans (IsLocalization.AtPrime.isUnit_to_map_iff
      ((Spec.structureSheaf R₀).presheaf.stalk p₀) p₀.asIdeal r.down))
  let hspec : PrimeSpectrum R₀ ≃ₜ PrimeSpectrum (ULift.{u} R₀) :=
    { toFun := PrimeSpectrum.comap ULift.ringEquiv.toRingHom
      invFun := PrimeSpectrum.comap ULift.ringEquiv.symm.toRingHom
      left_inv := fun p => by
        apply PrimeSpectrum.ext
        ext a
        rfl
      right_inv := fun p => by
        apply PrimeSpectrum.ext
        ext a
        cases a
        rfl
      continuous_toFun := PrimeSpectrum.continuous_comap _
      continuous_invFun := PrimeSpectrum.continuous_comap _ }
  let hhomeo : X.toTopCat ≃ₜ (Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} R₀))).toTopCat :=
    Homeomorph.ulift.trans hspec
  have hbase_eq' : (uliftLRSSpecHom.{u} R₀).base = (TopCat.isoOfHomeo hhomeo).hom := by
    ext x
    exact hbase_eq x
  have _ : IsIso (uliftLRSSpecHom.{u} R₀).base := by
    rw [hbase_eq']
    infer_instance
  refine lrs_isIso_of_base_and_stalks _ (fun x => ?_)
  let p : PrimeSpectrum (ULift.{u} R₀) := (uliftLRSSpecHom.{u} R₀).base x
  let p₀ : PrimeSpectrum R₀ := x.down
  have hstalk_comp : ∀ r : ULift.{u} R₀,
      (uliftPresheafStalkIso.{u} (Spec.locallyRingedSpaceObj R₀).presheaf x).hom
        ((uliftLRSSpecHom.{u} R₀).stalkMap x (StructureSheaf.toStalk (ULift.{u} R₀) p r)) =
      ULift.up (StructureSheaf.toStalk R₀ p₀ r.down) := by
    intro r
    have hcomp : (uliftLRSSpecHom.{u} R₀).stalkMap x =
        (Spec.locallyRingedSpaceMap α).stalkMap (X.toΓSpec.base x) ≫ X.toΓSpec.stalkMap x :=
      PresheafedSpace.stalkMap.comp X.toΓSpec.toHom (Spec.locallyRingedSpaceMap α).toHom x
    have h1 := ConcreteCategory.congr_hom
      (AlgebraicGeometry.stalkMap_toStalk α (X.toΓSpec.base x)) r
    have h2 := ConcreteCategory.congr_hom
      (LocallyRingedSpace.toStalk_stalkMap_toΓSpec X x) (α r)
    have h3 : (uliftLRSSpecHom.{u} R₀).stalkMap x (StructureSheaf.toStalk (ULift.{u} R₀) p r) =
        X.presheaf.germ ⊤ x trivial (α r) := by
      have h0 : (uliftLRSSpecHom.{u} R₀).stalkMap x (StructureSheaf.toStalk (ULift.{u} R₀) p r) =
          X.toΓSpec.stalkMap x ((Spec.locallyRingedSpaceMap α).stalkMap (X.toΓSpec.base x)
            (StructureSheaf.toStalk (ULift.{u} R₀) p r)) :=
        ConcreteCategory.congr_hom hcomp _
      exact h0.trans ((congrArg (X.toΓSpec.stalkMap x) h1).trans h2)
    have h5 := ConcreteCategory.congr_hom
      (uliftPresheafStalkIso_germ.{u} (Spec.locallyRingedSpaceObj R₀).presheaf x ⊤ trivial) (α r)
    exact (congrArg _ h3).trans h5
  have _ : p.asIdeal.IsPrime := p.isPrime
  have _ : p₀.asIdeal.IsPrime := p₀.isPrime
  let e2 : X.presheaf.stalk x ≃+* (Spec.structureSheaf R₀).presheaf.stalk p₀ :=
    (uliftPresheafStalkIso.{u} (Spec.locallyRingedSpaceObj R₀).presheaf x).commRingCatIsoToRingEquiv.trans
      ULift.ringEquiv
  have hMem : p.asIdeal.primeCompl.map (ULift.ringEquiv.{0, u} (R := R₀)).toMonoidHom =
      p₀.asIdeal.primeCompl := by
    apply Submonoid.ext
    intro r
    simp only [Submonoid.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Ideal.mem_primeCompl_iff] at ha
      dsimp only [p] at ha
      rw [hbase_eq x] at ha
      exact ha
    · intro hr
      refine ⟨ULift.up r, ?_, rfl⟩
      rw [Ideal.mem_primeCompl_iff]
      dsimp only [p]
      rw [hbase_eq x]
      exact hr
  let eLoc : (Spec.structureSheaf (ULift.{u} R₀)).presheaf.stalk p ≃+*
      (Spec.structureSheaf R₀).presheaf.stalk p₀ :=
    IsLocalization.ringEquivOfRingEquiv
      ((Spec.structureSheaf (ULift.{u} R₀)).presheaf.stalk p)
      ((Spec.structureSheaf R₀).presheaf.stalk p₀)
      (M := p.asIdeal.primeCompl)
      (T := p₀.asIdeal.primeCompl)
      (ULift.ringEquiv.{0, u} (R := R₀)) hMem
  let fStalk : (Spec.structureSheaf (ULift.{u} R₀)).presheaf.stalk p →+*
      (Spec.structureSheaf R₀).presheaf.stalk p₀ :=
    e2.toRingHom.comp ((uliftLRSSpecHom.{u} R₀).stalkMap x).hom
  have hmap : fStalk = eLoc.toRingHom := by
    apply IsLocalization.ringHom_ext (M := p.asIdeal.primeCompl)
    ext r
    have h1 := congrArg ULift.down (hstalk_comp r)
    have h2 : eLoc (algebraMap (ULift.{u} R₀) ((Spec.structureSheaf (ULift.{u} R₀)).presheaf.stalk p) r) =
        algebraMap R₀ ((Spec.structureSheaf R₀).presheaf.stalk p₀) r.down :=
      IsLocalization.ringEquivOfRingEquiv_eq hMem r
    exact h1.trans h2.symm
  rw [ConcreteCategory.isIso_iff_bijective]
  have hbij : Function.Bijective (e2 ∘ ((uliftLRSSpecHom.{u} R₀).stalkMap x).hom) := by
    change Function.Bijective fStalk
    rw [hmap]
    exact eLoc.bijective
  exact (e2.bijective.of_comp_iff' _).mp hbij

/-- Restriction of `uliftLRS X` to the lifted open `U` is isomorphic to `uliftLRS (X|_U₀)`. -/
private noncomputable def uliftLRSRestrictIso (X : LocallyRingedSpace.{0}) (U₀ : Opens X.carrier) :
    (uliftLRS.{u}.obj X).restrict ((uliftOpensEquiv.{u} X.carrier).symm U₀).isOpenEmbedding ≅
      uliftLRS.{u}.obj (X.restrict U₀.isOpenEmbedding) := by
  let U : Opens (TopCat.of (ULift.{u} X.carrier)) := (uliftOpensEquiv.{u} X.carrier).symm U₀
  let h : U ≃ₜ ULift.{u} U₀ :=
    { toFun := fun y => ULift.up ⟨y.1.down, y.2⟩
      invFun := fun z => ⟨ULift.up z.down.1, z.down.2⟩
      left_inv := fun y => by
        rcases y with ⟨⟨y⟩, hy⟩
        rfl
      right_inv := fun z => by
        rcases z with ⟨⟨z, hz⟩⟩
        rfl
      continuous_toFun := Homeomorph.ulift.symm.continuous.comp
        ((Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := (Homeomorph.ulift.symm.continuous.comp
        (continuous_subtype_val.comp Homeomorph.ulift.continuous)).subtype_mk _ }
  let baseIso : ((uliftLRS.{u}.obj X).restrict U.isOpenEmbedding).toTopCat ≅
      (uliftLRS.{u}.obj (X.restrict U₀.isOpenEmbedding)).toTopCat :=
    TopCat.isoOfHomeo h
  have hOpen : ∀ V : Opens (uliftLRS.{u}.obj (X.restrict U₀.isOpenEmbedding)).carrier,
      U₀.isOpenEmbedding.functor.obj (uliftOpensEquiv.{u} (X.restrict U₀.isOpenEmbedding).carrier V) =
      uliftOpensEquiv.{u} X.carrier (U.isOpenEmbedding.functor.obj ((Opens.map baseIso.hom).obj V)) := by
    intro V
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hV, rfl⟩
      exact ⟨⟨ULift.up y, hy⟩, hV, rfl⟩
    · rintro ⟨⟨⟨y⟩, hy⟩, hV, hEq⟩
      have : y = x := congrArg ULift.down hEq
      subst this
      exact ⟨⟨y, hy⟩, hV, rfl⟩
  let cIso : (uliftLRS.{u}.obj (X.restrict U₀.isOpenEmbedding)).presheaf ≅
      baseIso.hom _* ((uliftLRS.{u}.obj X).restrict U.isOpenEmbedding).presheaf :=
    NatIso.ofComponents
      (fun V => uliftCommRing.{u}.mapIso (X.presheaf.mapIso (eqToIso (congrArg op (hOpen V.unop)))))
      (fun f => by
        ext s
        have hnat : ∀ {A B C D : (Opens X.carrier)ᵒᵖ} (p : A ⟶ B) (q : B ⟶ D)
            (r : A ⟶ C) (t : C ⟶ D), X.presheaf.map p ≫ X.presheaf.map q =
              X.presheaf.map r ≫ X.presheaf.map t := by
          intro A B C D p q r t
          rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
          congr 1
        exact congrArg ULift.up (ConcreteCategory.congr_hom (hnat _ _ _ _) s.down))
  let pIso : ((uliftLRS.{u}.obj X).restrict U.isOpenEmbedding).toPresheafedSpace ≅
      (uliftLRS.{u}.obj (X.restrict U₀.isOpenEmbedding)).toPresheafedSpace :=
    PresheafedSpace.isoOfComponents baseIso cIso.symm
  exact LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.isoMk pIso)

/-- Universe-lifting functor on `Scheme`. -/
private noncomputable def uliftScheme : Scheme.{0} ⥤ Scheme.{u} where
  obj X :=
    { toLocallyRingedSpace := uliftLRS.{u}.obj X.toLocallyRingedSpace
      local_affine := fun x => by
        obtain ⟨U₀, R₀, ⟨iso₀⟩⟩ := X.local_affine x.down
        let U : OpenNhds x := ⟨(uliftOpensEquiv.{u} X.carrier).symm U₀.1, U₀.2⟩
        refine ⟨U, CommRingCat.of (ULift.{u} R₀), ⟨?_⟩⟩
        exact (uliftLRSRestrictIso.{u} X.toLocallyRingedSpace U₀.1) ≪≫
          (uliftLRS.{u}.mapIso iso₀) ≪≫ (@asIso _ _ _ _ (uliftLRSSpecHom.{u} R₀) (uliftLRSSpecHom_isIso.{u} R₀)) }
  map f := ⟨uliftLRS.{u}.map f.toLRSHom⟩
  map_id X := by
    apply Scheme.forgetToLocallyRingedSpace.map_injective
    exact uliftLRS.{u}.map_id X.toLocallyRingedSpace
  map_comp f g := by
    apply Scheme.forgetToLocallyRingedSpace.map_injective
    exact uliftLRS.{u}.map_comp f.toLRSHom g.toLRSHom

private noncomputable def uliftSchemeFullyFaithful :
    uliftScheme.{u}.FullyFaithful where
  preimage {X Y} g := ⟨uliftLRSFullyFaithful.{u}.preimage g.toLRSHom⟩
  map_preimage {X Y} g := by
    apply Scheme.forgetToLocallyRingedSpace.map_injective
    exact uliftLRSFullyFaithful.{u}.map_preimage g.toLRSHom
  preimage_map {X Y} f := by
    apply Scheme.forgetToLocallyRingedSpace.map_injective
    exact uliftLRSFullyFaithful.{u}.preimage_map f.toLRSHom

private instance : uliftScheme.{u}.Full := uliftSchemeFullyFaithful.full
private instance : uliftScheme.{u}.Faithful := uliftSchemeFullyFaithful.faithful

/-- Natural isomorphism `uliftScheme (Spec R₀) ≅ Spec (uliftCommRing R₀)`. -/
private noncomputable def uliftSchemeSpecIso (R₀ : CommRingCat.{0}) :
    uliftScheme.{u}.obj (Spec R₀) ≅ Spec (uliftCommRing.{u}.obj R₀) :=
  Scheme.forgetToLocallyRingedSpace.preimageIso
    (@asIso _ _ _ _ (uliftLRSSpecHom.{u} R₀) (uliftLRSSpecHom_isIso.{u} R₀))

private lemma uliftSchemeSpecIso_naturality {R₀ S₀ : CommRingCat.{0}} (f : R₀ ⟶ S₀) :
    uliftScheme.{u}.map (Spec.map f) ≫ (uliftSchemeSpecIso.{u} R₀).hom =
      (uliftSchemeSpecIso.{u} S₀).hom ≫ Spec.map (uliftCommRing.{u}.map f) := by
  have hdef : ∀ T₀ : CommRingCat.{0},
      (uliftSchemeSpecIso.{u} T₀).hom =
        (uliftScheme.{u}.obj (Spec T₀)).toSpecΓ ≫
          Spec.map (uliftCommRing.{u}.map (StructureSheaf.globalSectionsIso T₀).hom) := by
    intro T₀
    apply Scheme.forgetToLocallyRingedSpace.map_injective
    exact Scheme.forgetToLocallyRingedSpace.map_preimage _
  rw [hdef R₀, hdef S₀, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc]
  congr 1
  have hnat : f ≫ (StructureSheaf.globalSectionsIso S₀).hom =
      (StructureSheaf.globalSectionsIso R₀).hom ≫ (Spec.map f).appTop :=
    AlgebraicGeometry.Spec_Γ_naturality f
  have hEq : uliftCommRing.{u}.map (StructureSheaf.globalSectionsIso R₀).hom ≫
      (uliftScheme.{u}.map (Spec.map f)).appTop =
      uliftCommRing.{u}.map f ≫ uliftCommRing.{u}.map (StructureSheaf.globalSectionsIso S₀).hom := by
    ext s
    exact congrArg ULift.up (ConcreteCategory.congr_hom hnat.symm s.down)
  exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map hEq).trans (Spec.map_comp _ _))

private lemma small_mvPolynomial {σ : Type*} {R : Type*} [CommSemiring R]
    [Small.{0} σ] [Small.{0} R] : Small.{0} (MvPolynomial σ R) := by
  have _ : Small.{0} (σ →₀ ℕ) :=
    small_of_injective (f := fun g : σ →₀ ℕ => (⇑g : σ → ℕ)) DFunLike.coe_injective
  exact small_of_injective (f := fun p : MvPolynomial σ R => (p.coeff : (σ →₀ ℕ) → R))
    (fun a b h => MvPolynomial.ext _ _ (congrFun h))

private lemma small_subring_closure {T : Type u} [CommRing T] (s : Set T) [Small.{0} s] :
    Small.{0} (Subring.closure s) := by
  have _ : Small.{0} (MvPolynomial s ℤ) := small_mvPolynomial
  let φ : MvPolynomial s ℤ →+* T := MvPolynomial.eval₂Hom (Int.castRingHom T) Subtype.val
  have hle : Subring.closure s ≤ φ.range := by
    rw [Subring.closure_le]
    intro x hx
    exact ⟨MvPolynomial.X ⟨x, hx⟩, by simp [φ]⟩
  have _ : Small.{0} φ.range := small_of_surjective (f := φ.rangeRestrict) φ.rangeRestrict_surjective
  exact small_of_injective (f := fun x : Subring.closure s => (⟨x.1, hle x.2⟩ : φ.range))
    (fun (a b : Subring.closure s) h => Subtype.ext (congrArg (Subtype.val : φ.range → T) h))

/-- `uliftCommRing` preserves pushouts. -/
private lemma uliftCommRing_isPushout {C A B P : CommRingCat.{0}}
    {f : C ⟶ A} {g : C ⟶ B} {inl : A ⟶ P} {inr : B ⟶ P}
    (hp : IsPushout f g inl inr) :
    IsPushout (uliftCommRing.{u}.map f) (uliftCommRing.{u}.map g)
      (uliftCommRing.{u}.map inl) (uliftCommRing.{u}.map inr) := by
  have hw : uliftCommRing.{u}.map f ≫ uliftCommRing.{u}.map inl =
      uliftCommRing.{u}.map g ≫ uliftCommRing.{u}.map inr := by
    rw [← uliftCommRing.{u}.map_comp, ← uliftCommRing.{u}.map_comp, hp.w]
  let descOf (s : PushoutCocone (uliftCommRing.{u}.map f) (uliftCommRing.{u}.map g)) :
      { h : uliftCommRing.{u}.obj P ⟶ s.pt //
        uliftCommRing.{u}.map inl ≫ h = s.inl ∧ uliftCommRing.{u}.map inr ≫ h = s.inr } := by
    let S : Subring s.pt := Subring.closure (Set.range s.inl ∪ Set.range s.inr)
    have _ : Small.{0} (uliftCommRing.{u}.obj A) := inferInstanceAs (Small.{0} (ULift.{u} A))
    have _ : Small.{0} (uliftCommRing.{u}.obj B) := inferInstanceAs (Small.{0} (ULift.{u} B))
    have _ : Small.{0} (Set.range s.inl) := small_of_surjective Set.rangeFactorization_surjective
    have _ : Small.{0} (Set.range s.inr) := small_of_surjective Set.rangeFactorization_surjective
    have _ : Small.{0} (Set.range s.inl ∪ Set.range s.inr : Set s.pt) :=
      small_of_surjective (f := Sum.elim
        (fun x : Set.range s.inl => (⟨x.1, Or.inl x.2⟩ : (Set.range s.inl ∪ Set.range s.inr : Set s.pt)))
        (fun y : Set.range s.inr => (⟨y.1, Or.inr y.2⟩ : (Set.range s.inl ∪ Set.range s.inr : Set s.pt))))
        (by
          rintro ⟨z, hz | hz⟩
          · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
          · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩)
    have _ : Small.{0} S := small_subring_closure _
    let eS : Shrink.{0} S ≃ S := (equivShrink S).symm
    letI : CommRing (Shrink.{0} S) := eS.commRing
    let eRing : Shrink.{0} S ≃+* S := eS.ringEquiv
    let T₀ : CommRingCat.{0} := CommRingCat.of (Shrink.{0} S)
    let hA₀ : A ⟶ T₀ := CommRingCat.ofHom
      (eRing.symm.toRingHom.comp
        ((s.inl.hom.codRestrict S (fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩))).comp
          (ULift.ringEquiv.{0, u} (R := A)).symm.toRingHom))
    let hB₀ : B ⟶ T₀ := CommRingCat.ofHom
      (eRing.symm.toRingHom.comp
        ((s.inr.hom.codRestrict S (fun b => Subring.subset_closure (Or.inr ⟨b, rfl⟩))).comp
          (ULift.ringEquiv.{0, u} (R := B)).symm.toRingHom))
    have hcomm : f ≫ hA₀ = g ≫ hB₀ := by
      apply CommRingCat.hom_ext
      ext c
      have hc := ConcreteCategory.congr_hom s.condition (ULift.up c)
      change (eRing (hA₀ (f c))).1 = (eRing (hB₀ (g c))).1
      have hA : (eRing (hA₀ (f c))).1 = s.inl (ULift.up (f c)) :=
        congrArg Subtype.val (eRing.apply_symm_apply _)
      have hB : (eRing (hB₀ (g c))).1 = s.inr (ULift.up (g c)) :=
        congrArg Subtype.val (eRing.apply_symm_apply _)
      rw [hA, hB]
      exact hc
    let desc₀ : P ⟶ T₀ := hp.isColimit.desc (PushoutCocone.mk hA₀ hB₀ hcomm)
    refine ⟨CommRingCat.ofHom
      ((S.subtype.comp (eRing.toRingHom.comp desc₀.hom)).comp (ULift.ringEquiv.{0, u} (R := P)).toRingHom), ?_, ?_⟩
    · ext a
      have h1 := ConcreteCategory.congr_hom (hp.isColimit.fac (PushoutCocone.mk hA₀ hB₀ hcomm) WalkingSpan.left) a.down
      change (eRing ((inl ≫ desc₀) a.down)).1 = s.inl a
      rw [show (inl ≫ desc₀) a.down = hA₀ a.down from h1]
      cases a
      exact congrArg Subtype.val (eRing.apply_symm_apply _)
    · ext b
      have h1 := ConcreteCategory.congr_hom (hp.isColimit.fac (PushoutCocone.mk hA₀ hB₀ hcomm) WalkingSpan.right) b.down
      change (eRing ((inr ≫ desc₀) b.down)).1 = s.inr b
      rw [show (inr ≫ desc₀) b.down = hB₀ b.down from h1]
      cases b
      exact congrArg Subtype.val (eRing.apply_symm_apply _)
  have huniq : ∀ (s : PushoutCocone (uliftCommRing.{u}.map f) (uliftCommRing.{u}.map g))
      (m₁ m₂ : uliftCommRing.{u}.obj P ⟶ s.pt),
      uliftCommRing.{u}.map inl ≫ m₁ = s.inl → uliftCommRing.{u}.map inr ≫ m₁ = s.inr →
      uliftCommRing.{u}.map inl ≫ m₂ = s.inl → uliftCommRing.{u}.map inr ≫ m₂ = s.inr →
      m₁ = m₂ := by
    intro s m₁ m₂ hl₁ hr₁ hl₂ hr₂
    let S : Subring s.pt := Subring.closure (Set.range m₁ ∪ Set.range m₂)
    have _ : Small.{0} (uliftCommRing.{u}.obj P) := inferInstanceAs (Small.{0} (ULift.{u} P))
    have _ : Small.{0} (Set.range m₁) := small_of_surjective Set.rangeFactorization_surjective
    have _ : Small.{0} (Set.range m₂) := small_of_surjective Set.rangeFactorization_surjective
    have _ : Small.{0} (Set.range m₁ ∪ Set.range m₂ : Set s.pt) :=
      small_of_surjective (f := Sum.elim
        (fun x : Set.range m₁ => (⟨x.1, Or.inl x.2⟩ : (Set.range m₁ ∪ Set.range m₂ : Set s.pt)))
        (fun y : Set.range m₂ => (⟨y.1, Or.inr y.2⟩ : (Set.range m₁ ∪ Set.range m₂ : Set s.pt))))
        (by
          rintro ⟨z, hz | hz⟩
          · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
          · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩)
    have _ : Small.{0} S := small_subring_closure _
    let eS : Shrink.{0} S ≃ S := (equivShrink S).symm
    let _ : CommRing (Shrink.{0} S) := eS.commRing
    let eRing : Shrink.{0} S ≃+* S := eS.ringEquiv
    let T₀ : CommRingCat.{0} := CommRingCat.of (Shrink.{0} S)
    let n₁ : P ⟶ T₀ := CommRingCat.ofHom
      (eRing.symm.toRingHom.comp
        ((m₁.hom.codRestrict S (fun p => Subring.subset_closure (Or.inl ⟨p, rfl⟩))).comp
          (ULift.ringEquiv.{0, u} (R := P)).symm.toRingHom))
    let n₂ : P ⟶ T₀ := CommRingCat.ofHom
      (eRing.symm.toRingHom.comp
        ((m₂.hom.codRestrict S (fun p => Subring.subset_closure (Or.inr ⟨p, rfl⟩))).comp
          (ULift.ringEquiv.{0, u} (R := P)).symm.toRingHom))
    have hn : n₁ = n₂ := by
      apply hp.hom_ext
      · apply CommRingCat.hom_ext
        ext a
        have h1 := ConcreteCategory.congr_hom hl₁ (ULift.up a)
        have h2 := ConcreteCategory.congr_hom hl₂ (ULift.up a)
        change (eRing (n₁ (inl a))).1 = (eRing (n₂ (inl a))).1
        have hA : (eRing (n₁ (inl a))).1 = m₁ (ULift.up (inl a)) :=
          congrArg Subtype.val (eRing.apply_symm_apply _)
        have hB : (eRing (n₂ (inl a))).1 = m₂ (ULift.up (inl a)) :=
          congrArg Subtype.val (eRing.apply_symm_apply _)
        rw [hA, hB]
        exact h1.trans h2.symm
      · apply CommRingCat.hom_ext
        ext b
        have h1 := ConcreteCategory.congr_hom hr₁ (ULift.up b)
        have h2 := ConcreteCategory.congr_hom hr₂ (ULift.up b)
        change (eRing (n₁ (inr b))).1 = (eRing (n₂ (inr b))).1
        have hA : (eRing (n₁ (inr b))).1 = m₁ (ULift.up (inr b)) :=
          congrArg Subtype.val (eRing.apply_symm_apply _)
        have hB : (eRing (n₂ (inr b))).1 = m₂ (ULift.up (inr b)) :=
          congrArg Subtype.val (eRing.apply_symm_apply _)
        rw [hA, hB]
        exact h1.trans h2.symm
    ext p
    have h1 := ConcreteCategory.congr_hom hn p.down
    have h2 : (eRing (n₁ p.down)).1 = (eRing (n₂ p.down)).1 := congrArg (fun z => (eRing z).1) h1
    cases p with
    | up p₀ =>
      have hA : (eRing (n₁ p₀)).1 = m₁ (ULift.up p₀) :=
        congrArg Subtype.val (eRing.apply_symm_apply _)
      have hB : (eRing (n₂ p₀)).1 = m₂ (ULift.up p₀) :=
        congrArg Subtype.val (eRing.apply_symm_apply _)
      rw [← hA, ← hB]
      exact h2
  exact IsPushout.of_isColimit (c := PushoutCocone.mk (uliftCommRing.{u}.map inl) (uliftCommRing.{u}.map inr) hw)
    (PushoutCocone.IsColimit.mk hw
      (fun s => (descOf s).1)
      (fun s => (descOf s).2.1)
      (fun s => (descOf s).2.2)
      (fun s m hm₁ hm₂ => huniq s m (descOf s).1 hm₁ hm₂ (descOf s).2.1 (descOf s).2.2))

private instance uliftScheme_isOpenImmersion {U X : Scheme.{0}} (i : U ⟶ X) [hi : IsOpenImmersion i] :
    IsOpenImmersion (uliftScheme.{u}.map i) := by
  have hbase : Topology.IsOpenEmbedding (uliftScheme.{u}.map i).base := by
    change Topology.IsOpenEmbedding (Homeomorph.ulift.symm ∘ i.base ∘ Homeomorph.ulift)
    exact Homeomorph.ulift.symm.isOpenEmbedding.comp (hi.base_open.comp Homeomorph.ulift.isOpenEmbedding)
  refine ⟨hbase, fun V => ?_⟩
  have hOpen : uliftOpensEquiv.{u} X.carrier (hbase.functor.obj V) =
      hi.base_open.functor.obj (uliftOpensEquiv.{u} U.carrier V) := by
    ext y
    constructor
    · rintro ⟨⟨x⟩, hx, hEq⟩
      exact ⟨x, hx, congrArg ULift.down hEq⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ULift.up x, hx, rfl⟩
  have _ : IsIso (i.c.app (op (hi.base_open.functor.obj (uliftOpensEquiv.{u} U.carrier V)))) :=
    hi.c_iso (uliftOpensEquiv.{u} U.carrier V)
  change IsIso (uliftCommRing.{u}.map (i.c.app (op (uliftOpensEquiv.{u} X.carrier (hbase.functor.obj V)))))
  rw [hOpen]
  infer_instance

private lemma uliftScheme_isPullback_of_isOpenImmersion {P X Y Z : Scheme.{0}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsOpenImmersion g] (h : IsPullback fst snd f g) :
    IsPullback (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
      (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) := by
  have _ : IsOpenImmersion fst := MorphismProperty.of_isPullback h.flip inferInstance
  have hw : uliftScheme.{u}.map fst ≫ uliftScheme.{u}.map f =
      uliftScheme.{u}.map snd ≫ uliftScheme.{u}.map g := by
    rw [← uliftScheme.{u}.map_comp, ← uliftScheme.{u}.map_comp, h.w]
  let lift : uliftScheme.{u}.obj P ⟶ pullback (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) :=
    pullback.lift (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd) hw
  have hlift_fst : lift ≫ pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) =
      uliftScheme.{u}.map fst := pullback.lift_fst _ _ _
  have _ : IsOpenImmersion (pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have _ : IsOpenImmersion (lift ≫ pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g)) := by
    rw [hlift_fst]
    infer_instance
  have _ : IsOpenImmersion lift :=
    IsOpenImmersion.of_comp lift (pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g))
  have htop : lift.opensRange = ⊤ := by
    rw [eq_top_iff]
    intro q _
    let x : uliftScheme.{u}.obj X := pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) q
    let y : uliftScheme.{u}.obj Y := pullback.snd (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) q
    have hxy : f.base x.down = g.base y.down := by
      have hcond : (pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) ≫
          uliftScheme.{u}.map f) q =
          (pullback.snd (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) ≫
          uliftScheme.{u}.map g) q :=
        congrArg (fun φ : pullback (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) ⟶ uliftScheme.{u}.obj Z => φ q)
          pullback.condition
      exact congrArg ULift.down hcond
    obtain ⟨p₀, hp₁, hp₂⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback h x.down y.down hxy
    refine ⟨ULift.up p₀, ?_⟩
    apply (pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g)).isOpenEmbedding.injective
    have h1 : (pullback.fst (uliftScheme.{u}.map f) (uliftScheme.{u}.map g)) (lift (ULift.up p₀)) =
        (uliftScheme.{u}.map fst) (ULift.up p₀) :=
      congrArg (fun φ : uliftScheme.{u}.obj P ⟶ uliftScheme.{u}.obj X => φ (ULift.up p₀)) hlift_fst
    have h2 : (uliftScheme.{u}.map fst) (ULift.up p₀) = x :=
      (congrArg ULift.up hp₁).trans (by cases x; rfl)
    exact h1.trans h2
  have _ : IsIso lift := isIso_of_isOpenImmersion_of_opensRange_eq_top lift htop
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso lift) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

private noncomputable def uliftOpenCover {X : Scheme.{0}} (𝒰 : X.OpenCover) :
    (uliftScheme.{u}.obj X).OpenCover where
  I₀ := ULift.{u} 𝒰.I₀
  X i := uliftScheme.{u}.obj (𝒰.X i.down)
  f i := uliftScheme.{u}.map (𝒰.f i.down)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstance⟩
    obtain ⟨i₀, y₀, hy₀⟩ := 𝒰.exists_eq x.down
    exact ⟨ULift.up i₀, ULift.up y₀, by cases x; exact congrArg ULift.up hy₀⟩

private lemma uliftScheme_isPullback_of_openCover {P X Y Z : Scheme.{0}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (𝒰 : X.OpenCover) (_h : IsPullback fst snd f g)
    (H : ∀ i : 𝒰.I₀, IsPullback
      (uliftScheme.{u}.map (𝒰.pullbackHom fst i))
      (uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i ≫ snd))
      (uliftScheme.{u}.map (𝒰.f i ≫ f))
      (uliftScheme.{u}.map g)) :
    IsPullback (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
      (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) := by
  let 𝒱 := uliftOpenCover.{u} 𝒰
  refine Scheme.isPullback_of_openCover (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
    (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) 𝒱 (fun i => ?_)
  have hp₀ : IsPullback ((𝒰.pullback₁ fst).f i.down) (𝒰.pullbackHom fst i.down) fst (𝒰.f i.down) :=
    IsPullback.of_hasPullback fst (𝒰.f i.down)
  have hp : IsPullback (uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down))
      (uliftScheme.{u}.map (𝒰.pullbackHom fst i.down))
      (uliftScheme.{u}.map fst) (𝒱.f i) :=
    uliftScheme_isPullback_of_isOpenImmersion hp₀
  let e : (𝒱.pullback₁ (uliftScheme.{u}.map fst)).X i ≅
      uliftScheme.{u}.obj ((𝒰.pullback₁ fst).X i.down) :=
    hp.isoPullback.symm
  have he₁ : e.hom ≫ uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down) =
      (𝒱.pullback₁ (uliftScheme.{u}.map fst)).f i := hp.isoPullback_inv_fst
  have he₂ : e.hom ≫ uliftScheme.{u}.map (𝒰.pullbackHom fst i.down) =
      𝒱.pullbackHom (uliftScheme.{u}.map fst) i := hp.isoPullback_inv_snd
  have hHi := H i.down
  rw [uliftScheme.{u}.map_comp, uliftScheme.{u}.map_comp] at hHi
  exact hHi.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      have hL : uliftScheme.{u}.map (𝒰.pullbackHom fst i.down) ≫ (Iso.refl _).hom =
          uliftScheme.{u}.map (𝒰.pullbackHom fst i.down) := Category.comp_id _
      have hR : e.inv ≫ 𝒱.pullbackHom (uliftScheme.{u}.map fst) i =
          uliftScheme.{u}.map (𝒰.pullbackHom fst i.down) :=
        (congrArg (e.inv ≫ ·) he₂.symm).trans (Iso.inv_hom_id_assoc e _)
      exact hL.trans hR.symm)
    (by
      have hL : (uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down) ≫ uliftScheme.{u}.map snd) ≫ (Iso.refl _).hom =
          uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down) ≫ uliftScheme.{u}.map snd := Category.comp_id _
      have hR1 : e.inv ≫ (𝒱.pullback₁ (uliftScheme.{u}.map fst)).f i ≫ uliftScheme.{u}.map snd =
          e.inv ≫ (e.hom ≫ uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down)) ≫ uliftScheme.{u}.map snd :=
        congrArg (fun φ => e.inv ≫ φ ≫ uliftScheme.{u}.map snd) he₁.symm
      have hR2 : e.inv ≫ (e.hom ≫ uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down)) ≫ uliftScheme.{u}.map snd =
          e.inv ≫ e.hom ≫ uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down) ≫ uliftScheme.{u}.map snd :=
        congrArg (e.inv ≫ ·) (Category.assoc _ _ _)
      have hR3 : e.inv ≫ e.hom ≫ uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down) ≫ uliftScheme.{u}.map snd =
          uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i.down) ≫ uliftScheme.{u}.map snd :=
        Iso.inv_hom_id_assoc e _
      exact hL.trans (hR1.trans (hR2.trans hR3)).symm)
    (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by simp)

private lemma uliftScheme_isPullback_affine {P : Scheme.{0}} {A B C : CommRingCat.{0}}
    {fst : P ⟶ Spec A} {snd : P ⟶ Spec B} {f : Spec A ⟶ Spec C} {g : Spec B ⟶ Spec C}
    (h : IsPullback fst snd f g) :
    IsPullback (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
      (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) := by
  obtain ⟨φ, rfl⟩ := Scheme.Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Scheme.Spec.map_surjective g
  have hpush : IsPushout φ.unop ψ.unop (pushout.inl φ.unop ψ.unop) (pushout.inr φ.unop ψ.unop) :=
    IsPushout.of_hasPushout φ.unop ψ.unop
  have hSpec₀ : IsPullback (Spec.map (pushout.inl φ.unop ψ.unop))
      (Spec.map (pushout.inr φ.unop ψ.unop)) (Spec.map φ.unop) (Spec.map ψ.unop) :=
    (hpush.op.map Scheme.Spec).flip
  let eP : P ≅ Spec (pushout φ.unop ψ.unop) :=
    h.isoPullback ≪≫ hSpec₀.isoPullback.symm
  have hpushU := uliftCommRing_isPushout.{u} hpush
  have hSpecU : IsPullback (Spec.map (uliftCommRing.{u}.map (pushout.inl φ.unop ψ.unop)))
      (Spec.map (uliftCommRing.{u}.map (pushout.inr φ.unop ψ.unop)))
      (Spec.map (uliftCommRing.{u}.map φ.unop))
      (Spec.map (uliftCommRing.{u}.map ψ.unop)) :=
    (hpushU.op.map Scheme.Spec).flip
  refine hSpecU.of_iso
    (uliftScheme.{u}.mapIso eP ≪≫ uliftSchemeSpecIso.{u} (pushout φ.unop ψ.unop)).symm
    (uliftSchemeSpecIso.{u} A).symm
    (uliftSchemeSpecIso.{u} B).symm
    (uliftSchemeSpecIso.{u} C).symm ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
    rw [Iso.eq_inv_comp]
    have hnat := uliftSchemeSpecIso_naturality.{u} (pushout.inl φ.unop ψ.unop)
    have hcomp : uliftScheme.{u}.map fst = uliftScheme.{u}.map eP.hom ≫
        uliftScheme.{u}.map (Spec.map (pushout.inl φ.unop ψ.unop)) := by
      rw [← uliftScheme.{u}.map_comp]
      congr 1
      simp [eP]
    rw [hcomp, ← uliftScheme.{u}.map_comp_assoc, Iso.inv_hom_id, uliftScheme.{u}.map_id,
      Category.id_comp, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
    rw [Iso.eq_inv_comp]
    have hnat := uliftSchemeSpecIso_naturality.{u} (pushout.inr φ.unop ψ.unop)
    have hcomp : uliftScheme.{u}.map snd = uliftScheme.{u}.map eP.hom ≫
        uliftScheme.{u}.map (Spec.map (pushout.inr φ.unop ψ.unop)) := by
      rw [← uliftScheme.{u}.map_comp]
      congr 1
      simp [eP]
    rw [hcomp, ← uliftScheme.{u}.map_comp_assoc, Iso.inv_hom_id, uliftScheme.{u}.map_id,
      Category.id_comp, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc]
    exact (Iso.eq_inv_comp _).mpr (uliftSchemeSpecIso_naturality.{u} φ.unop).symm
  · simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc]
    exact (Iso.eq_inv_comp _).mpr (uliftSchemeSpecIso_naturality.{u} ψ.unop).symm

/-- `uliftScheme` preserves all pullbacks in `Scheme.{0}`. -/
private lemma uliftScheme_isPullback {P X Y Z : Scheme.{0}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
      (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) := by
  have hZ : ∀ {P X Y : Scheme.{0}} {C : CommRingCat.{0}}
      {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec C} {g : Y ⟶ Spec C},
      IsPullback fst snd f g →
      IsPullback (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
        (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) := by
    intro P X Y C fst snd f g h
    have hY : ∀ {P X : Scheme.{0}} {B C : CommRingCat.{0}}
        {fst : P ⟶ X} {snd : P ⟶ Spec B} {f : X ⟶ Spec C} {g : Spec B ⟶ Spec C},
        IsPullback fst snd f g →
        IsPullback (uliftScheme.{u}.map fst) (uliftScheme.{u}.map snd)
          (uliftScheme.{u}.map f) (uliftScheme.{u}.map g) := by
      intro P X B C fst snd f g h
      refine uliftScheme_isPullback_of_openCover X.affineCover h (fun i => ?_)
      have hi : IsPullback (X.affineCover.pullbackHom fst i)
          ((X.affineCover.pullback₁ fst).f i ≫ snd) (X.affineCover.f i ≫ f) g :=
        (IsPullback.of_hasPullback fst (X.affineCover.f i)).flip.paste_vert h
      exact uliftScheme_isPullback_affine hi
    refine (uliftScheme_isPullback_of_openCover Y.affineCover h.flip (fun i => ?_)).flip
    have hi : IsPullback (Y.affineCover.pullbackHom snd i)
        ((Y.affineCover.pullback₁ snd).f i ≫ fst) (Y.affineCover.f i ≫ g) f :=
      (IsPullback.of_hasPullback snd (Y.affineCover.f i)).flip.paste_vert h.flip
    exact (hY hi.flip).flip
  let 𝒰 : X.OpenCover := Z.affineCover.pullback₁ f
  refine uliftScheme_isPullback_of_openCover 𝒰 h (fun i => ?_)
  let iZ : Z.affineCover.I₀ := i
  let U : Scheme.{0} := Z.affineCover.X iZ
  let uZ : U ⟶ Z := Z.affineCover.f iZ
  have _ : IsOpenImmersion uZ := inferInstanceAs (IsOpenImmersion (Z.affineCover.f iZ))
  let fU : 𝒰.X i ⟶ U := pullback.snd f uZ
  let gU : pullback g uZ ⟶ U := pullback.snd g uZ
  have htop : IsPullback (𝒰.pullbackHom fst i)
      ((𝒰.pullback₁ fst).f i ≫ snd) (𝒰.f i ≫ f) g :=
    (IsPullback.of_hasPullback fst (𝒰.f i)).flip.paste_vert h
  have hbot : IsPullback (pullback.fst g uZ) gU g uZ :=
    IsPullback.of_hasPullback g uZ
  have hcomp : 𝒰.f i ≫ f = fU ≫ uZ := pullback.condition
  have hlift_cond : ((𝒰.pullback₁ fst).f i ≫ snd) ≫ g = (𝒰.pullbackHom fst i ≫ fU) ≫ uZ := by
    calc ((𝒰.pullback₁ fst).f i ≫ snd) ≫ g
        = 𝒰.pullbackHom fst i ≫ (𝒰.f i ≫ f) := htop.w.symm
      _ = 𝒰.pullbackHom fst i ≫ (fU ≫ uZ) := congrArg (𝒰.pullbackHom fst i ≫ ·) hcomp
      _ = (𝒰.pullbackHom fst i ≫ fU) ≫ uZ := (Category.assoc ..).symm
  let sndU : (𝒰.pullback₁ fst).X i ⟶ pullback g uZ :=
    pullback.lift ((𝒰.pullback₁ fst).f i ≫ snd) (𝒰.pullbackHom fst i ≫ fU) hlift_cond
  have hpbU : IsPullback (𝒰.pullbackHom fst i) sndU fU gU := by
    have hbot_paste : IsPullback (𝒰.pullbackHom fst i)
        (sndU ≫ pullback.fst g uZ) (fU ≫ uZ) g := by
      have h1 : sndU ≫ pullback.fst g uZ = (𝒰.pullback₁ fst).f i ≫ snd := pullback.lift_fst _ _ _
      rwa [h1, ← hcomp]
    exact IsPullback.of_bot hbot_paste (pullback.lift_snd _ _ _).symm hbot.flip
  have hpbU' := hZ hpbU
  have hbot' := uliftScheme_isPullback_of_isOpenImmersion hbot
  have hpasted := hpbU'.paste_vert hbot'.flip
  have h1 : uliftScheme.{u}.map sndU ≫ uliftScheme.{u}.map (pullback.fst g uZ) =
      uliftScheme.{u}.map ((𝒰.pullback₁ fst).f i ≫ snd) := by
    rw [← uliftScheme.{u}.map_comp]
    congr 1
    exact pullback.lift_fst _ _ _
  have h2 : uliftScheme.{u}.map fU ≫ uliftScheme.{u}.map uZ =
      uliftScheme.{u}.map (𝒰.f i ≫ f) := by
    rw [← uliftScheme.{u}.map_comp, hcomp]
  rw [h1] at hpasted
  erw [h2] at hpasted
  exact hpasted

/-- Any scheme in `Scheme.{u}` with `Small.{0}` carrier and `Small.{0}` rings of sections is
isomorphic to `uliftScheme.obj X₀` for some `X₀ : Scheme.{0}`. -/
private lemma exists_uliftScheme_iso (X : Scheme.{u}) [Small.{0} X]
    (hΓ : ∀ U : X.Opens, Small.{0} Γ(X, U)) :
    ∃ X₀ : Scheme.{0}, Nonempty (uliftScheme.{u}.obj X₀ ≅ X) := by
  let _ : TopologicalSpace (Shrink.{0} X) := TopologicalSpace.induced (equivShrink X).symm inferInstance
  let X₀_top : TopCat.{0} := TopCat.of (Shrink.{0} X)
  let eTop : X.toTopCat ≃ₜ X₀_top :=
    { toFun := equivShrink X
      invFun := (equivShrink X).symm
      left_inv := (equivShrink X).symm_apply_apply
      right_inv := (equivShrink X).apply_symm_apply
      continuous_toFun := continuous_induced_rng.mpr (by
        have hcomp : ((equivShrink X).symm ∘ equivShrink X : X → X) = id := by
          funext x
          exact (equivShrink X).symm_apply_apply x
        rw [hcomp]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  let eOpens : Opens X₀_top ≃o Opens X.carrier :=
    { toFun := fun U₀ => ⟨eTop ⁻¹' U₀.1, U₀.2.preimage eTop.continuous⟩
      invFun := fun U => ⟨eTop.symm ⁻¹' U.1, U.2.preimage eTop.symm.continuous⟩
      left_inv := fun U₀ => by ext x; change eTop (eTop.symm x) ∈ U₀ ↔ x ∈ U₀; simp
      right_inv := fun U => by ext x; change eTop.symm (eTop x) ∈ U ↔ x ∈ U; simp
      map_rel_iff' := fun {U₀ V₀} => by
        constructor
        · intro h x hx
          have h1 : eTop.symm x ∈ eTop ⁻¹' U₀.1 := by simpa using hx
          simpa using h h1
        · intro h x hx
          exact h hx }
  have _ (U₀ : Opens X₀_top) : Small.{0} Γ(X, eOpens U₀) := hΓ (eOpens U₀)
  let _ (U₀ : Opens X₀_top) : CommRing (Shrink.{0} Γ(X, eOpens U₀)) :=
    (equivShrink Γ(X, eOpens U₀)).symm.commRing
  let eRing (U₀ : Opens X₀_top) : Shrink.{0} Γ(X, eOpens U₀) ≃+* Γ(X, eOpens U₀) :=
    (equivShrink Γ(X, eOpens U₀)).symm.ringEquiv
  let presheaf₀ : TopCat.Presheaf CommRingCat.{0} X₀_top :=
    { obj := fun U₀ => CommRingCat.of (Shrink.{0} Γ(X, eOpens U₀.unop))
      map := fun {U₀ V₀} f => CommRingCat.ofHom
        ((eRing V₀.unop).symm.toRingHom.comp
          ((X.presheaf.map (homOfLE (eOpens.monotone f.unop.le)).op).hom.comp (eRing U₀.unop).toRingHom))
      map_id := fun U₀ => by
        apply CommRingCat.hom_ext
        ext s
        simp [eRing]
      map_comp := fun {U₀ V₀ W₀} f g => by
        refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
        have hEq : (homOfLE (eOpens.monotone (f ≫ g).unop.le)).op =
            (homOfLE (eOpens.monotone f.unop.le)).op ≫ (homOfLE (eOpens.monotone g.unop.le)).op :=
          Subsingleton.elim _ _
        have h1 : X.presheaf.map (homOfLE (eOpens.monotone (f ≫ g).unop.le)).op (eRing U₀.unop s) =
            X.presheaf.map (homOfLE (eOpens.monotone g.unop.le)).op
              (X.presheaf.map (homOfLE (eOpens.monotone f.unop.le)).op (eRing U₀.unop s)) :=
          ConcreteCategory.congr_hom
            ((congrArg X.presheaf.map hEq).trans
              (X.presheaf.map_comp
                (homOfLE (eOpens.monotone f.unop.le)).op
                (homOfLE (eOpens.monotone g.unop.le)).op))
            (eRing U₀.unop s)
        change (eRing W₀.unop).symm (X.presheaf.map (homOfLE (eOpens.monotone (f ≫ g).unop.le)).op (eRing U₀.unop s)) =
          (eRing W₀.unop).symm (X.presheaf.map (homOfLE (eOpens.monotone g.unop.le)).op
            ((eRing V₀.unop) ((eRing V₀.unop).symm
              (X.presheaf.map (homOfLE (eOpens.monotone f.unop.le)).op (eRing U₀.unop s)))))
        rw [RingEquiv.apply_symm_apply]
        exact congrArg (eRing W₀.unop).symm h1 }
  let hBase : TopCat.of (ULift.{u} X₀_top) ≃ₜ X.toTopCat := Homeomorph.ulift.trans eTop.symm
  let baseIso : TopCat.of (ULift.{u} X₀_top) ≅ X.toTopCat := TopCat.isoOfHomeo hBase
  have hOpenEq : ∀ U : Opens X.carrier,
      eOpens (uliftOpensEquiv.{u} X₀_top ((Opens.map baseIso.hom).obj U)) = U := by
    intro U
    ext x
    change eTop.symm (eTop x) ∈ U ↔ x ∈ U
    simp
  let cIso : baseIso.hom _* (uliftPresheaf.{u} presheaf₀) ≅ X.presheaf :=
    NatIso.ofComponents
      (fun U =>
        let e1 : ULift.{u} (Shrink.{0} Γ(X, eOpens (uliftOpensEquiv.{u} X₀_top ((Opens.map baseIso.hom).obj U.unop)))) ≃+*
            Γ(X, eOpens (uliftOpensEquiv.{u} X₀_top ((Opens.map baseIso.hom).obj U.unop))) :=
          ULift.ringEquiv.trans (eRing _)
        e1.toCommRingCatIso ≪≫ X.presheaf.mapIso (eqToIso (congrArg op (hOpenEq U.unop))))
      (fun {U V} f => by
        ext s
        have hcomp := ConcreteCategory.congr_hom
          (X.presheaf.map_comp (eqToIso (congrArg op (hOpenEq U.unop))).hom f)
          (eRing _ s.down)
        have hcomp2 := ConcreteCategory.congr_hom
          (X.presheaf.map_comp
            (homOfLE (eOpens.monotone ((uliftOpensEquiv.{u} X₀_top).monotone ((Opens.map baseIso.hom).map f.unop).le))).op
            (eqToIso (congrArg op (hOpenEq V.unop))).hom)
          (eRing _ s.down)
        change X.presheaf.map (eqToIso (congrArg op (hOpenEq V.unop))).hom
            (eRing _ ((eRing _).symm (X.presheaf.map _ (eRing _ s.down)))) =
          X.presheaf.map f (X.presheaf.map (eqToIso (congrArg op (hOpenEq U.unop))).hom (eRing _ s.down))
        rw [RingEquiv.apply_symm_apply]
        have hEq : (eqToIso (congrArg op (hOpenEq U.unop))).hom ≫ f =
            (homOfLE (eOpens.monotone ((uliftOpensEquiv.{u} X₀_top).monotone ((Opens.map baseIso.hom).map f.unop).le))).op ≫
              (eqToIso (congrArg op (hOpenEq V.unop))).hom := Subsingleton.elim _ _
        have hEqMap := ConcreteCategory.congr_hom (congrArg X.presheaf.map hEq) (eRing _ s.down)
        exact hcomp2.symm.trans (hEqMap.symm.trans hcomp))
  let uliftP : PresheafedSpace CommRingCat.{u} :=
    { carrier := TopCat.of (ULift.{u} X₀_top), presheaf := uliftPresheaf.{u} presheaf₀ }
  let pIso : uliftP ≅ X.toPresheafedSpace := PresheafedSpace.isoOfComponents baseIso cIso
  have hSheafU : (uliftPresheaf.{u} presheaf₀).IsSheaf := by
    have hPushSh : (baseIso.inv _* X.presheaf).IsSheaf :=
      ((TopCat.Sheaf.pushforward CommRingCat.{u} baseIso.inv).obj X.sheaf).2
    have hInvHom : ∀ U : Opens (TopCat.of (ULift.{u} X₀_top)),
        (Opens.map baseIso.hom).obj ((Opens.map baseIso.inv).obj U) = U := by
      intro U
      ext x
      change hBase.symm (hBase x) ∈ U ↔ x ∈ U
      rw [hBase.symm_apply_apply]
    let isoSh : baseIso.inv _* X.presheaf ≅ uliftPresheaf.{u} presheaf₀ :=
      NatIso.ofComponents
        (fun U =>
          (cIso.app (op ((Opens.map baseIso.inv).obj U.unop))).symm ≪≫
            (uliftPresheaf.{u} presheaf₀).mapIso (eqToIso (congrArg op (hInvHom U.unop))))
        (fun {U V} f => by
          have hnat := cIso.inv.naturality ((Opens.map baseIso.inv).map f.unop).op
          have hmid :
              (uliftPresheaf.{u} presheaf₀).map ((Opens.map baseIso.hom).map ((Opens.map baseIso.inv).map f.unop)).op ≫
                (uliftPresheaf.{u} presheaf₀).map (eqToIso (congrArg op (hInvHom V.unop))).hom =
              (uliftPresheaf.{u} presheaf₀).map (eqToIso (congrArg op (hInvHom U.unop))).hom ≫
                (uliftPresheaf.{u} presheaf₀).map f := by
            have h1 := ((uliftPresheaf.{u} presheaf₀).map_comp
              ((Opens.map baseIso.hom).map ((Opens.map baseIso.inv).map f.unop)).op
              (eqToIso (congrArg op (hInvHom V.unop))).hom).symm
            have h2 := (uliftPresheaf.{u} presheaf₀).map_comp
              (eqToIso (congrArg op (hInvHom U.unop))).hom f
            have hEq : ((Opens.map baseIso.hom).map ((Opens.map baseIso.inv).map f.unop)).op ≫
                (eqToIso (congrArg op (hInvHom V.unop))).hom =
                (eqToIso (congrArg op (hInvHom U.unop))).hom ≫ f := Subsingleton.elim _ _
            exact h1.trans ((congrArg (uliftPresheaf.{u} presheaf₀).map hEq).trans h2)
          exact ((Category.assoc ..).symm.trans (congrArg (· ≫ _) hnat)).trans
            ((Category.assoc ..).trans ((congrArg (_ ≫ ·) hmid).trans (Category.assoc ..).symm)))
    exact TopCat.Presheaf.isSheaf_of_iso isoSh hPushSh
  have hSheaf₀ : presheaf₀.IsSheaf := by
    rw [TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover] at hSheafU ⊢
    intro I U₀
    let e := uliftOpensEquiv.{u} X₀_top
    let U : ULift.{u} I → Opens (TopCat.of (ULift.{u} X₀_top)) := fun i => e.symm (U₀ i.down)
    have hsup : e (iSup U) = iSup U₀ := by
      apply le_antisymm
      · rw [map_iSup]
        refine iSup_le fun i => ?_
        simpa [U] using le_iSup U₀ i.down
      · refine iSup_le fun i => ?_
        have h1 : U₀ i = e (U (ULift.up i)) := (e.apply_symm_apply (U₀ i)).symm
        rw [h1]
        exact e.monotone (le_iSup U (ULift.up i))
    let eqv : TopCat.Presheaf.SheafCondition.OpensLeCover U₀ ≌
        TopCat.Presheaf.SheafCondition.OpensLeCover U :=
      { functor :=
          { obj := fun V => ⟨e.symm V.obj, by
              obtain ⟨i, hi⟩ := V.property
              exact ⟨ULift.up i, e.symm.monotone hi⟩⟩
            map := fun f => ⟨(e.symm.monotone f.hom.le).hom⟩ }
        inverse :=
          { obj := fun V => ⟨e V.obj, by
              obtain ⟨i, hi⟩ := V.property
              exact ⟨i.down, (e.apply_symm_apply (U₀ i.down)) ▸ e.monotone hi⟩⟩
            map := fun f => ⟨(e.monotone f.hom.le).hom⟩ }
        unitIso := NatIso.ofComponents (fun V => Iso.mk
          ⟨(le_of_eq (e.apply_symm_apply V.obj).symm).hom⟩
          ⟨(le_of_eq (e.apply_symm_apply V.obj)).hom⟩)
        counitIso := NatIso.ofComponents (fun V => Iso.mk
          ⟨(le_of_eq (e.symm_apply_apply V.obj)).hom⟩
          ⟨(le_of_eq (e.symm_apply_apply V.obj).symm).hom⟩) }
    have hlimU : IsLimit ((uliftPresheaf.{u} presheaf₀).mapCone
        (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U).op) := (hSheafU U).some
    have hlimW : IsLimit ((Cone.whiskering eqv.functor.op).obj
        ((uliftPresheaf.{u} presheaf₀).mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U).op)) :=
      IsLimit.whiskerEquivalence hlimU eqv.op
    have hmap2 : ∀ {A B C D : (Opens X₀_top)ᵒᵖ} (f₁ : A ⟶ B) (g₁ : B ⟶ D) (f₂ : A ⟶ C) (g₂ : C ⟶ D),
        uliftCommRing.{u}.map (presheaf₀.map f₁) ≫ uliftCommRing.{u}.map (presheaf₀.map g₁) =
          uliftCommRing.{u}.map (presheaf₀.map f₂) ≫ uliftCommRing.{u}.map (presheaf₀.map g₂) := by
      intro A B C D f₁ g₁ f₂ g₂
      rw [← uliftCommRing.{u}.map_comp, ← uliftCommRing.{u}.map_comp,
        ← presheaf₀.map_comp, ← presheaf₀.map_comp]
    let diagIso : eqv.functor.op ⋙ (ObjectProperty.ι _).op ⋙ uliftPresheaf.{u} presheaf₀ ≅
        (ObjectProperty.ι _).op ⋙ presheaf₀ ⋙ uliftCommRing.{u} :=
      NatIso.ofComponents
        (fun V => uliftCommRing.{u}.mapIso (presheaf₀.mapIso (eqToIso (congrArg op (e.apply_symm_apply V.unop.obj)))))
        (fun {V W} f => hmap2
          ((uliftOpensFunctor.{u} X₀_top).op.map ((ObjectProperty.ι _).op.map (eqv.functor.op.map f)))
          (eqToIso (congrArg op (e.apply_symm_apply W.unop.obj))).hom
          (eqToIso (congrArg op (e.apply_symm_apply V.unop.obj))).hom
          ((ObjectProperty.ι _).op.map f))
    have hlimMap : IsLimit (uliftCommRing.{u}.mapCone
        (presheaf₀.mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone U₀).op)) := by
      refine IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv diagIso _).symm hlimW) ?_
      refine Cone.ext (uliftCommRing.{u}.mapIso (presheaf₀.mapIso (eqToIso (congrArg op hsup)))) ?_
      intro V
      exact hmap2
        ((uliftOpensFunctor.{u} X₀_top).op.map
          ((TopCat.Presheaf.SheafCondition.opensLeCoverCocone U).op.π.app (eqv.functor.op.obj V)))
        (eqToIso (congrArg op (e.apply_symm_apply V.unop.obj))).hom
        (eqToIso (congrArg op hsup)).hom
        ((TopCat.Presheaf.SheafCondition.opensLeCoverCocone U₀).op.π.app V)
    have _ : ReflectsLimit ((ObjectProperty.ι (fun V : Opens X₀_top => ∃ i, V ≤ U₀ i)).op ⋙ presheaf₀)
        uliftCommRing.{u} :=
      reflectsLimit_of_reflectsIsomorphisms _ uliftCommRing.{u}
    exact ⟨isLimitOfReflects uliftCommRing.{u} hlimMap⟩
  let X₀_lrs : LocallyRingedSpace.{0} :=
    { carrier := X₀_top
      presheaf := presheaf₀
      IsSheaf := hSheaf₀
      isLocalRing := fun x₀ => by
        let sIso : X.presheaf.stalk (pIso.hom.base (ULift.up x₀)) ≅
            (uliftPresheaf.{u} presheaf₀).stalk (ULift.up x₀) :=
          PresheafedSpace.stalkMap.stalkIso pIso (ULift.up x₀)
        let e1 : X.presheaf.stalk (pIso.hom.base (ULift.up x₀)) ≃+* presheaf₀.stalk x₀ :=
          (sIso ≪≫ uliftPresheafStalkIso.{u} presheaf₀ (ULift.up x₀)).commRingCatIsoToRingEquiv.trans
            ULift.ringEquiv
        exact e1.isLocalRing }
  let lrsIso : uliftLRS.{u}.obj X₀_lrs ≅ X.toLocallyRingedSpace :=
    LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.isoMk pIso)
  let X₀ : Scheme.{0} :=
    { toLocallyRingedSpace := X₀_lrs
      local_affine := fun x₀ => by
        let x : X := eTop.symm x₀
        obtain ⟨U, R, ⟨iso⟩⟩ := X.local_affine x
        have hOpenTop : U.isOpenEmbedding.functor.obj ⊤ = U.1 := by
          ext y
          simp
        let isoΓ : R ≅ Γ(X, U.1) :=
          StructureSheaf.globalSectionsIso R ≪≫
            (LocallyRingedSpace.Γ.mapIso iso.op) ≪≫
            X.presheaf.mapIso (eqToIso (congrArg op hOpenTop))
        have _ : Small.{0} Γ(X, U.1) := hΓ U.1
        have _ : Small.{0} R := small_of_injective (f := isoΓ.hom) (ConcreteCategory.bijective_of_isIso isoΓ.hom).1
        let eRS : Shrink.{0} R ≃ R := (equivShrink R).symm
        let _ : CommRing (Shrink.{0} R) := eRS.commRing
        let R₀ : CommRingCat.{0} := CommRingCat.of (Shrink.{0} R)
        let eR : CommRingCat.of (ULift.{u} R₀) ≅ R :=
          (ULift.ringEquiv.trans eRS.ringEquiv).toCommRingCatIso
        let U₀ : OpenNhds x₀ := ⟨eOpens.symm U.1, U.2⟩
        let U_lift : Opens (TopCat.of (ULift.{u} X₀_top)) := (uliftOpensEquiv.{u} X₀_top).symm U₀.1
        let hSub : U_lift ≃ₜ U.1 :=
          { toFun := fun y => ⟨eTop.symm y.1.down, y.2⟩
            invFun := fun z => ⟨ULift.up (eTop z.1), by
              change eTop.symm (eTop z.1) ∈ U.1
              simp [z.2]⟩
            left_inv := fun y => by
              rcases y with ⟨⟨y⟩, hy⟩
              apply Subtype.ext
              apply congrArg ULift.up
              exact eTop.apply_symm_apply y
            right_inv := fun z => by
              rcases z with ⟨z, hz⟩
              apply Subtype.ext
              exact eTop.symm_apply_apply z
            continuous_toFun := (eTop.symm.continuous.comp
              (Homeomorph.ulift.continuous.comp continuous_subtype_val)).subtype_mk _
            continuous_invFun := (Homeomorph.ulift.symm.continuous.comp
              (eTop.continuous.comp continuous_subtype_val)).subtype_mk
              (fun z => by
                change eTop.symm (eTop z.1) ∈ U.1
                simp [z.2]) }
        let baseSubIso : ((uliftLRS.{u}.obj X₀_lrs).restrict U_lift.isOpenEmbedding).toTopCat ≅
            (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).toTopCat :=
          TopCat.isoOfHomeo hSub
        have hOpenSub : ∀ V : Opens U.1,
            (Opens.map baseIso.hom).obj (U.isOpenEmbedding.functor.obj V) =
              U_lift.isOpenEmbedding.functor.obj ((Opens.map baseSubIso.hom).obj V) := by
          intro V
          ext y
          constructor
          · rintro ⟨⟨z, hz⟩, hV, hEq⟩
            have hyU : y ∈ U_lift := by
              change eTop.symm y.down ∈ U.1
              have : eTop.symm y.down = z := hEq.symm
              rw [this]
              exact hz
            refine ⟨⟨y, hyU⟩, ?_, rfl⟩
            change (⟨eTop.symm y.down, hyU⟩ : U.1) ∈ V
            have : (⟨eTop.symm y.down, hyU⟩ : U.1) = ⟨z, hz⟩ := Subtype.ext hEq.symm
            rw [this]
            exact hV
          · rintro ⟨⟨w, hw⟩, hV, rfl⟩
            exact ⟨⟨eTop.symm w.down, hw⟩, hV, rfl⟩
        let cSubIso : baseSubIso.hom _* ((uliftLRS.{u}.obj X₀_lrs).restrict U_lift.isOpenEmbedding).presheaf ≅
            (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).presheaf :=
          NatIso.ofComponents
            (fun V =>
              (uliftPresheaf.{u} presheaf₀).mapIso (eqToIso (congrArg op (hOpenSub V.unop))).symm ≪≫
                cIso.app (op (U.isOpenEmbedding.functor.obj V.unop)))
            (fun {V W} f => by
              have hnat := cIso.hom.naturality (U.isOpenEmbedding.functor.map f.unop).op
              have hmid :
                  (uliftPresheaf.{u} presheaf₀).map
                      (U_lift.isOpenEmbedding.functor.map ((Opens.map baseSubIso.hom).map f.unop)).op ≫
                    (uliftPresheaf.{u} presheaf₀).map (eqToIso (congrArg op (hOpenSub W.unop))).inv =
                  (uliftPresheaf.{u} presheaf₀).map (eqToIso (congrArg op (hOpenSub V.unop))).inv ≫
                    (uliftPresheaf.{u} presheaf₀).map
                      ((Opens.map baseIso.hom).map (U.isOpenEmbedding.functor.map f.unop)).op := by
                have h1 := ((uliftPresheaf.{u} presheaf₀).map_comp
                  (U_lift.isOpenEmbedding.functor.map ((Opens.map baseSubIso.hom).map f.unop)).op
                  (eqToIso (congrArg op (hOpenSub W.unop))).inv).symm
                have h2 := (uliftPresheaf.{u} presheaf₀).map_comp
                  (eqToIso (congrArg op (hOpenSub V.unop))).inv
                  ((Opens.map baseIso.hom).map (U.isOpenEmbedding.functor.map f.unop)).op
                have hEq :
                    (U_lift.isOpenEmbedding.functor.map ((Opens.map baseSubIso.hom).map f.unop)).op ≫
                      (eqToIso (congrArg op (hOpenSub W.unop))).inv =
                    (eqToIso (congrArg op (hOpenSub V.unop))).inv ≫
                      ((Opens.map baseIso.hom).map (U.isOpenEmbedding.functor.map f.unop)).op :=
                  Subsingleton.elim _ _
                exact h1.trans ((congrArg (uliftPresheaf.{u} presheaf₀).map hEq).trans h2)
              exact ((Category.assoc ..).symm.trans (congrArg (· ≫ _) hmid)).trans
                ((Category.assoc ..).trans ((congrArg (_ ≫ ·) hnat).trans (Category.assoc ..).symm)))
        let lrsIsoRestrict : (uliftLRS.{u}.obj X₀_lrs).restrict U_lift.isOpenEmbedding ≅
            X.toLocallyRingedSpace.restrict U.isOpenEmbedding :=
          LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.isoMk
            (PresheafedSpace.isoOfComponents baseSubIso cSubIso))
        let totalIso : uliftLRS.{u}.obj (X₀_lrs.restrict U₀.isOpenEmbedding) ≅
            uliftLRS.{u}.obj (Spec.locallyRingedSpaceObj R₀) :=
          (uliftLRSRestrictIso.{u} X₀_lrs U₀.1).symm ≪≫
            lrsIsoRestrict ≪≫
            iso ≪≫
            (Spec.toLocallyRingedSpace.mapIso eR.op) ≪≫
            (@asIso _ _ _ _ (uliftLRSSpecHom.{u} R₀) (uliftLRSSpecHom_isIso.{u} R₀)).symm
        exact ⟨U₀, R₀, ⟨uliftLRSFullyFaithful.{u}.preimageIso totalIso⟩⟩ }
  exact ⟨X₀, ⟨Scheme.forgetToLocallyRingedSpace.preimageIso lrsIso⟩⟩

/-! ### Milestone 6: Smallness of proper geometrically integral schemes over number fields -/

private lemma small_of_numberField (K : Type u) [Field K] [NumberField K] : Small.{0} K := by
  let b := Module.finBasis ℚ K
  exact small_of_injective b.equivFun.injective

private lemma small_of_finiteType {R S : Type u} [CommRing R] [CommRing S] [Small.{0} R]
    {φ : R →+* S} (hφ : φ.FiniteType) : Small.{0} S := by
  let _ : Algebra R S := φ.toAlgebra
  have hft : Algebra.FiniteType R S := hφ
  obtain ⟨s, hs⟩ := hft.out
  have _ : Small.{0} s := small_of_injective (Fintype.equivFin s).injective
  have _ : Small.{0} (MvPolynomial s R) := small_mvPolynomial
  let ψ : MvPolynomial s R →ₐ[R] S := MvPolynomial.aeval (fun i : s => (i : S))
  have hsurj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ Algebra.adjoin R (s : Set S) := by
      rw [hs]
      exact Algebra.mem_top
    have key : ∀ z ∈ Algebra.adjoin R (s : Set S), z ∈ Set.range ψ := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · intro a ha
        exact ⟨MvPolynomial.X ⟨a, ha⟩, by simp [ψ]⟩
      · intro r
        exact ⟨MvPolynomial.C r, by simp [ψ]⟩
      · rintro a b _ _ ⟨pa, rfl⟩ ⟨pb, rfl⟩
        exact ⟨pa + pb, map_add ψ pa pb⟩
      · rintro a b _ _ ⟨pa, rfl⟩ ⟨pb, rfl⟩
        exact ⟨pa * pb, map_mul ψ pa pb⟩
    exact key y hy
  exact small_of_surjective hsurj

private lemma small_primeSpectrum {R : Type u} [CommRing R] [Small.{0} R] :
    Small.{0} (PrimeSpectrum R) := by
  let f : PrimeSpectrum R → (Shrink.{0} R → Prop) :=
    fun p r₀ => (equivShrink R).symm r₀ ∈ p.asIdeal
  have hf : Function.Injective f := by
    intro p q h
    apply PrimeSpectrum.ext
    ext r
    have h1 := congrFun h (equivShrink R r)
    simpa [f] using h1
  exact small_of_injective hf

private lemma small_carrier_of_proper_over_numberField {K : Type u} [Field K] [NumberField K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] :
    Small.{0} X := by
  have _ : Small.{0} K := small_of_numberField K
  have _ : CompactSpace X := compactSpace_of_universallyClosed f
  let 𝒰 := X.affineCover
  let U : 𝒰.I₀ → X.Opens := fun i => (𝒰.f i).opensRange
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : 𝒰.I₀, (U i : Set X) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨𝒰.idx x, 𝒰.covers x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) hcov
  have _ : Small.{0} Γ(Spec (CommRingCat.of K), ⊤) :=
    small_of_injective (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
  have hSmallU : ∀ i : 𝒰.I₀, Small.{0} (U i) := by
    intro i
    have hUi : IsAffineOpen (U i) := isAffineOpen_opensRange (𝒰.f i)
    have hft : (f.appLE ⊤ (U i) (fun _ _ => trivial)).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of K))) hUi (fun _ _ => trivial)
    have _ : Small.{0} Γ(X, U i) := small_of_finiteType hft
    have _ : Small.{0} (Spec Γ(X, U i)) := small_primeSpectrum
    exact small_of_injective hUi.isoSpec.hom.homeomorph.injective
  have _ : Small.{0} t := small_of_injective (Fintype.equivFin t).injective
  have _ : ∀ i : t, Small.{0} (U i.1) := fun i => hSmallU i.1
  let π : (Σ i : t, U i.1) → X := fun p => p.2.1
  have hsurj : Function.Surjective π := by
    intro x
    have hx : x ∈ ⋃ i ∈ t, (U i : Set X) := ht (Set.mem_univ x)
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact ⟨⟨⟨i, hi⟩, ⟨x, hxi⟩⟩, rfl⟩
  exact small_of_surjective hsurj

private lemma small_sections_of_proper_geometricallyIntegral {K : Type u} [Field K] [NumberField K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] [GeometricallyIntegral f]
    (U : X.Opens) : Small.{0} Γ(X, U) := by
  have _ : Small.{0} K := small_of_numberField K
  have _ : Subsingleton (Spec (CommRingCat.of K)) := ⟨fun p q => by
    apply PrimeSpectrum.ext
    exact (@Ideal.eq_bot_of_prime K _ p.asIdeal p.isPrime).trans
      (@Ideal.eq_bot_of_prime K _ q.asIdeal q.isPrime).symm⟩
  have _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have _ : Small.{0} Γ(Spec (CommRingCat.of K), ⊤) :=
    small_of_injective (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
  rcases (U : Set X).eq_empty_or_nonempty with hU | hU
  · have hbot : U = ⊥ := SetLike.ext' hU
    have _ : Subsingleton Γ(X, U) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
    infer_instance
  · have _ : Nonempty U := Set.nonempty_coe_sort.mpr hU
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    let U₀ : X.Opens := (X.affineCover.f (X.affineCover.idx x₀)).opensRange
    have hU₀ : IsAffineOpen U₀ := isAffineOpen_opensRange (X.affineCover.f _)
    have _ : Nonempty U₀ := ⟨⟨x₀, X.affineCover.covers x₀⟩⟩
    have hft : (f.appLE ⊤ U₀ (fun _ _ => trivial)).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of K))) hU₀ (fun _ _ => trivial)
    have _ : Small.{0} Γ(X, U₀) := small_of_finiteType hft
    have _ : IsFractionRing Γ(X, U₀) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U₀ hU₀
    have _ : Small.{0} (nonZeroDivisors Γ(X, U₀)) := small_of_injective Subtype.val_injective
    let q : Γ(X, U₀) × nonZeroDivisors Γ(X, U₀) → X.functionField :=
      fun p => IsLocalization.mk' X.functionField p.1 p.2
    have hq : Function.Surjective q := fun y => by
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, U₀)) y
      exact ⟨(a, b), IsLocalization.mk'_eq_iff_eq_mul.mpr hab.symm⟩
    have _ : Small.{0} X.functionField := small_of_surjective hq
    exact small_of_injective (Scheme.germToFunctionField_injective X U)

/-! ### Milestone 7: Reflecting scheme properties and building Type 0 models -/

private lemma uliftScheme_reflects_universallyClosed {X₀ Y₀ : Scheme.{0}} (f₀ : X₀ ⟶ Y₀)
    [UniversallyClosed (uliftScheme.{u}.map f₀)] : UniversallyClosed f₀ := by
  refine ⟨fun {X'₀ Y'₀} i₁ i₂ f'₀ hpb => ?_⟩
  have hpb' := uliftScheme_isPullback.{u} hpb
  have hclosed : IsClosedMap (uliftScheme.{u}.map f'₀) :=
    UniversallyClosed.universally_isClosedMap _ _ _ hpb'
  have hcomp : (f'₀ : X'₀ → Y'₀) =
      Homeomorph.ulift ∘ (uliftScheme.{u}.map f'₀) ∘ Homeomorph.ulift.symm := by
    funext x
    rfl
  change IsClosedMap f'₀
  rw [hcomp]
  exact Homeomorph.ulift.isClosedMap.comp (hclosed.comp Homeomorph.ulift.symm.isClosedMap)

private lemma uliftScheme_reflects_isClosedImmersion {X₀ Y₀ : Scheme.{0}} (f₀ : X₀ ⟶ Y₀)
    [h : IsClosedImmersion (uliftScheme.{u}.map f₀)] : IsClosedImmersion f₀ := by
  refine
    { stalkMap_surjective := fun x₀ => ?_
      isClosedEmbedding := ?_ }
  · have hsurj : Function.Surjective ((uliftScheme.{u}.map f₀).stalkMap (ULift.up x₀)) :=
      h.stalkMap_surjective (ULift.up x₀)
    have hcomm := uliftPresheafedMap_stalkMap.{u} f₀.toLRSHom (ULift.up x₀)
    have hbij₁ : Function.Bijective (uliftPresheafStalkIso.{u} X₀.presheaf (ULift.up x₀)).hom :=
      ConcreteCategory.bijective_of_isIso _
    have hLHS : Function.Surjective
        ((uliftPresheafedMap.{u} f₀.toLRSHom).stalkMap (ULift.up x₀) ≫
          (uliftPresheafStalkIso.{u} X₀.presheaf (ULift.up x₀)).hom) :=
      hbij₁.2.comp hsurj
    rw [hcomm] at hLHS
    intro y
    obtain ⟨w, hw⟩ := hLHS (ULift.up y)
    refine ⟨((uliftPresheafStalkIso.{u} Y₀.presheaf (ULift.up (f₀.base x₀))).hom w).down, ?_⟩
    exact congrArg ULift.down hw
  · have hce : Topology.IsClosedEmbedding (uliftScheme.{u}.map f₀) := h.isClosedEmbedding
    have hcomp : (f₀ : X₀ → Y₀) =
        Homeomorph.ulift ∘ (uliftScheme.{u}.map f₀) ∘ Homeomorph.ulift.symm := by
      funext x
      rfl
    rw [hcomp]
    exact Homeomorph.ulift.isClosedEmbedding.comp
      (hce.comp Homeomorph.ulift.symm.isClosedEmbedding)

private lemma uliftScheme_reflects_isSeparated {X₀ Y₀ : Scheme.{0}} (f₀ : X₀ ⟶ Y₀)
    [IsSeparated (uliftScheme.{u}.map f₀)] : IsSeparated f₀ := by
  refine ⟨?_⟩
  have hpb : IsPullback (uliftScheme.{u}.map (pullback.fst f₀ f₀))
      (uliftScheme.{u}.map (pullback.snd f₀ f₀))
      (uliftScheme.{u}.map f₀) (uliftScheme.{u}.map f₀) :=
    uliftScheme_isPullback.{u} (IsPullback.of_hasPullback f₀ f₀)
  let e : uliftScheme.{u}.obj (pullback f₀ f₀) ≅
      pullback (uliftScheme.{u}.map f₀) (uliftScheme.{u}.map f₀) := hpb.isoPullback
  have hdiag : uliftScheme.{u}.map (pullback.diagonal f₀) ≫ e.hom =
      pullback.diagonal (uliftScheme.{u}.map f₀) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpb.isoPullback_hom_fst, ← uliftScheme.{u}.map_comp,
        pullback.diagonal_fst, uliftScheme.{u}.map_id, pullback.diagonal_fst]
    · rw [Category.assoc, hpb.isoPullback_hom_snd, ← uliftScheme.{u}.map_comp,
        pullback.diagonal_snd, uliftScheme.{u}.map_id, pullback.diagonal_snd]
  have hdiag' : uliftScheme.{u}.map (pullback.diagonal f₀) =
      pullback.diagonal (uliftScheme.{u}.map f₀) ≫ e.inv := by
    rw [← hdiag, Category.assoc, e.hom_inv_id, Category.comp_id]
  have _ : IsClosedImmersion (uliftScheme.{u}.map (pullback.diagonal f₀)) := by
    rw [hdiag']
    infer_instance
  exact uliftScheme_reflects_isClosedImmersion.{u} (pullback.diagonal f₀)

private lemma ringHom_finiteType_of_ulift {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀]
    {R S : Type u} [CommRing R] [CommRing S]
    (eR : R₀ ≃+* R) (eS : S₀ ≃+* S) {φ₀ : R₀ →+* S₀} {φ : R →+* S}
    (hcomm : ∀ r₀ : R₀, φ (eR r₀) = eS (φ₀ r₀))
    (hφ : φ.FiniteType) : φ₀.FiniteType := by
  classical
  let _ : Algebra R S := φ.toAlgebra
  let _ : Algebra R₀ S₀ := φ₀.toAlgebra
  have hft : Algebra.FiniteType R S := hφ
  obtain ⟨s, hs⟩ := hft.out
  refine ⟨⟨s.image eS.symm, ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  have hy : eS y ∈ Algebra.adjoin R (s : Set S) := by
    rw [hs]
    exact Algebra.mem_top
  have key : ∀ z ∈ Algebra.adjoin R (s : Set S),
      eS.symm z ∈ Algebra.adjoin R₀ ((s.image eS.symm : Finset S₀) : Set S₀) := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro a ha
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
    · intro r
      have h1 : eS.symm (algebraMap R S r) = algebraMap R₀ S₀ (eR.symm r) := by
        apply eS.injective
        rw [eS.apply_symm_apply]
        change φ r = eS (φ₀ (eR.symm r))
        rw [← hcomm (eR.symm r), eR.apply_symm_apply]
      rw [h1]
      exact Subalgebra.algebraMap_mem _ _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Subalgebra.add_mem _ ha hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact Subalgebra.mul_mem _ ha hb
  simpa using key (eS y) hy

private lemma uliftScheme_isAffineOpen {X₀ : Scheme.{0}} {U₀ : X₀.Opens} (hU₀ : IsAffineOpen U₀) :
    IsAffineOpen (X := uliftScheme.{u}.obj X₀) ((uliftOpensEquiv.{u} X₀.toTopCat).symm U₀) := by
  let U : (uliftScheme.{u}.obj X₀).Opens := (uliftOpensEquiv.{u} X₀.toTopCat).symm U₀
  have _ : IsAffine U₀.toScheme := hU₀
  let e1 : U.toScheme ≅ uliftScheme.{u}.obj U₀.toScheme :=
    Scheme.forgetToLocallyRingedSpace.preimageIso
      (uliftLRSRestrictIso.{u} X₀.toLocallyRingedSpace U₀)
  let e : U.toScheme ≅ Spec (uliftCommRing.{u}.obj Γ(U₀.toScheme, ⊤)) :=
    e1 ≪≫ uliftScheme.{u}.mapIso U₀.toScheme.isoSpec ≪≫ uliftSchemeSpecIso.{u} _
  exact IsAffine.of_isIso e.hom

private lemma uliftScheme_reflects_locallyOfFiniteType {X₀ Y₀ : Scheme.{0}} (f₀ : X₀ ⟶ Y₀)
    [hf : LocallyOfFiniteType (uliftScheme.{u}.map f₀)] : LocallyOfFiniteType f₀ := by
  refine ⟨fun {U₀} hU₀ {V₀} hV₀ e₀ => ?_⟩
  let eY := uliftOpensEquiv.{u} Y₀.toTopCat
  let eX := uliftOpensEquiv.{u} X₀.toTopCat
  let U : (uliftScheme.{u}.obj Y₀).Opens := eY.symm U₀
  let V : (uliftScheme.{u}.obj X₀).Opens := eX.symm V₀
  have hU : eY U = U₀ := eY.apply_symm_apply U₀
  have hV : eX V = V₀ := eX.apply_symm_apply V₀
  have hUaff : IsAffineOpen U := uliftScheme_isAffineOpen.{u} hU₀
  have hVaff : IsAffineOpen V := uliftScheme_isAffineOpen.{u} hV₀
  have he : V ≤ (uliftScheme.{u}.map f₀) ⁻¹ᵁ U := by
    intro x hx
    exact e₀ hx
  have hft : ((uliftScheme.{u}.map f₀).appLE U V he).hom.FiniteType :=
    hf.finiteType_appLE hUaff hVaff he
  let eR : Γ(Y₀, U₀) ≃+* Γ(uliftScheme.{u}.obj Y₀, U) :=
    (Y₀.presheaf.mapIso (eqToIso (congrArg op hU.symm))).commRingCatIsoToRingEquiv.trans
      ULift.ringEquiv.symm
  let eS : Γ(X₀, V₀) ≃+* Γ(uliftScheme.{u}.obj X₀, V) :=
    (X₀.presheaf.mapIso (eqToIso (congrArg op hV.symm))).commRingCatIsoToRingEquiv.trans
      ULift.ringEquiv.symm
  refine ringHom_finiteType_of_ulift eR eS (fun r₀ => ?_) hft
  have hnat := f₀.c.naturality (eqToIso (congrArg op hU.symm)).hom
  have hmor :
      Y₀.presheaf.map (eqToIso (congrArg op hU.symm)).hom ≫
        f₀.app (eY U) ≫ X₀.presheaf.map (homOfLE (eX.monotone he)).op =
      f₀.app U₀ ≫ X₀.presheaf.map (homOfLE e₀).op ≫
        X₀.presheaf.map (eqToIso (congrArg op hV.symm)).hom := by
    calc Y₀.presheaf.map (eqToIso (congrArg op hU.symm)).hom ≫
            f₀.app (eY U) ≫ X₀.presheaf.map (homOfLE (eX.monotone he)).op
        = (Y₀.presheaf.map (eqToIso (congrArg op hU.symm)).hom ≫ f₀.app (eY U)) ≫
            X₀.presheaf.map (homOfLE (eX.monotone he)).op := (Category.assoc ..).symm
      _ = (f₀.app U₀ ≫ X₀.presheaf.map ((Opens.map f₀.base).map (eqToIso hU.symm).inv).op) ≫
            X₀.presheaf.map (homOfLE (eX.monotone he)).op := by
            exact congrArg (· ≫ _) hnat
      _ = f₀.app U₀ ≫ (X₀.presheaf.map ((Opens.map f₀.base).map (eqToIso hU.symm).inv).op ≫
            X₀.presheaf.map (homOfLE (eX.monotone he)).op) := Category.assoc ..
      _ = f₀.app U₀ ≫ (X₀.presheaf.map (homOfLE e₀).op ≫
            X₀.presheaf.map (eqToIso (congrArg op hV.symm)).hom) := by
            refine congrArg (f₀.app U₀ ≫ ·) ?_
            exact ((X₀.presheaf.map_comp _ _).symm.trans
              (congrArg X₀.presheaf.map (Subsingleton.elim _ _))).trans
              (X₀.presheaf.map_comp _ _)
  exact congrArg ULift.up (ConcreteCategory.congr_hom hmor r₀)

private lemma uliftScheme_reflects_isIntegral {X₀ : Scheme.{0}}
    [h : IsIntegral (uliftScheme.{u}.obj X₀)] : IsIntegral X₀ := by
  refine
    { nonempty := Nonempty.map ULift.down h.nonempty
      component_integral := fun U₀ hU₀ => ?_ }
  let eX := uliftOpensEquiv.{u} X₀.toTopCat
  let U : (uliftScheme.{u}.obj X₀).Opens := eX.symm U₀
  have hU : eX U = U₀ := eX.apply_symm_apply U₀
  have _ : Nonempty U := ⟨⟨ULift.up hU₀.some.1, hU₀.some.2⟩⟩
  have _ : IsDomain Γ(uliftScheme.{u}.obj X₀, U) := h.component_integral U
  let eR : Γ(X₀, U₀) ≃+* Γ(uliftScheme.{u}.obj X₀, U) :=
    (X₀.presheaf.mapIso (eqToIso (congrArg op hU.symm))).commRingCatIsoToRingEquiv.trans
      ULift.ringEquiv.symm
  exact Function.Injective.isDomain eR.toRingHom eR.injective

private lemma uliftScheme_reflects_geometricallyIntegral {X₀ Y₀ : Scheme.{0}} (f₀ : X₀ ⟶ Y₀)
    [hf : GeometricallyIntegral (uliftScheme.{u}.map f₀)] : GeometricallyIntegral f₀ := by
  refine ⟨fun L₀ _ y₀ Z₀ fst₀ snd₀ hpb₀ => ?_⟩
  let eL : uliftScheme.{u}.obj (Spec (CommRingCat.of L₀)) ≅ Spec (CommRingCat.of (ULift.{u} L₀)) :=
    uliftSchemeSpecIso.{u} (CommRingCat.of L₀)
  have hpb := uliftScheme_isPullback.{u} hpb₀
  have hpb' : IsPullback (uliftScheme.{u}.map fst₀) (uliftScheme.{u}.map snd₀ ≫ eL.hom)
      (uliftScheme.{u}.map f₀) (eL.inv ≫ uliftScheme.{u}.map y₀) := by
    refine hpb.of_iso (Iso.refl _) (Iso.refl _) eL (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  have _ : IsIntegral (uliftScheme.{u}.obj Z₀) :=
    hf.geometrically_isIntegral (eL.inv ≫ uliftScheme.{u}.map y₀)
      (uliftScheme.{u}.map fst₀) (uliftScheme.{u}.map snd₀ ≫ eL.hom) hpb'
  exact uliftScheme_reflects_isIntegral.{u}

private lemma uliftScheme_topologicalKrullDim (X₀ : Scheme.{0}) :
    topologicalKrullDim (uliftScheme.{u}.obj X₀) = topologicalKrullDim X₀ :=
  IsHomeomorph.topologicalKrullDim_eq Homeomorph.ulift Homeomorph.ulift.isHomeomorph

open CategoryTheory.MonoidalCategory in
open scoped CategoryTheory.MonObj in
private noncomputable def grpObjHomFunctor {C : Type*} [Category.{0} C]
    {D : Type*} [Category.{u} D] [CartesianMonoidalCategory D]
    (F : C ⥤ D) (hF : F.FullyFaithful)
    (A₀ : C) (A : D) [GrpObj A] (eA : F.obj A₀ ≅ A) : Cᵒᵖ ⥤ GrpCat.{0} :=
  let eHom : ∀ B₀ : C, (B₀ ⟶ A₀) ≃ (F.obj B₀ ⟶ A) := fun B₀ =>
    { toFun := fun φ => F.map φ ≫ eA.hom
      invFun := fun ψ => hF.preimage (ψ ≫ eA.inv)
      left_inv := fun φ => by
        dsimp only
        rw [Category.assoc, eA.hom_inv_id, Category.comp_id, hF.preimage_map]
      right_inv := fun ψ => by
        dsimp only
        rw [hF.map_preimage, Category.assoc, eA.inv_hom_id, Category.comp_id] }
  letI : ∀ B₀ : C, Group (B₀ ⟶ A₀) := fun B₀ => (eHom B₀).group
  { obj := fun B₀ => GrpCat.of (B₀.unop ⟶ A₀)
    map := fun {B₀ C₀} φ =>
      GrpCat.ofHom
        { toFun := fun g => φ.unop ≫ g
          map_one' := by
            apply (eHom C₀.unop).injective
            change F.map (φ.unop ≫ (eHom B₀.unop).symm 1) ≫ eA.hom =
              (eHom C₀.unop) ((eHom C₀.unop).symm 1)
            rw [(eHom C₀.unop).apply_symm_apply, F.map_comp, Category.assoc]
            change F.map φ.unop ≫ (eHom B₀.unop) ((eHom B₀.unop).symm 1) = 1
            rw [(eHom B₀.unop).apply_symm_apply]
            exact ((yonedaGrpObj A).map (F.map φ.unop).op).hom.map_one
          map_mul' := fun g₁ g₂ => by
            apply (eHom C₀.unop).injective
            have hmulB : eHom B₀.unop (g₁ * g₂) = eHom B₀.unop g₁ * eHom B₀.unop g₂ :=
              (eHom B₀.unop).apply_symm_apply _
            have hmulC : eHom C₀.unop ((φ.unop ≫ g₁) * (φ.unop ≫ g₂)) =
                eHom C₀.unop (φ.unop ≫ g₁) * eHom C₀.unop (φ.unop ≫ g₂) :=
              (eHom C₀.unop).apply_symm_apply _
            rw [hmulC]
            change F.map (φ.unop ≫ (g₁ * g₂)) ≫ eA.hom =
              (F.map (φ.unop ≫ g₁) ≫ eA.hom) * (F.map (φ.unop ≫ g₂) ≫ eA.hom)
            rw [F.map_comp, Category.assoc, F.map_comp, Category.assoc, F.map_comp, Category.assoc]
            change F.map φ.unop ≫ eHom B₀.unop (g₁ * g₂) = _
            rw [hmulB]
            exact ((yonedaGrpObj A).map (F.map φ.unop).op).hom.map_mul _ _ }
    map_id := fun B₀ => GrpCat.hom_ext (MonoidHom.ext fun g => Category.id_comp g)
    map_comp := fun {B₀ C₀ D₀} φ ψ =>
      GrpCat.hom_ext (MonoidHom.ext fun g => Category.assoc ψ.unop φ.unop g) }

open CategoryTheory.MonoidalCategory in
open scoped CategoryTheory.MonObj in
private lemma grpObj_of_fullyFaithful {C : Type*} [Category.{0} C] [CartesianMonoidalCategory C]
    {D : Type*} [Category.{u} D] [CartesianMonoidalCategory D]
    (F : C ⥤ D) (hF : F.FullyFaithful)
    (A₀ : C) (A : D) [GrpObj A]
    (eA : F.obj A₀ ≅ A) (eUnit : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    ∃ _ : GrpObj A₀, Nonempty ((𝟙_ C ⟶ A₀) ≃* (𝟙_ D ⟶ A)) := by
  let G₀ : Cᵒᵖ ⥤ GrpCat.{0} := grpObjHomFunctor F hF A₀ A eA
  let α : (G₀ ⋙ forget _).RepresentableBy A₀ :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ => by dsimp only [G₀, grpObjHomFunctor]; rfl }
  have hlift : ∀ f₁ f₂ : 𝟙_ C ⟶ A₀,
      CartesianMonoidalCategory.lift f₁ f₂ ≫
        (@HMul.hMul _ _ _ (@instHMul _ (G₀.obj (op (A₀ ⊗ A₀))).str.toMul)
          (CartesianMonoidalCategory.fst A₀ A₀) (CartesianMonoidalCategory.snd A₀ A₀)) =
      @HMul.hMul _ _ _ (@instHMul _ (G₀.obj (op (𝟙_ C))).str.toMul) f₁ f₂ := by
    intro f₁ f₂
    have h := (G₀.map (CartesianMonoidalCategory.lift f₁ f₂).op).hom.map_mul
      (CartesianMonoidalCategory.fst A₀ A₀) (CartesianMonoidalCategory.snd A₀ A₀)
    change CartesianMonoidalCategory.lift f₁ f₂ ≫ _ =
      @HMul.hMul _ _ _ (@instHMul _ (G₀.obj (op (𝟙_ C))).str.toMul)
        (CartesianMonoidalCategory.lift f₁ f₂ ≫ CartesianMonoidalCategory.fst A₀ A₀)
        (CartesianMonoidalCategory.lift f₁ f₂ ≫ CartesianMonoidalCategory.snd A₀ A₀) at h
    rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] at h
    exact h
  refine ⟨GrpObj.ofRepresentableBy A₀ G₀ α, ⟨?_⟩⟩
  let _ : GrpObj A₀ := GrpObj.ofRepresentableBy A₀ G₀ α
  let e12 : (𝟙_ C ⟶ A₀) ≃* (F.obj (𝟙_ C) ⟶ A) :=
    { toFun := fun φ => F.map φ ≫ eA.hom
      invFun := fun ψ => hF.preimage (ψ ≫ eA.inv)
      left_inv := fun φ => by
        dsimp only
        rw [Category.assoc, eA.hom_inv_id, Category.comp_id, hF.preimage_map]
      right_inv := fun ψ => by
        dsimp only
        rw [hF.map_preimage, Category.assoc, eA.inv_hom_id, Category.comp_id]
      map_mul' := fun f₁ f₂ => by
        have hmul : f₁ * f₂ = @HMul.hMul _ _ _ (@instHMul _ (G₀.obj (op (𝟙_ C))).str.toMul) f₁ f₂ :=
          hlift f₁ f₂
        rw [hmul]
        dsimp only [G₀, grpObjHomFunctor]
        change F.map (hF.preimage (((F.map f₁ ≫ eA.hom) * (F.map f₂ ≫ eA.hom)) ≫ eA.inv)) ≫ eA.hom =
          (F.map f₁ ≫ eA.hom) * (F.map f₂ ≫ eA.hom)
        rw [hF.map_preimage, Category.assoc, eA.inv_hom_id, Category.comp_id] }
  let isoUnitA : (yonedaGrpObj A).obj (op (F.obj (𝟙_ C))) ≅ (yonedaGrpObj A).obj (op (𝟙_ D)) :=
    (yonedaGrpObj A).mapIso eUnit.symm.op
  let e3 : (F.obj (𝟙_ C) ⟶ A) ≃* (𝟙_ D ⟶ A) :=
    { toFun := isoUnitA.hom.hom
      invFun := isoUnitA.inv.hom
      left_inv := fun x => ConcreteCategory.congr_hom isoUnitA.hom_inv_id x
      right_inv := fun y => ConcreteCategory.congr_hom isoUnitA.inv_hom_id y
      map_mul' := isoUnitA.hom.hom.map_mul }
  exact e12.trans e3

open CategoryTheory.MonoidalCategory in
open scoped CategoryTheory.MonObj in
private lemma pullback_grpObj_over_ulift {S₀ : Scheme.{0}} {S : Scheme.{u}}
    (eS : uliftScheme.{u}.obj S₀ ≅ S)
    (A₀ : Over S₀) (A : Over S) [GrpObj A]
    (eX : uliftScheme.{u}.obj A₀.left ≅ A.left)
    (hw : eX.hom ≫ A.hom = uliftScheme.{u}.map A₀.hom ≫ eS.hom) :
    ∃ _ : GrpObj A₀, Nonempty ((𝟙_ (Over S₀) ⟶ A₀) ≃* (𝟙_ (Over S) ⟶ A)) := by
  let F_over : Over S₀ ⥤ Over S :=
    { obj := fun B₀ => Over.mk (uliftScheme.{u}.map B₀.hom ≫ eS.hom)
      map := fun {B₀ C₀} φ => Over.homMk (uliftScheme.{u}.map φ.left) (by
        change uliftScheme.{u}.map φ.left ≫ uliftScheme.{u}.map C₀.hom ≫ eS.hom =
          uliftScheme.{u}.map B₀.hom ≫ eS.hom
        rw [← Category.assoc, ← uliftScheme.{u}.map_comp, Over.w])
      map_id := fun B₀ => Over.OverMorphism.ext (uliftScheme.{u}.map_id _)
      map_comp := fun φ ψ => Over.OverMorphism.ext (uliftScheme.{u}.map_comp _ _) }
  let F_over_ff : F_over.FullyFaithful :=
    { preimage := fun {B₀ C₀} ψ => Over.homMk (uliftSchemeFullyFaithful.{u}.preimage ψ.left) (by
        apply uliftScheme.{u}.map_injective
        rw [uliftScheme.{u}.map_comp, uliftSchemeFullyFaithful.{u}.map_preimage]
        have hψ : ψ.left ≫ uliftScheme.{u}.map C₀.hom ≫ eS.hom = uliftScheme.{u}.map B₀.hom ≫ eS.hom :=
          Over.w ψ
        rw [← Category.assoc] at hψ
        exact (cancel_mono eS.hom).mp hψ)
      map_preimage := fun {B₀ C₀} ψ => Over.OverMorphism.ext (uliftSchemeFullyFaithful.{u}.map_preimage _)
      preimage_map := fun {B₀ C₀} φ => Over.OverMorphism.ext (uliftSchemeFullyFaithful.{u}.preimage_map _) }
  let eA : F_over.obj A₀ ≅ A := Over.isoMk eX hw
  let eUnit : F_over.obj (𝟙_ (Over S₀)) ≅ 𝟙_ (Over S) := Over.isoMk eS (by
    change eS.hom ≫ 𝟙 S = uliftScheme.{u}.map (𝟙 S₀) ≫ eS.hom
    rw [uliftScheme.{u}.map_id, Category.id_comp, Category.comp_id])
  exact grpObj_of_fullyFaithful F_over F_over_ff A₀ A eA eUnit

open CategoryTheory.MonoidalCategory in
open scoped CategoryTheory.MonObj in
private lemma exists_type0_model {K₀ : Type} [Field K₀] [NumberField K₀]
    {K : Type u} [Field K] [NumberField K] (eK : K₀ ≃+* K)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] :
    ∃ (A₀ : Over (Spec (CommRingCat.of K₀))) (_ : GrpObj A₀),
      IsProper A₀.hom ∧ GeometricallyIntegral A₀.hom ∧
      topologicalKrullDim A₀.left = topologicalKrullDim A.left ∧
      Nonempty ((𝟙_ (Over (Spec (CommRingCat.of K₀))) ⟶ A₀) ≃*
        (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A)) := by
  let S₀ : Scheme.{0} := Spec (CommRingCat.of K₀)
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  let eK_lift : uliftCommRing.{u}.obj (CommRingCat.of K₀) ≅ CommRingCat.of K :=
    (ULift.ringEquiv.trans eK).toCommRingCatIso
  let eS : uliftScheme.{u}.obj S₀ ≅ S :=
    uliftSchemeSpecIso.{u} (CommRingCat.of K₀) ≪≫ Scheme.Spec.mapIso eK_lift.symm.op
  have _ : Small.{0} A.left := small_carrier_of_proper_over_numberField A.hom
  have hΓ : ∀ U : A.left.Opens, Small.{0} Γ(A.left, U) :=
    small_sections_of_proper_geometricallyIntegral A.hom
  obtain ⟨X₀, ⟨eX⟩⟩ := exists_uliftScheme_iso.{u} A.left hΓ
  let f₀ : X₀ ⟶ S₀ := uliftSchemeFullyFaithful.{u}.preimage (eX.hom ≫ A.hom ≫ eS.inv)
  have hf₀_map : uliftScheme.{u}.map f₀ = eX.hom ≫ A.hom ≫ eS.inv :=
    uliftSchemeFullyFaithful.{u}.map_preimage _
  have _ : IsProper (uliftScheme.{u}.map f₀) := by
    rw [hf₀_map]
    have _ : IsProper eX.hom := {}
    have _ : IsProper eS.inv := {}
    infer_instance
  have _ : GeometricallyIntegral (uliftScheme.{u}.map f₀) := by
    refine ⟨fun L _ y Z fst snd hpb => ?_⟩
    rw [hf₀_map] at hpb
    have hpb' : IsPullback (fst ≫ eX.hom) snd A.hom (y ≫ eS.hom) := by
      refine hpb.of_iso (Iso.refl _) eX (Iso.refl _) eS ?_ ?_ ?_ ?_
      · simp
      · simp
      · simp
      · simp
    exact GeometricallyIntegral.geometrically_isIntegral (y ≫ eS.hom) (fst ≫ eX.hom) snd hpb'
  have hProp₀ : IsProper f₀ :=
    { toIsSeparated := uliftScheme_reflects_isSeparated.{u} f₀
      toUniversallyClosed := uliftScheme_reflects_universallyClosed.{u} f₀
      toLocallyOfFiniteType := uliftScheme_reflects_locallyOfFiniteType.{u} f₀ }
  have hGeo₀ : GeometricallyIntegral f₀ := uliftScheme_reflects_geometricallyIntegral.{u} f₀
  let A₀ : Over S₀ := Over.mk f₀
  have hdim₀ : topologicalKrullDim A₀.left = topologicalKrullDim A.left :=
    (uliftScheme_topologicalKrullDim.{u} X₀).symm.trans
      (IsHomeomorph.topologicalKrullDim_eq eX.hom.homeomorph eX.hom.homeomorph.isHomeomorph)
  have hw : eX.hom ≫ A.hom = uliftScheme.{u}.map A₀.hom ≫ eS.hom := by
    change eX.hom ≫ A.hom = uliftScheme.{u}.map f₀ ≫ eS.hom
    rw [hf₀_map, Category.assoc, Category.assoc, eS.inv_hom_id, Category.comp_id]
  obtain ⟨hGrp₀, hePts⟩ := pullback_grpObj_over_ulift.{u} eS A₀ A eX hw
  exact ⟨A₀, hGrp₀, hProp₀, hGeo₀, hdim₀, hePts⟩

/-- In any group, bounding the prime orders and `p`-primary exponents yields a single global
exponent killing every element of finite order. -/
private lemma finOrder_pow_eq_one_of_prime_and_primary {G : Type*} [Group G]
    (P : ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p : ℕ, Nat.Prime p → P < p → ∀ x : G, x ^ p = 1 → x = 1)
    (hprim : ∀ p : ℕ, Nat.Prime p → ∀ x : G, ∀ k : ℕ, x ^ (p ^ k) = 1 → x ^ (p ^ e p) = 1)
    {x : G} (hx : IsOfFinOrder x) :
    x ^ (∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ e p) = 1 := by
  let S : Finset ℕ := (Finset.range (P + 1)).filter Nat.Prime
  let N : ℕ := ∏ p ∈ S, p ^ e p
  have hN_pos : 0 < N :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos (e p)
  set m := orderOf x
  have hm_pos : 0 < m := hx.orderOf_pos
  suffices hdiv : m ∣ N by
    exact orderOf_dvd_iff_pow_eq_one.mp hdiv
  rw [← Nat.factorization_le_iff_dvd hm_pos.ne' hN_pos.ne']
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hpm : p ∣ m
    · have hp_le : p ≤ P := by
        by_contra hgt
        push Not at hgt
        let y : G := x ^ (m / p)
        have hyp : y ^ p = 1 := by
          dsimp [y]
          rw [← pow_mul, Nat.div_mul_cancel hpm]
          exact pow_orderOf_eq_one x
        have hy1 : y = 1 := hprime p hp hgt y hyp
        have hdvd : m ∣ m / p := orderOf_dvd_iff_pow_eq_one.mpr hy1
        have hq_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hpm) hp.pos
        have hle : m ≤ m / p := Nat.le_of_dvd hq_pos hdvd
        have hlt : m / p < m := Nat.div_lt_self hm_pos hp.one_lt
        omega
      let k : ℕ := m.factorization p
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      let r : ℕ := m / p ^ k
      have hmr : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · rw [h0, mul_zero] at hmr
          omega
        · exact hpos
      have hpow : (x ^ r) ^ (p ^ k) = 1 := by
        rw [← pow_mul, mul_comm, hmr]
        exact pow_orderOf_eq_one x
      have hkill : (x ^ r) ^ (p ^ e p) = 1 := hprim p hp (x ^ r) k hpow
      rw [← pow_mul] at hkill
      have hdvd_m : m ∣ r * p ^ e p := orderOf_dvd_iff_pow_eq_one.mpr hkill
      rw [← hmr, mul_comm (p ^ k) r] at hdvd_m
      have hpk_dvd_pe : p ^ k ∣ p ^ e p := (Nat.mul_dvd_mul_iff_left hr_pos).mp hdvd_m
      have hk_le : k ≤ e p := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpk_dvd_pe
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      have hpe_dvd_N : p ^ e p ∣ N := Finset.dvd_prod_of_mem (fun q => q ^ e q) hpS
      have he_le : e p ≤ N.factorization p := by
        have h1 :=
          (Nat.factorization_le_iff_dvd (pow_pos hp.pos (e p)).ne' hN_pos.ne').mpr hpe_dvd_N p
        simpa [hp.factorization_pow] using h1
      exact hk_le.trans he_le
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

/-- A group isomorphism preserves the extended cardinality of the torsion subset. -/
private lemma encard_isOfFinOrder_le_of_mulEquiv {G : Type*} {H : Type*} [Group G] [Group H]
    (e : G ≃* H) {B : ℕ∞}
    (hB : ({x : G | IsOfFinOrder x} : Set G).encard ≤ B) :
    ({y : H | IsOfFinOrder y} : Set H).encard ≤ B := by
  have himg : e '' ({x : G | IsOfFinOrder x} : Set G) = {y : H | IsOfFinOrder y} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩
    · intro hy
      obtain ⟨n, hn, hyn⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
      refine ⟨e.symm y, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩, e.apply_symm_apply y⟩
      rw [← map_pow, hyn, map_one]
  rw [← himg]
  exact (Set.encard_image_le e _).trans hB

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_torsion_conjecture.main := by
  intro h1 h2 h3 K _ _ g
  classical
  have _ : Small.{0} K := small_of_numberField K
  let K₀ : Type := Shrink.{0} K
  let eK_eq : K₀ ≃ K := (equivShrink K).symm
  let _ : Field K₀ := eK_eq.field
  let eK : K₀ ≃+* K :=
    { toFun := eK_eq
      invFun := eK_eq.symm
      left_inv := eK_eq.left_inv
      right_inv := eK_eq.right_inv
      map_mul' := fun _ _ => eK_eq.apply_symm_apply _
      map_add' := fun _ _ => eK_eq.apply_symm_apply _ }
  have _ : NumberField K₀ := NumberField.of_ringEquiv K K₀ eK.symm
  obtain ⟨P, hP⟩ := h1 K₀ g
  have hex : ∀ p : ℕ, ∃ e : ℕ, Nat.Prime p →
      ∀ (A₀ : Over (Spec (CommRingCat.of K₀))) [GrpObj A₀]
        [IsProper A₀.hom] [GeometricallyIntegral A₀.hom],
        topologicalKrullDim A₀.left = (g : WithBot ℕ∞) →
        ∀ (x : 𝟙_ (Over (Spec (CommRingCat.of K₀))) ⟶ A₀) (k : ℕ),
          x ^ (p ^ k) = 1 → x ^ (p ^ e) = 1 := by
    intro p
    by_cases hp : Nat.Prime p
    · obtain ⟨e, he⟩ := h2 K₀ g p hp
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose e he using hex
  let N : ℕ := ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ e p
  have hN_pos : 0 < N :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos (e p)
  refine ⟨N ^ (2 * g), fun A _ _ _ hdim => ?_⟩
  obtain ⟨A₀, hGrp₀, hProp₀, hGeo₀, hdim₀, ⟨ePts⟩⟩ := exists_type0_model eK A
  have hdim_A₀ : topologicalKrullDim A₀.left = (g : WithBot ℕ∞) := hdim₀.trans hdim
  have hsub : ({x : (𝟙_ (Over (Spec (CommRingCat.of K₀))) ⟶ A₀) | IsOfFinOrder x} : Set _) ⊆
      ({x : (𝟙_ (Over (Spec (CommRingCat.of K₀))) ⟶ A₀) | x ^ N = 1} : Set _) := by
    intro x hx
    exact finOrder_pow_eq_one_of_prime_and_primary P e (hP A₀ hdim_A₀)
      (fun p hp => he p hp A₀ hdim_A₀) hx
  have hcard₀ :
      ({x : (𝟙_ (Over (Spec (CommRingCat.of K₀))) ⟶ A₀) | IsOfFinOrder x} : Set _).encard
        ≤ ((N ^ (2 * g) : ℕ) : ℕ∞) :=
    (Set.encard_le_encard hsub).trans (h3 K₀ g N hN_pos A₀ hdim_A₀)
  exact encard_isOfFinOrder_le_of_mulEquiv ePts hcard₀

end OMA.R_wp_torsion_conjecture_R1

import Canon.Lemmas.CategoryTheory.Triangulated.FiniteCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.ShiftedUnits
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ValueBaseChange

/-!
# Finitely generated values at finite algebras

Functions on a scheme act on all sheaves, and pullbacks are linear for this action.  Let `e` be an
exact functor on the sheaves on a prestack, and let `R` be a noetherian algebra.  If the values of
`e` at a family over `R` are finitely generated in the degrees from `n` on, then so are the values
at its base change to a finite `R`-algebra.

## Main definition and results

* `SatakeTheory.MainEquivalence.linearFunctions`: the action of functions.
* `SatakeTheory.MainEquivalence.linear_hoPull`: pullbacks.
* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange.finite_value`
* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange.finite_value_of_faithfullyFlat`: finitely
  generated values descend along faithfully flat maps of algebras.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits Opposite DerivedGeometry InfinityCat SSet
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {S S' : Prestack k} {R : Type*} [CommRing R]
  (f : R →+* End (unitObject S))

/-- Functions act on all sheaves. -/
abbrev linearFunctions : Linear R (StableHomotopy (isStableCategory_qcoh S)) :=
  haveI := quasicategory_dgAlgebra k
  letI hm := isCoCartesianFamily_moduleFamilyProj k
  letI := linearOfUnit ((colourFunction hm S).toRingHom.comp f)
  linearOfFaithful R (toColours hm S)

theorem smul_id_unitObject (r : R) :
    letI := linearFunctions f
    r • 𝟙 (unitObject S) = f r := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let := linearOfUnit ((colourFunction hm S).toRingHom.comp f)
  let := linearFunctions f
  have : (toColours hm S).Linear R := linear_linearOfFaithful R _
  refine (toColours hm S).map_injective ?_
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  refine (Category.comp_id (unitScalar _ ((toColours hm S).obj (unitObject S)))).trans ?_
  rw [unitScalar_of_iso (unitColour hm S)]
  change (unitColour hm S).hom ≫ ((unitColour hm S).inv ≫ (toColours hm S).map (f r) ≫
    (unitColour hm S).hom) ≫ (unitColour hm S).inv = _
  simp

/-- All endomorphisms of the shifts of the structure sheaf are functions. -/
theorem surjective_smul_id_shift (hf : Function.Surjective f) (j : ℤ) :
    letI := linearFunctions f
    Function.Surjective fun r : R => r • 𝟙 ((unitObject S)⟦j⟧) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let := linearOfUnit ((colourFunction hm S).toRingHom.comp f)
  let := linearFunctions f
  let T := toColours hm S
  have : T.Linear R := linear_linearOfFaithful R _
  let : T.CommShift ℤ := (chosenColours hm S).commShift
  intro a
  let e : T.obj ((unitObject S)⟦j⟧) ≅ (𝟙_ (ColoursQCoh hm S))⟦j⟧ :=
    (T.commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso (unitColour hm S)
  obtain ⟨b, hb⟩ := exists_unitScalar_shift_eq (e.inv ≫ T.map a ≫ e.hom)
  obtain ⟨r, hr⟩ := ((colourFunction hm S).surjective.comp hf) b
  refine ⟨r, T.map_injective ?_⟩
  change T.map (r • 𝟙 _) = _
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  refine (Category.comp_id (unitScalar _ (T.obj _))).trans ?_
  rw [← cancel_mono e.hom]
  refine (comp_unitScalar _ e.hom).symm.trans ?_
  refine (congrArg (fun b => e.hom ≫ unitScalar b _) hr).trans ?_
  rw [hb]
  simp

/-- Pullbacks are linear over functions. -/
theorem linear_hoPull {g : S' ⟶ S} {f' : R →+* End (unitObject S')}
    (h : ∀ r, pullFunction g (f r) = f' r) :
    letI := linearFunctions f
    letI := linearFunctions f'
    (hoPull g).Linear R := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let := linearOfUnit ((colourFunction hm S).toRingHom.comp f)
  let := linearOfUnit ((colourFunction hm S').toRingHom.comp f')
  let := linearFunctions f
  let := linearFunctions f'
  have : (toColours hm S).Linear R := linear_linearOfFaithful R _
  have : (toColours hm S').Linear R := linear_linearOfFaithful R _
  have : (pullbackColourMap hm g).Linear R := linear_of_mapUnit _ fun r =>
    (colourFunction_pullFunction hm g (f r)).symm.trans (congrArg (colourFunction hm S') (h r))
  exact linear_of_comp_iso (toColoursPull hm g)

namespace AffineFamily

open Triangulated

variable {Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] {F : AffineFamily Y R}
  {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ D} [e.Additive]

/-- Finitely generated values in terms of the action of functions. -/
theorem finite_value_iff {i : ℤ} : Module.Finite R (F.Value e i) ↔
    HasFiniteArrows (e.obj (unitObject Y)) fun r =>
      (e.map (F.push.map (F.functions r).asHom))⟦i⟧' :=
  let : Module R (e.obj (unitObject Y) ⟶ (e.obj F.image)⟦i⟧) :=
    inferInstanceAs (Module R (F.Value e i))
  (hasFiniteArrows_iff (R := R) (X := e.obj (unitObject Y)) (Y := (e.obj F.image)⟦i⟧)
    (ν := fun r => F.scalars e i r) fun _ _ => rfl).symm

variable [HasZeroObject D] [Pretriangulated D] [e.CommShift ℤ] [e.IsTriangulated]

/-- **Finitely generated values** at finite algebras. -/
theorem IsBaseChange.finite_value [IsNoetherianRing R] {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra R R'] [Module.Finite R R'] {F' : AffineFamily Y R'} (h : F.IsBaseChange F') {m n : ℤ}
    (hm : ∀ M : StableHomotopy (isStableCategory_qcoh F.base),
      (∀ i : ℤ, i ≠ 0 → Subsingleton (unitObject F.base ⟶ M⟦i⟧)) →
        ∀ i > m, Subsingleton (e.obj (unitObject Y) ⟶ (e.obj (F.push.obj M))⟦i⟧))
    (hn : ∀ i ≥ n, Module.Finite R (F.Value e i)) {i : ℤ} (hi : n ≤ i) :
    Module.Finite R' (F'.Value e i) := by
  obtain ⟨g, ⟨α⟩, hg⟩ := h
  have hO' := (factorsFiniteSums_unitObject F'.isStronglyInitial_point F'.proj_point).1
  have := isLeftAdjoint_hoPull F.isStronglyInitial_point F.proj_point g
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh F.base) (preservesSmallColimits_underlyingPullback_field F.map)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh F.base)
    (hD := isStableCategory_qcoh F'.base) (preservesSmallColimits_underlyingPullback_field g)
  let := F.adj.rightAdjointCommShift ℤ
  have := F.adj.commShift_of_leftAdjoint ℤ
  have := F.adj.isTriangulated_rightAdjoint
  let P := Adjunction.ofIsLeftAdjoint (hoPull g)
  let p := (hoPull g).rightAdjoint
  have := P.right_adjoint_additive
  have := F'.adj.right_adjoint_additive
  let j := eqToIso (hoPull_obj_unitObject g)
  let f : R →+* End (unitObject F.base) := F.functions.toRingEquiv.toRingHom
  let f' : R →+* End (unitObject F'.base) :=
    F'.functions.toRingEquiv.toRingHom.comp (algebraMap R R')
  let := linearFunctions f
  let := linearFunctions f'
  have : (hoPull g).Linear R := linear_hoPull f fun r => eq_of_heq <|
    (CategoryTheory.comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq _ _).trans (hg r))
  have hp : p.Linear R :=
    ⟨fun f r => (P.homEquiv _ _).symm.injective (by simp [Adjunction.homEquiv_counit])⟩
  have hM (i : ℤ) (hi : i ≠ 0) :
      Subsingleton (unitObject F.base ⟶ (p.obj (unitObject F'.base))⟦i⟧) :=
    subsingleton_hom_rightAdjoint P j
      (subsingleton_unitObject_shift F'.isStronglyInitial_point F'.proj_point hi)
  let φ : R' →ₗ[R] (unitObject F'.base ⟶ unitObject F'.base) :=
    { F'.functions.toRingEquiv.toAddEquiv with
      map_smul' := fun r s => by
        refine (congrArg F'.functions (Algebra.smul_def r s)).trans ((map_mul _ _ _).trans ?_)
        refine (congrArg ((F'.functions s).asHom ≫ ·) (smul_id_unitObject f' r).symm).trans ?_
        exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r • ·) (Category.comp_id _)) }
  have : Module.Finite R (unitObject F'.base ⟶ unitObject F'.base) :=
    Module.Finite.of_surjective φ F'.functions.surjective
  have := finite_hom_rightAdjoint (R := R) P j
  have key := hasFiniteArrows_shift
    (fun i => subsingleton_unitObject_shift F.isStronglyInitial_point F.proj_point)
    (surjective_smul_id_shift f F.functions.surjective) (G := F.push ⋙ e)
    (y := e.obj (unitObject Y)) hm (fun i hi => (finite_value_iff.1 (hn i hi)).mono fun r =>
      ⟨r, congrArg (fun a => (e.map (F.push.map a))⟦i⟧' ) (smul_id_unitObject f r)⟩) hM hi
  let ρ : p ⋙ F.push ≅ F'.push := ((F.adj.comp P).ofNatIsoLeft α).rightAdjointUniq F'.adj
  have h : HaveSameArrows (p ⋙ (F.push ⋙ e) ⋙ shiftFunctor D i) (e.obj (unitObject Y))
      (F'.push ⋙ e ⋙ shiftFunctor D i) (e.obj (unitObject Y)) :=
    .of_iso (Functor.isoWhiskerRight ρ (e ⋙ shiftFunctor D i)) (Iso.refl _)
  have key' := HasFiniteArrows.of_haveSameArrows h (M := unitObject F'.base)
    (ν := fun r : R => r • 𝟙 _) (key.mono fun r => ⟨r, by
      change ((F.push ⋙ e).map (p.map (r • 𝟙 _)))⟦i⟧' = _
      rw [p.map_smul, CategoryTheory.Functor.map_id]⟩)
  exact finite_value_iff.2 (key'.mono fun r => ⟨algebraMap R R' r,
    congrArg (fun a => (e.map (F'.push.map a))⟦i⟧' ) (smul_id_unitObject f' r).symm⟩)

/-- **Finitely generated values descend** along faithfully flat base changes. -/
theorem IsBaseChange.finite_value_of_faithfullyFlat
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) e]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F.push]
    (hy : CompactThick.factorsFiniteSums.{u} D (e.obj (unitObject Y))) {R' : Type u} [CommRing R']
    [Algebra k R'] [Algebra R R'] [Module.FaithfullyFlat R R'] {F' : AffineFamily Y R'}
    (h : F.IsBaseChange F') {m : ℤ} (hm : ∀ M : StableHomotopy (isStableCategory_qcoh F.base),
      (∀ i : ℤ, i ≠ 0 → Subsingleton (unitObject F.base ⟶ M⟦i⟧)) →
        ∀ i > m, Subsingleton (e.obj (unitObject Y) ⟶ (e.obj (F.push.obj M))⟦i⟧)) {i : ℤ}
    (hi : Module.Finite R' (F'.Value e i)) : Module.Finite R (F.Value e i) := by
  obtain ⟨θ, -⟩ := h.exists_linearEquiv_of_flat_algebra e hy hm
  have := Module.Finite.equiv (θ i).symm
  exact .of_finite_tensorProduct_of_faithfullyFlat R'

end AffineFamily

end SatakeTheory.MainEquivalence

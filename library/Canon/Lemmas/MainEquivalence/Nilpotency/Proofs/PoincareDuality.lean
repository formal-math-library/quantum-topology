import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SectionsOverCurve
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.TraceFunctional
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.BundleImages
import Canon.Lemmas.MainEquivalence.NilpotentCone.Proofs.SectionsAtPoint
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.BundleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.GapCrystal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemForms
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PointParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# Poincaré duality for vector bundles with a connection

Let `O` be a prestack that is equivalent to the point.  On `O × X_dR`, for a smooth projective
curve `X`, the maps from a sheaf with a dual to the second shift of the structure sheaf are dual to
its sections.  Vector bundles have no sections in negative degrees, as these are determined at a
point of the curve.  So they have no cohomology above degree two.

## Main results

* `SatakeTheory.MainEquivalence.exists_poincareDuality`: duality.
* `SatakeTheory.MainEquivalence.subsingleton_hom_shift`: no cohomology above degree two.
-/

universe u

open CategoryTheory MonoidalCategory SSet AlgebraicGeometry DerivedGeometry InfinityCat Opposite
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor Simplicial
open DerivedGeometry.TrivialTorsors (isStronglyInitial_resolvedGround resolvedGround)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours linearColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftToColours commShiftRightColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Vector bundles on a contractible prestack have sections in degree zero alone. -/
theorem subsingleton_shift_hom_of_isPointwiseEquivalence {O : Prestack k}
    (hO : IsPointwiseEquivalence (toPoint O)) {E : ColoursQCoh hm O}
    (hE : toSkeleton E ∈ bundleClasses O) {m : ℤ} (h : m ≠ 0) :
    Subsingleton ((𝟙_ (ColoursQCoh hm O))⟦m⟧ ⟶ E) := by
  obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_of_isPointwiseEquivalence hO
  obtain ⟨n, e, f, hef⟩ := MainEquivalence.exists_coordinates (hm := hm) hE hw
  have : Subsingleton ((𝟙_ (ColoursQCoh hm O))⟦m⟧ ⟶ 𝟙_ _) := by
    let G := pullbackColourMap hm (toPoint O)
    have : G.IsEquivalence := isEquivalence_pullbackColourMap hm _
      (LanglandsSpectral.isEquivalence_points_of_isPointwiseEquivalence hO)
    have := subsingleton_hom_unit_shift hm (neg_ne_zero.2 h)
    let i := (Functor.Monoidal.εIso G).symm
    refine ((shiftEquiv (ColoursQCoh hm O) m).toAdjunction.homEquiv _ _).subsingleton_congr.2 ?_
    exact ((Functor.FullyFaithful.ofFullyFaithful G).homEquiv.trans (i.homCongr
      ((G.commShiftIso (-m)).app _ ≪≫ (shiftFunctor _ (-m)).mapIso i))).symm.subsingleton
  refine ⟨fun a b => ?_⟩
  rw [← Category.comp_id a, ← Category.comp_id b, ← hef, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Category.assoc, ← Category.assoc, Subsingleton.elim (a ≫ f i) (b ≫ f i)]

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {O : Prestack k} (hO : IsPointwiseEquivalence (toPoint O))

include hO

/-- Vector bundles along a curve have no sections in negative degrees. -/
theorem subsingleton_shift_hom {K : ColoursQCoh hm (prod O (schemeDeRham X))}
    (hK : toSkeleton K ∈ bundleClasses (prod O (schemeDeRham X))) {m : ℤ} (h : 0 < m) :
    Subsingleton ((𝟙_ (ColoursQCoh hm (prod O (schemeDeRham X))))⟦m⟧ ⟶ K) := by
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  obtain ⟨w, hw, ha⟩ := exists_isStronglyInitial_of_isPointwiseEquivalence hO
  obtain ⟨z⟩ := Tori.nonempty_tuplePoint (k := k) (X := X) (Labels.{u} 0)
  let x : point k ⟶ schemeDeRham X := z ≫ tupleEntry (0 : Fin 1)
  let Y := prod O (schemeDeRham X)
  let U := CoarseFunctor.toColours hm Y
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm Y
  let i : U.obj ((unitObject Y)⟦m⟧) ≅ (𝟙_ (ColoursQCoh hm Y))⟦m⟧ :=
    (U.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e
  let j : U.obj (U.objPreimage K) ≅ K := U.objObjPreimageIso K
  refine (i.homCongr j).subsingleton_congr.1
    ((Functor.FullyFaithful.ofFullyFaithful U).homEquiv.subsingleton_congr.1 ⟨fun f f' => ?_⟩)
  refine eq_of_map_atPoint hw (fun a n hn => ?_) (L := U.objPreimage K) (by
    rwa [← CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨j⟩] at hK) x (fun y a n hn => ?_) ?_
  · rcases hn.lt_or_gt with h | h
    · exact Tori.connectiveHo_unitSheaf O _ a n h
    · exact Tori.homologyVanishes_structureSheaf ha a h
  · exact (homologyVanishes_valueTuple_iff_of_isShift (isShift_shift (unitObject Y) m) y n).2
      (fun a => Tori.connectiveHo_unitSheaf _ y a _ (by omega)) a
  · let V := CoarseFunctor.toColours hm O
    let G := pullbackColourMap hm (CoarseFunctor.atPoint O x)
    let κ : hoPull (CoarseFunctor.atPoint O x) ⋙ V ≅ U ⋙ G :=
      toColoursPull hm (CoarseFunctor.atPoint O x)
    let i' := κ.app ((unitObject Y)⟦m⟧) ≪≫ G.mapIso i ≪≫ (G.commShiftIso m).app _ ≪≫
      (shiftFunctor _ m).mapIso (Functor.Monoidal.εIso G).symm
    have := subsingleton_shift_hom_of_isPointwiseEquivalence hm hO (E := G.obj K) (m := m)
      (toSkeleton_pullbackColourMap hm _ K ▸ pullbackClass_mem_bundleClasses _ hK) h.ne'
    exact ((Functor.FullyFaithful.ofFullyFaithful V).homEquiv.trans
      (i'.homCongr (κ.app _ ≪≫ G.mapIso j))).subsingleton.elim _ _

/-- **Poincaré duality** for sheaves with duals on the de Rham space of a curve. -/
theorem exists_poincareDuality :
    ∃ ν : (𝟙_ (ColoursQCoh hm (prod O (schemeDeRham X))) ⟶ (𝟙_ _)⟦(2 : ℤ)⟧) →ₗ[k] k,
      ∀ (K K' : ColoursQCoh hm (prod O (schemeDeRham X))) [ExactPairing K K']
        (A : (K ⟶ (𝟙_ _)⟦(2 : ℤ)⟧) →ₗ[k] k), ∃ s : 𝟙_ _ ⟶ K, ∀ κ, A κ = ν (s ≫ κ) := by
  let p : prod O (schemeDeRham X) ⟶ (LanglandsTheory.CrystalPoint.schemePrestack X).deRham :=
    prod.snd O (schemeDeRham X)
  have h : IsPointwiseEquivalence p := isPointwiseEquivalence_prodSnd hO _
  have : (pullbackColourMap hm p).IsEquivalence := isEquivalence_pullbackColourMap hm _
    (LanglandsSpectral.isEquivalence_points_of_isPointwiseEquivalence h)
  obtain ⟨ν, hν⟩ := exists_traceFunctional hm p
  refine ⟨ν, fun K K' _ A => ?_⟩
  obtain ⟨s, hs⟩ := (hν K K').2 A
  exact ⟨s, fun κ => (LinearMap.congr_fun hs κ).symm⟩

/-- **Vector bundles have no cohomology above degree two.** -/
theorem subsingleton_hom_shift {K : ColoursQCoh hm (prod O (schemeDeRham X))}
    (hK : toSkeleton K ∈ bundleClasses (prod O (schemeDeRham X))) {n : ℤ} (hn : 2 < n) :
    Subsingleton (K ⟶ (𝟙_ _)⟦n⟧) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  let C := ColoursQCoh hm (prod O (schemeDeRham X))
  obtain ⟨K', ⟨_⟩, -, -⟩ := exists_exactPairing_of_mem_bundleClasses hK
  obtain ⟨L, ⟨_⟩⟩ := InfinityCat.Operators.exists_exactPairing_shift (W := K) (W' := K') (-m)
  obtain ⟨ν, hν⟩ := exists_poincareDuality hm X hO
  have hs : Subsingleton (𝟙_ C ⟶ K⟦-m⟧) :=
    ((shiftEquiv C m).toAdjunction.homEquiv (𝟙_ C) K).subsingleton_congr.1
      (subsingleton_shift_hom hm X hO hK (by omega))
  have : Subsingleton (K⟦-m⟧ ⟶ (𝟙_ C)⟦(2 : ℤ)⟧) :=
    subsingleton_of_forall_eq 0 fun κ => (Module.forall_dual_apply_eq_zero_iff k κ).1 fun A => by
      obtain ⟨s, hA⟩ := hν (K⟦-m⟧) L A
      rw [hA, hs.elim s 0, Limits.zero_comp, map_zero]
  exact (((shiftEquiv' C (-m) m (by omega)).toAdjunction.homEquiv K _).trans
    ((Iso.refl K).homCongr ((shiftFunctorAdd C 2 m).app (𝟙_ C)).symm)).subsingleton_congr.1 this

end SatakeTheory.MainEquivalence

end

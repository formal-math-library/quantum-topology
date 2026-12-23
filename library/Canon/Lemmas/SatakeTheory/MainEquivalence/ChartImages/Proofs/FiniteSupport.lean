import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactMaps
import Canon.Lemmas.CategoryTheory.Triangulated.LocalEmbedding
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Generators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors

/-!
# Compact half-twisted crystals are supported on finitely many charts

Half-twisted crystals have compact generators that are summands of values at compact crystals on
charts of the left adjoints of restriction.  So a compact half-twisted crystal has no maps to those
that vanish on finitely many charts, which depend on it, and none to those in low degrees.

## Main results

* `SatakeTheory.MainEquivalence.exists_finset_isZero`: crystals that vanish on a chart.
* `SatakeTheory.MainEquivalence.exists_forall_eq_zero_of_charts`: maps out of compact crystals.
* `SatakeTheory.MainEquivalence.exists_finset_support`: compact half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open Limits Triangulated SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.ClassicalPrestack (pointSpec smooth_of_smooth_map)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh isCocomplete_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction areNaturallyEquivalent_pointRestriction)
open Simplicial SSet InfinityCat

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Generators

variable {V : ClassicalPrestack k} {L : StackLine V} {w : (squareRootGerbe L).obj}

/-- Maps out of a summand of the value at a crystal on a chart of the left adjoint of restriction
vanish if those out of the crystal do. -/
theorem eq_zero_of_isUniversalArrow {M : PointCrystals w}
    {B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {e : Edge M.as.as ((pointRestriction (squareRootGerbe L) w).app _ B)}
    (he : IsUniversalArrow _ e) {A : HoHalfTwisted L} (r : Retract (hoObj A.as.as.1) (hoObj B))
    {Z : HoHalfTwisted L} (h : ∀ f : M ⟶ (onChart L w).obj Z, f = 0) (f : A ⟶ Z) : f = 0 := by
  let hX := isStableCategory_qcoh (schemeDeRham (pointSpec w))
  let hQ := isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hX.quasicategory
  have := hQ.quasicategory
  let B' : StableHomotopy hQ := hoObj B
  let η : M ⟶ (chartRestriction w).obj B' :=
    SSet.Truncated.HomotopyCategory.homMk e.toTruncated
  have hη : (chartRestriction w).IsUniversalArrowTo η := fun N => he.bijective_homMk N.as.as
  have : (onGerbe L).Faithful := (OneLabel.full_faithful_fullSubcomplex_ι _).2
  let r : Retract ((onGerbe L).obj A) B' := r
  exact (onGerbe L).map_injective ((cancel_epi r.r).1 ((hη ((onGerbe L).obj Z)).1
    ((h (η ≫ (chartRestriction w).map (r.r ≫ (onGerbe L).map f))).trans (h _).symm)))

variable (w) in
/-- Translates of crystals that vanish at a point vanish there. -/
theorem isZero_onChart_shift (n : ℤ) {Z : HoHalfTwisted L} (h : IsZero ((onChart L w).obj Z)) :
    IsZero ((onChart L w).obj (Z⟦n⟧)) := by
  obtain ⟨_, -⟩ : ∃ _ : (onGerbe L).CommShift ℤ, (onGerbe L).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1} (preservesSmallColimits_halfTwisted_ι L)
  obtain ⟨_, -⟩ : ∃ _ : (chartRestriction w).CommShift ℤ, (chartRestriction w).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  exact ((shiftFunctor (PointCrystals w) n).map_isZero h).of_iso
    (((onGerbe L ⋙ chartRestriction w).commShiftIso n).app Z)

end Generators

section Support

variable {V : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh V.deRham)}

/-- A crystal that vanishes at a point vanishes at the points that receive a map from it. -/
theorem isZero_chartRestriction_of_hom {w w' : V.obj} (g : w ⟶ w')
    (h : IsZero ((chartRestriction w).obj F)) : IsZero ((chartRestriction w').obj F) := by
  have h' := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh V.deRham)
    (hD := isStableCategory_qcoh (schemeDeRham (pointSpec w')))
    (areNaturallyEquivalent_pointRestriction g)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h'
  obtain ⟨i⟩ := h'
  exact ((pointPullback g).map_isZero h).of_iso (i.app F).symm

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **A crystal vanishes on a chart** if it vanishes at finitely many points that reach it. -/
theorem exists_finset_isZero {Λ : Type*} {a : Λ → V.obj} {w : V.obj} [Algebra.Smooth k (V.p.obj w)]
    (ha : V.IsLocallyReached RingHom.Smooth a w) : ∃ l : Finset Λ,
      ∀ F : StableHomotopy (isStableCategory_qcoh V.deRham),
        (∀ i ∈ l, IsZero ((chartRestriction (a i)).obj F)) →
          IsZero ((chartRestriction w).obj F) := by
  classical
  choose c m hm hq i hi using ha
  have hopen (q) : Set.range (PrimeSpectrum.comap (V.p.map (m q)).hom.toRingHom) ∈ nhds q := by
    let := (V.p.map (m q)).hom.toRingHom.toAlgebra
    have : Algebra.Smooth (V.p.obj w) (V.p.obj (c q)) := hm q
    exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range.mem_nhds
      (hq q)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun q _ => hopen q
  refine ⟨t.image i, fun F hF => ?_⟩
  have h (n : ℤ) : IsZero ((chartCohomology w n).obj F) := by
    let := SmoothCrystals.functionsModule (k := k) (R := V.p.obj w) ((chartCohomology w n).obj F)
    have key : Subsingleton ((chartCohomology w n).obj F) := by
      refine Module.subsingleton_of_forall_flat (R := V.p.obj w) fun p => ?_
      obtain ⟨q, hqt, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
      have : Algebra.Smooth k (V.p.obj (c q)) := smooth_of_smooth_map (hm q)
      have hz : IsZero ((chartCohomology (c q) n).obj F) :=
        (toComplex (c q) ⋙ DerivedCategory.homologyFunctor _ n).map_isZero
          (isZero_chartRestriction_of_hom (hi q).some (hF _ (Finset.mem_image_of_mem i hqt)))
      obtain ⟨e⟩ := nonempty_chartCohomology_iso n (m q) (hm q)
      let := (V.p.map (m q)).hom.toRingHom.toAlgebra
      have : IsScalarTower k (V.p.obj w) (V.p.obj (c q)) :=
        IsScalarTower.of_algebraMap_eq fun c => ((V.p.map (m q)).hom.commutes c).symm
      have : Algebra.Smooth (V.p.obj w) (V.p.obj (c q)) := hm q
      exact ⟨V.p.obj (c q), inferInstance, inferInstance, inferInstance, hp,
        ModuleCat.subsingleton_of_isZero (hz.of_iso (e.app F))⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact IsZero.of_full_of_faithful_of_isZero (toComplex w) _ (DerivedCategory.isZero_of_homology h)

end Support

section Bounded

variable {V : ClassicalPrestack k} [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {w : V.obj}
  [Algebra.Smooth k (V.p.obj w)]

/-- Compact crystals on a chart are compact complexes of modules over the operators. -/
theorem factorsFiniteSums_toComplex {M : PointCrystals w} (hM : factorsFiniteSums.{u} _ M) :
    factorsFiniteSums.{u} _ ((toComplex w).obj M) := by
  have : HasCoproducts.{u} (PointCrystals w) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : (toComplex w).asEquivalence.inverse.Additive :=
    have := hasBinaryBiproducts_of_finite_biproducts
      (DerivedCategory (ModuleCat.{u} (differentialOperators k (V.p.obj w))))
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (toComplex w).asEquivalence.inverse
    Functor.additive_of_preservesBinaryBiproducts _
  exact Triangulated.factorsFiniteSums_obj (toComplex w).asEquivalence.toAdjunction hM

/-- **Compact crystals on a chart** have no maps to crystals in low degrees. -/
theorem exists_forall_pointCohomology_eq_zero {M : PointCrystals w}
    (hM : factorsFiniteSums.{u} _ M) : ∃ n : ℤ, ∀ Z : PointCrystals w,
      (∀ m > n, IsZero ((pointCohomology w m).obj Z)) → ∀ f : M ⟶ Z, f = 0 := by
  obtain ⟨n, hn⟩ := DerivedCategory.exists_forall_isLE_hom_eq_zero (factorsFiniteSums_toComplex hM)
  refine ⟨n, fun Z hZ f => (toComplex w).map_injective ?_⟩
  have := hn _ ((DerivedCategory.isLE_iff ((toComplex w).obj Z) n).2 hZ)
  exact (this _).trans (this _).symm

end Bounded

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (hH : HopfAlgebra.IsReductive k H)
  (hL : IsDetLine L)

include hH hL

/-- **Maps out of compact half-twisted crystals** to the objects of late classes vanish if those out
of compact crystals on charts to their restrictions do. -/
theorem exists_forall_eq_zero_of_charts {J : Type*} [Nonempty J]
    {K : J → ObjectProperty (HoHalfTwisted L)} (hK : ∀ i j, ∃ l, K l ≤ K i ⊓ K j)
    (hs : ∀ j (n : ℤ), ∃ l, ∀ Z, K l Z → K j (Z⟦n⟧))
    (h : ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
      (squareRootGerbe L).HasInfinitesimalLifting w → ∀ M : PointCrystals w,
        factorsFiniteSums.{u} _ M → ∃ j, ∀ Z, K j Z → ∀ f : M ⟶ (onChart L w).obj Z, f = 0)
    {E : HoHalfTwisted L} (hE : factorsFiniteSums.{u} _ E) :
    ∃ j, ∀ Z, K j Z → ∀ f : E ⟶ Z, f = 0 := by
  obtain ⟨ι, w, M, A, hsm, hl, hM, hB, hA, hgen⟩ := exists_halfTwisted_generators hH L hL
  choose B e he r using hB
  have := quasicategory_dgAlgebra k
  obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  have : LocallySmall.{u} (HoHalfTwisted L) := locallySmall_hoFunctor hp.2.1
  have : HasCoproducts.{u} (HoHalfTwisted L) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  let M' (i : ι) : PointCrystals (w i) := hoObj (M i)
  have hM' (i : ι) : factorsFiniteSums.{u} _ (M' i) :=
    (StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh _) (M i)).1 (hM i)
  refine CompactThick.exists_forall_eq_zero_of_generators hK hs A hA hgen (fun i => ?_) hE
  obtain ⟨j, hj⟩ := h (w i) (hl i) (M' i) (hM' i)
  exact ⟨j, fun Z hZ => eq_zero_of_isUniversalArrow (M := M' i) (he i) (r i).some (hj Z hZ)⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Compact half-twisted crystals are bounded and supported on finitely many charts.** -/
theorem exists_finset_support {t : TStructure (HoHalfTwisted L)}
    (ht : ∀ n N, t.le n N ↔ ∀ (w : (squareRootGerbe L).obj)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N)))
    {Λ : Type (u + 1)} (a : Λ → (squareRootGerbe L).obj)
    (ha : ∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth a x) {E : HoHalfTwisted L}
    (hE : factorsFiniteSums.{u} _ E) :
    (∃ l : Finset Λ, ∀ Z, jointKernel (fun i => onChart L (a i)) l Z → ∀ f : E ⟶ Z, f = 0) ∧
      ∃ n : ℤ, ∀ Z, t.le n Z → ∀ f : E ⟶ Z, f = 0 := by
  refine ⟨exists_forall_eq_zero_of_charts hH hL (K := jointKernel fun i => onChart L (a i))
    (fun l l' => ?_) (fun l n => ⟨l, fun Z hZ i hi => isZero_onChart_shift (a i) n (hZ i hi)⟩)
    (fun w _ _ M _ => ?_) hE, exists_forall_eq_zero_of_charts hH hL (K := t.le)
      (fun i j => ⟨min i j, le_inf (t.le_monotone (min_le_left i j))
        (t.le_monotone (min_le_right i j))⟩)
      (fun j n => ⟨j + n, fun Z hZ => t.le_shift (j + n) n j (by lia) Z hZ⟩)
      (fun w _ hw M hM => ?_) hE⟩
  · classical
    exact ⟨l ∪ l', fun Z hZ => ⟨fun i hi => hZ i (Finset.mem_union_left _ hi),
      fun i hi => hZ i (Finset.mem_union_right _ hi)⟩⟩
  · obtain ⟨l, hl⟩ := exists_finset_isZero (ha w)
    exact ⟨l, fun Z hZ f => (hl ((onGerbe L).obj Z) fun j hj => hZ j hj).eq_of_tgt _ _⟩
  · obtain ⟨n, hn⟩ := exists_forall_pointCohomology_eq_zero hM
    exact ⟨n, fun Z hZ => hn _ fun m hm => (ht n Z).1 hZ w hw m hm⟩

end SatakeTheory.MainEquivalence

end

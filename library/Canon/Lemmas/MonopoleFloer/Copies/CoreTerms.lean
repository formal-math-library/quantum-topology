/-
Exchanges of cores over slices which correspond to each other.
-/
import Canon.Lemmas.MonopoleFloer.Copies.Sections
import Canon.Lemmas.MonopoleFloer.Signs.ExchangedCores

/-!
# Exchanges of cores which correspond to each other

The fields in the cores of two slices are exchanged. If both slices correspond to two other ones,
and if the cores move in the same way, then so do the exchanges.

## Main result

* `FurtherProofs.MonopoleKnot.PairIso.coreTerm_sectionIso`
-/

open scoped Manifold ContDiff Quaternion Matrix RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten UniformSpace
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace PairIso

variable {D D' D₁ D₁' : SliceDatum} {F : PairIso D.Slice D'.Slice} {F₁ : PairIso D₁.Slice D₁'.Slice}
  (h : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation D'.isLocalFrameOn D'.field
    D'.perturbation) (hF : F.IsIsometry)
  (h₁ : F₁.CarriesGradient D₁.isLocalFrameOn D₁.field D₁.perturbation D₁'.isLocalFrameOn D₁'.field
    D₁'.perturbation) (hF₁ : F₁.IsIsometry) {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {c : ι → OpenPartialHomeomorph X D.Slice} {c₁ : ι → OpenPartialHomeomorph X D₁.Slice}
  {c' : ι → OpenPartialHomeomorph X D'.Slice} {c₁' : ι → OpenPartialHomeomorph X D₁'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ₁ : D₁.Slice → ℝ} {χ' : D'.Slice → ℝ} {χ₁' : D₁'.Slice → ℝ}
  (hc : SliceDatum.AreCores D D₁ c c₁ B χ χ₁) (hc' : SliceDatum.AreCores D' D₁' c' c₁' B χ' χ₁')
  (hχ : ∀ y, χ₁' y = χ₁ (F₁.map y))
  (hB : ∀ k, ∀ p ∈ (c₁' k).source, χ₁' (c₁' k p) ≠ 0 → ∃ q ∈ (c₁ k).source,
    F₁.map (c₁' k p) = c₁ k q ∧ ∀ i, B k i ≠ 0 → F.map (c' i p) = c i q ∧
      F.value (c' i p) = F₁.value (c₁' k p))

include hc hc' hχ hB in
omit [Fintype ι] in
private theorem coreField_value (v : D.Slice → SpinorPair) {k i : ι} (hi : B k i ≠ 0)
    (y : D₁'.Slice) :
    SliceDatum.AreCores.coreField (B k i) (c₁' k).target χ₁' y (F.value (c' i ((c₁' k).symm y))
      (v (F.map (c' i ((c₁' k).symm y))))) =
    F₁.value y (SliceDatum.AreCores.coreField (B k i) (c₁ k).target χ₁ (F₁.map y)
      (v (c i ((c₁ k).symm (F₁.map y))))) := by
  have h1 (a : ℝ) (p : SpinorPair) : F₁.value y ((a • ContinuousLinearMap.id ℝ SpinorPair) p) =
    a • F₁.value y p := (F₁.value y).map_smul a p
  have h2 (a : ℝ) (p : SpinorPair) : (a • ContinuousLinearMap.id ℝ SpinorPair) p = a • p := rfl
  rw [SliceDatum.AreCores.coreField, SliceDatum.AreCores.coreField, h1, h2]
  by_cases hy : χ₁' y = 0
  · rw [indicator_apply_eq_zero.2 fun _ => hy, indicator_apply_eq_zero.2 fun _ => (hχ y).symm.trans
      hy, mul_zero, zero_smul, zero_smul]
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hc'.tsupport_subset' (subset_tsupport _ hy))
    obtain ⟨p, hp, rfl⟩ := (Set.ext_iff.1 (c₁' l).image_source_eq_target y).2 hl
    obtain ⟨q, hq, h3, h4⟩ := hB l p hp hy
    have h5 : c₁ l q ∈ (c₁ l).target := (c₁ l).map_source hq
    obtain rfl | hlk := eq_or_ne l k
    · obtain ⟨h6, h7⟩ := h4 i hi
      rw [indicator_of_mem hl, h3, indicator_of_mem h5, (c₁' l).left_inv hp, (c₁ l).left_inv hq, h6,
        h7, hχ, h3]
    · rw [indicator_of_notMem (disjoint_left.1 (hc'.disjoint' hlk) hl), h3,
        indicator_of_notMem (disjoint_left.1 (hc.disjoint' hlk) h5), mul_zero, zero_smul, zero_smul]

include hχ hB in
omit [Fintype ι] in
private theorem coreEntry_sectionIso (v : FrameFields D.isLocalFrameOn SpinorPair) (k i : ι) :
    hc'.coreEntry k i (sectionIso h hF (D.sectionEquiv v : Completion (SmoothSection D.pairs))) =
      sectionIso h₁ hF₁ (hc.coreEntry k i (D.sectionEquiv v)) := by
  let w : FrameFields D'.isLocalFrameOn SpinorPair := .mk D'.isLocalFrameOn
    (fun y => F.value y (v (F.map y)))
      ((contMDiff_value h hF).clm_apply (v.contMDiff.comp hF.contMDiff_map))
  have h2 : sectionIso h hF (D.sectionEquiv v : Completion (SmoothSection D.pairs)) =
    (D'.sectionEquiv w : Completion (SmoothSection D'.pairs)) := sectionIso_coe h hF fun _ => rfl
  refine (congrArg (hc'.coreEntry k i) h2).trans ?_
  by_cases hi : B k i = 0
  · refine (DFunLike.congr_fun (hc'.coreEntry_of_eq hi) _).trans (Eq.symm ?_)
    exact (congrArg (sectionIso h₁ hF₁) (DFunLike.congr_fun (hc.coreEntry_of_eq hi) _)).trans
      (map_zero (sectionIso h₁ hF₁))
  · refine (DFunLike.congr_fun (hc'.coreEntry_of_ne hi) _).trans
      ((SliceDatum.carryTerm_coe _ _ _ w).trans (Eq.symm ?_))
    refine (congrArg (sectionIso h₁ hF₁) ((DFunLike.congr_fun (hc.coreEntry_of_ne hi) _).trans
      (SliceDatum.carryTerm_coe _ _ _ v))).trans ?_
    exact sectionIso_coe h₁ hF₁ (coreField_value hc hc' hχ hB v hi)

include hχ hB in
/-- **The exchange of the cores** of two copies. In the cores which the matrix `B` mixes, both
bijections are the same motion. -/
theorem coreTerm_sectionIso (s : Completion (SmoothSection D.pairs)) :
    hc'.coreTerm (sectionIso h hF s) = sectionIso h₁ hF₁ (hc.coreTerm s) := by
  refine Completion.induction_on s (isClosed_eq (hc'.coreTerm.continuous.comp
    (sectionIso h hF).continuous) ((sectionIso h₁ hF₁).continuous.comp hc.coreTerm.continuous))
      fun s => ?_
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
  have h2 {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
      [NormedSpace ℝ G] (T : ι → ι → E →L[ℝ] G) (x : E) :
      (∑ k, ∑ i, T k i) x = ∑ k, ∑ i, T k i x := by
    simp only [sum_apply]
  refine (h2 _ _).trans (Eq.symm ?_)
  refine (congrArg (sectionIso h₁ hF₁) (h2 _ _)).trans ?_
  simp only [map_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    (coreEntry_sectionIso h hF h₁ hF₁ hc hc' hχ hB v k i).symm

end PairIso

end FurtherProofs.MonopoleKnot

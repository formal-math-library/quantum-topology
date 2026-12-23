/-
The parts of regular functionals on a union of components are regular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionLocality
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Parts of functionals with logarithms at the corners

A functional, regular up to logarithms, of the parts of the fields on a clopen set is regular up to
logarithms: the indicators of the set at the points of the fields go into the kernels, and extend to
the compactified configurations by a smooth function that separates the two images in a Euclidean
space.

## Main definitions

* `QuantisationTheory.BVBFV.Union.partTerm`: a term with the indicators in its kernel.

## Main results

* `QuantisationTheory.BVBFV.Union.isLogSum_part`
* `QuantisationTheory.BVBFV.Union.signedDerivative_formPart`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {aPart : Set N} (s : TopologicalSpace.Clopens N) {k : ℕ}

/-- The term with the indicators of the set at the points of its fields in the kernel. -/
def partTerm (t : CornerTerm n N k) : CornerTerm n N k where
  weight := t.weight
  points := t.points
  place := t.place
  surjective_place := t.surjective_place
  degree := t.degree
  kernel y := (∏ a, (s : Set N).indicator (fun _ => (1 : ℝ)) (y (t.place a))) • t.kernel y

/-- **The indicators in the kernel are the parts of the fields.** -/
theorem integrand_partTerm (t : CornerTerm n N k) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) :
    (partTerm s t).integrand c β =
      t.integrand c fun a => formPart s (bif (c a).1 then aPart else aPartᶜ) (c a).2.2 (β a) := by
  funext x y w
  simp only [CornerTerm.integrand, partTerm]
  refine congrArg Complex.ofReal ?_
  by_cases h : ∀ a, y (t.place a) ∈ (s : Set N)
  · rw [Finset.prod_eq_one fun a _ => Set.indicator_of_mem (h a) _, one_smul]
    simp only [fun a => formPart_apply_of_mem s _ _ (β a) (h a)]
    rfl
  · simp only [not_forall] at h
    obtain ⟨a, ha⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _), zero_smul]
    refine Eq.trans (wedgeValue_eq_zero_of_mem (E := PowerVector n t.points) List.mem_cons_self rfl _)
      (wedgeValue_eq_zero_of_mem (E := PowerVector n t.points)
        (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, rfl⟩)) ?_ _).symm
    rw [formPart_apply_of_notMem s _ _ (β a) ha]
    ext v
    rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- The indicator of a clopen set is smooth in a chart. -/
theorem contDiffOn_indicator_chart (c : N) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) =>
      (s : Set N).indicator (fun _ => (1 : ℝ)) ((extChartAt (𝓡 n) c).symm z))
      (extChartAt (𝓡 n) c).target := fun z hz => by
  have hc : ContinuousWithinAt (extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c).target z :=
    continuousOn_extChartAt_symm c z hz
  by_cases h : (extChartAt (𝓡 n) c).symm z ∈ (s : Set N)
  · refine (contDiffWithinAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      (Set.indicator_of_mem h _)
    filter_upwards [hc.preimage_mem_nhdsWithin (s.isClopen.isOpen.mem_nhds h)] with w hw
    exact Set.indicator_of_mem (show (extChartAt (𝓡 n) c).symm w ∈ (s : Set N) from hw) _
  · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      (Set.indicator_of_notMem h _)
    filter_upwards [hc.preimage_mem_nhdsWithin (s.isClopen.compl.isOpen.mem_nhds h)] with w hw
    exact Set.indicator_of_notMem (show (extChartAt (𝓡 n) c).symm w ∉ (s : Set N) from hw) _

/-- The new kernel is smooth. -/
theorem isSmooth_partTerm {t : CornerTerm n N k} (ht : t.IsSmooth) :
    (partTerm s t).IsSmooth := fun c => by
  refine (ContDiffOn.smul (contDiffOn_prod (t := Finset.univ) fun a _ =>
    (contDiffOn_indicator_chart s (c (t.place a))).comp
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) (t.place a)).contDiffOn
      fun u hu => hu.1 _) (ht c)).congr fun u _ => ?_
  ext v
  rfl

variable [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The new kernel extends to the compactified configurations up to logarithms. -/
theorem hasLogarithmicCorners_partTerm {t : CornerTerm n N k}
    (ht : t.HasLogarithmicCorners) : (partTerm s t).HasLogarithmicCorners := by
  intro D ε hε hemb hinj
  obtain ⟨J, p, Θ, hΘ, hval⟩ := ht D ε hε hemb hinj
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (s := ε '' (s : Set N)ᶜ) (t := ε '' (s : Set N))
    ((s.isClopen.compl.isClosed.isCompact.image hemb.continuous).isClosed)
    ((s.isClopen.isClosed.isCompact.image hemb.continuous).isClosed)
    (Set.disjoint_image_of_injective hemb.injective disjoint_compl_left)
  have hf : ∀ y, f (ε y) = (s : Set N).indicator (fun _ => (1 : ℝ)) y := fun y => by
    by_cases hy : y ∈ (s : Set N)
    · rw [Set.indicator_of_mem hy, hf1 ⟨y, hy, rfl⟩]
      rfl
    · rw [Set.indicator_of_notMem hy, hf0 ⟨y, hy, rfl⟩]
      rfl
  have hfs : ContDiff ℝ ∞ (⇑f) := f.contMDiff.contDiff
  refine ⟨J, p, fun j z => (∏ a, f (z.1 (t.place a))) • Θ j z, fun j => ?_, fun y hy w => ?_⟩
  · exact (contDiff_prod (t := Finset.univ) fun a _ => hfs.comp
      ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin D)) (t.place a)).comp contDiff_fst)).smul (hΘ j)
  · have hc : (∏ a, (s : Set N).indicator (fun _ => (1 : ℝ)) (y (t.place a))) =
        ∏ a, f ((blowupMap (ε ∘ y)).1 (t.place a)) :=
      Finset.prod_congr rfl fun a _ => (hf _).symm
    show (∏ a, (s : Set N).indicator (fun _ => (1 : ℝ)) (y (t.place a))) * t.kernel y w = _
    rw [hval y hy w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc, mul_left_comm]
    rfl

/-- **A regular functional of the parts of the fields is regular.** -/
theorem isLogSum_part {oN : Manifold.Orientation (𝓡 n) N} {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} (h : IsLogSum oN c Φ) :
    IsLogSum oN c fun q β =>
      Φ q fun a => formPart s (bif (c a).1 then aPart else aPartᶜ) (q a) (β a) := by
  obtain ⟨ts, hts, hv⟩ := h
  refine ⟨ts.map (partTerm s), fun t' ht' => ?_, fun q β => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    obtain ⟨h1, h2, h3⟩ := hts t ht
    refine ⟨isSmooth_partTerm s h1, hasLogarithmicCorners_partTerm s h2, fun q β => ?_⟩
    rw [integrand_partTerm]
    exact h3 q _
  · simp only [hv]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [CornerTerm.value, Function.comp_apply, integrand_partTerm]
    rfl

omit [T2Space N] [CompactSpace N] in
/-- The differential of a part is the part of the differential. -/
theorem signedDerivative_formPart {u : Set N} (hu : IsClosed u) (r : ℤ) (q : ℕ)
    (α : sideForms n N u q) :
    signedDerivative u r q (formPart s u q α) = formPart s u (q + 1) (signedDerivative u r q α) := by
  refine Subtype.ext (funext fun y => ?_)
  rw [signedDerivative_apply hu]
  by_cases hy : y ∈ (s : Set N)
  · rw [formPart_apply_of_mem s _ _ _ hy, signedDerivative_apply hu]
    refine congrArg _ (Manifold.extDeriv_congr_of_eventuallyEq ?_)
    filter_upwards [s.isClopen.isOpen.mem_nhds hy] with z hz
    exact formPart_apply_of_mem s _ _ _ hz
  · rw [formPart_apply_of_notMem s _ _ _ hy, ← signedDerivative_apply hu]
    refine signedDerivative_eq_zero_nhds r u q _ ?_
    filter_upwards [s.isClopen.compl.isOpen.mem_nhds hy] with z hz
    exact formPart_apply_of_notMem s _ _ _ hz

end QuantisationTheory.BVBFV.Union

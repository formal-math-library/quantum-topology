import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Functions of one variable with finite level sets

A smooth function of one variable whose critical points are non-degenerate has only finitely
many critical points in a compact set and takes each value at finitely many points of it. For
almost every slope `m` the height of an immersed plane curve over the lines of slope `m` is such
a function.

## Main results

* `Canon.finite_setOf_deriv_eq_zero`, `Canon.finite_setOf_apply_eq`: the finite sets;
* `Canon.ae_slope_nondegenerate`: almost every slope is generic for a curve.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace Canon

variable {f : ℝ → ℝ} {T K : Set ℝ}

/-- A compact set meets a set without accumulation points in it in a finite set. -/
theorem finite_setOf_of_forall_eventually_not {X : Type*} [TopologicalSpace X] {K : Set X}
    {p : X → Prop} (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[≠] x, ¬p y) :
    {x ∈ K | p x}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  obtain ⟨y, hy, hny⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually (h x hx)).exists
  exact hny hy.2

/-- Non-degenerate critical points are isolated. -/
theorem eventually_deriv_ne_zero (hT : IsOpen T) (hf : ContDiffOn ℝ 2 f T)
    (h : ∀ t ∈ T, deriv f t = 0 → deriv (deriv f) t ≠ 0) {t : ℝ} (ht : t ∈ T) :
    ∀ᶠ u in 𝓝[≠] t, deriv f u ≠ 0 := by
  have hd : ContDiffOn ℝ 1 (deriv f) T := hf.deriv_of_isOpen hT (by norm_num)
  by_cases h0 : deriv f t = 0
  · exact ((hd.contDiffAt (hT.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
      |>.eventually_ne (h t ht h0)
  · exact eventually_nhdsWithin_of_eventually_nhds
      ((hd.continuousOn.continuousAt (hT.mem_nhds ht)).eventually_ne h0)

/-- A function with non-degenerate critical points has finitely many in a compact set. -/
theorem finite_setOf_deriv_eq_zero (hT : IsOpen T) (hf : ContDiffOn ℝ 2 f T) (hK : IsCompact K)
    (hKT : K ⊆ T) (h : ∀ t ∈ T, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    {t ∈ K | deriv f t = 0}.Finite :=
  finite_setOf_of_forall_eventually_not hK fun _ ht =>
    eventually_deriv_ne_zero hT hf h (hKT ht)

/-- A function with non-degenerate critical points takes each value finitely often on a compact
set. -/
theorem finite_setOf_apply_eq (hT : IsOpen T) (hf : ContDiffOn ℝ 2 f T) (hK : IsCompact K)
    (hKT : K ⊆ T) (h : ∀ t ∈ T, deriv f t = 0 → deriv (deriv f) t ≠ 0) (a : ℝ) :
    {t ∈ K | f t = a}.Finite := by
  refine finite_setOf_of_forall_eventually_not hK fun t ht => ?_
  replace ht := hKT ht
  by_cases ha : f t = a
  swap
  · exact eventually_nhdsWithin_of_eventually_nhds
      ((hf.continuousOn.continuousAt (hT.mem_nhds ht)).eventually_ne ha)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 (eventually_deriv_ne_zero hT hf h ht)).and
      (hT.eventually_mem ht))
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun u hu hne he => ?_⟩)
  have hsub : ∀ v ∈ uIcc t u, dist v t < ε := fun v hv => by
    rw [Real.dist_eq] at hu ⊢
    exact (abs_sub_left_of_mem_uIcc hv).trans_lt hu
  rcases lt_or_gt_of_ne (hne : u ≠ t) with hlt | hlt
  · obtain ⟨v, hv, hv0⟩ := exists_deriv_eq_zero hlt
      (hf.continuousOn.mono fun v hv => (hball (hsub v (by rwa [uIcc_of_ge hlt.le]))).2)
      (he.trans ha.symm)
    exact (hball (hsub v (by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hv))).1 hv.2.ne hv0
  · obtain ⟨v, hv, hv0⟩ := exists_deriv_eq_zero hlt
      (hf.continuousOn.mono fun v hv => (hball (hsub v (by rwa [uIcc_of_le hlt.le]))).2)
      (ha.trans he.symm)
    exact (hball (hsub v (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hv))).1 hv.1.ne' hv0

/-- For almost every slope `m` the critical points of `v - m u` along an immersed curve `(u, v)`
are non-degenerate. -/
theorem ae_slope_nondegenerate (hT : IsOpen T) {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u T)
    (hv : ContDiffOn ℝ 2 v T) (himm : ∀ t ∈ T, deriv u t ≠ 0 ∨ deriv v t ≠ 0) :
    ∀ᵐ m : ℝ, ∀ t ∈ T, deriv (fun s => v s - m * u s) t = 0 →
      deriv (deriv fun s => v s - m * u s) t ≠ 0 := by
  set u' := deriv u
  set v' := deriv v
  have hu' : ContDiffOn ℝ 1 u' T := hu.deriv_of_isOpen hT (by norm_num)
  have hv' : ContDiffOn ℝ 1 v' T := hv.deriv_of_isOpen hT (by norm_num)
  have hd : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g T → ∀ t ∈ T, HasDerivAt g (deriv g t) t :=
    fun hg t ht => ((hg.contDiffAt (hT.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  set s : Set ℝ := {t | t ∈ T ∧ u' t ≠ 0 ∧ deriv (fun r => v' r / u' r) t = 0}
  have hnull : volume ((fun r => v' r / u' r) '' s) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => 0) (fun t ⟨ht, ht0, hzero⟩ => ?_) fun t _ => ?_
    · have hq : HasDerivAt (fun r => v' r / u' r) _ t := (hd hv' t ht).div (hd hu' t ht) ht0
      have := hq.differentiableAt.hasDerivAt
      rw [hzero] at this
      simpa using this.hasFDerivAt.hasFDerivWithinAt (s := s)
    · simp [ContinuousLinearMap.det]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with m hm t ht hzero hzero'
  have h1 : ∀ r ∈ T, HasDerivAt (fun s => v s - m * u s) (v' r - m * u' r) r := fun r hr =>
    (hd (hv.of_le one_le_two) r hr).sub ((hd (hu.of_le one_le_two) r hr).const_mul m)
  rw [(h1 t ht).deriv] at hzero
  have h2 : HasDerivAt (deriv fun s => v s - m * u s) (deriv v' t - m * deriv u' t) t :=
    ((hd hv' t ht).sub ((hd hu' t ht).const_mul m)).congr_of_eventuallyEq
      (eventually_of_mem (hT.mem_nhds ht) fun r hr => (h1 r hr).deriv)
  rw [h2.deriv] at hzero'
  have hu0 : u' t ≠ 0 := (himm t ht).elim id fun hv0 hu0 => hv0 (by rw [hu0] at hzero; linarith)
  refine hm ⟨t, ⟨ht, hu0, ?_⟩, ?_⟩
  · have hq : HasDerivAt (fun r => v' r / u' r) _ t := (hd hv' t ht).div (hd hu' t ht) hu0
    rw [hq.deriv, sub_eq_zero.1 hzero, sub_eq_zero.1 hzero']
    ring
  · show v' t / u' t = m
    rw [sub_eq_zero.1 hzero, mul_div_assoc, div_self hu0, mul_one]

end Canon

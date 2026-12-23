/-
The curves of a curve system and the smooth discs of the surface.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurve

/-!
# Curve systems and discs

A closed curve which runs on the boundary of a smooth disc is freely homotopic to a constant
curve.  Hence a curve system none of whose curves is null-homotopic sweeps out a smooth
multicurve.

## Main results

* `Surface.BoundsSmoothDisk.exists_loopHomotopic_const`: a continuous closed curve on a subset
  bounding a smooth disc is freely homotopic to a constant curve.
* `Surface.IsCurveSystem.isSmoothSimpleClosedCurve`,
  `Surface.IsCurveSystem.pairwise_disjoint_range`: the curves of a curve system sweep out pairwise
  disjoint smooth simple closed curves.
* `Surface.IsCurveSystem.isSmoothMulticurve_of_forall_not_loopHomotopic`: a curve system without
  null-homotopic curves sweeps out a smooth multicurve.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- A continuous closed curve which runs on a subset bounding a smooth disc is freely homotopic
to a constant curve: it is contracted radially in the coordinates of the disc. -/
theorem BoundsSmoothDisk.exists_loopHomotopic_const {C : Set S} (hC : BoundsSmoothDisk C)
    {γ : ℝ → S} (hγ : Continuous γ) (hp : Function.Periodic γ 1) (hm : ∀ t, γ t ∈ C) :
    ∃ x : S, LoopHomotopic γ fun _ => x := by
  obtain ⟨e, -, -, hball, rfl⟩ := hC
  have hsrc : ∀ t, γ t ∈ e.source := fun t => by
    obtain ⟨y, hy, hyt⟩ := hm t
    rw [← hyt]
    exact e.map_target (hball (Metric.sphere_subset_closedBall hy))
  have hnorm : ∀ t, ‖e (γ t)‖ = 1 := fun t => by
    obtain ⟨y, hy, hyt⟩ := hm t
    rw [← hyt, e.right_inv (hball (Metric.sphere_subset_closedBall hy))]
    simpa using hy
  have hcont : Continuous fun t => e (γ t) := e.continuousOn.comp_continuous hγ hsrc
  -- the radial contraction, with the time clamped to the unit interval
  let r : ℝ → ℝ := fun u => 1 - max 0 (min u 1)
  have hr : Continuous r := by fun_prop
  have hr0 : ∀ u, 0 ≤ r u := fun u => by
    have : max 0 (min u 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    simp only [r]
    linarith
  have hr1 : ∀ u, r u ≤ 1 := fun u => by
    have : 0 ≤ max 0 (min u 1) := le_max_left _ _
    simp only [r]
    linarith
  have hmem : ∀ p : ℝ × ℝ, r p.1 • e (γ p.2) ∈ e.target := fun p => by
    refine hball ?_
    rw [mem_closedBall_zero_iff, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hr0 _)]
    exact hr1 _
  refine ⟨e.symm 0, fun p => e.symm (r p.1 • e (γ p.2)), ?_, fun t => ?_, fun t => ?_,
    fun u t => ?_⟩
  · exact e.continuousOn_symm.comp_continuous
      ((hr.comp continuous_fst).smul (hcont.comp continuous_snd)) hmem
  · have : r 0 = 1 := by simp [r]
    simp only [this, one_smul]
    exact e.left_inv (hsrc t)
  · have : r 1 = 0 := by simp [r]
    simp only [this, zero_smul]
  · simp only [hp t]

/-- The curves of a curve system sweep out smooth simple closed curves. -/
theorem IsCurveSystem.isSmoothSimpleClosedCurve {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (i : Fin n) : IsSmoothSimpleClosedCurve (range (γ i)) :=
  ⟨γ i, hγ.contMDiff i, hγ.periodic i,
    fun t => Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2))
      (hγ.mfderiv_ne_zero i t),
    fun t t' h => (hγ.eq_imp i i t t' h).2, hγ.isInteriorPoint i, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The curves of a curve system are pairwise disjoint. -/
theorem IsCurveSystem.pairwise_disjoint_range {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) : Pairwise (Function.onFun Disjoint fun i => range (γ i)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
  exact hij (hγ.eq_imp i j t t' ht'.symm).1

/-- A curve system none of whose curves is freely homotopic to a constant curve sweeps out a
smooth multicurve: none of its curves bounds a smooth disc. -/
theorem IsCurveSystem.isSmoothMulticurve_of_forall_not_loopHomotopic {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (hnull : ∀ i x, ¬ LoopHomotopic (γ i) fun _ => x) :
    IsSmoothMulticurve (⋃ i, range (γ i)) := by
  refine ⟨n, fun i => range (γ i), fun i => ⟨hγ.isSmoothSimpleClosedCurve i, fun hd => ?_⟩,
    hγ.pairwise_disjoint_range, rfl⟩
  obtain ⟨x, hx⟩ := hd.exists_loopHomotopic_const (hγ.contMDiff i).continuous
    (hγ.periodic i) fun t => mem_range_self t
  exact hnull i x hx

end Surface

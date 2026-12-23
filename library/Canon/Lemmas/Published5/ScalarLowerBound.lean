/-
Lower bounds of the scalar curvature in a Ricci flow on a closed three-manifold.
-/
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone

/-!
# Lower bounds of the scalar curvature

* `Published5.div_le_scal`: a lower bound `m` of the scalar curvature of a closed three-manifold
  becomes `m / (1 - 2 m t / 3)` after the time `t`.
* `Published5.mul_sub_lt_one`: if `m` is positive, then the flow ends before the time `3 / (2 m)`.
-/

open scoped Manifold ContDiff
open Riemannian Set

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞
    (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)} {a b m : ℝ}

/-- A lower bound `m` of the scalar curvature becomes `m / (1 - 2 m t / 3)` after the time `t`. -/
theorem div_le_scal (h : IsRicciFlowOn g (Icc a b)) (h0 : ∀ x, m ≤ Global.scal (g a) x) {t : ℝ}
    (ht : t ∈ Icc a b) (h1 : 2 / 3 * m * (t - a) < 1) (x : M) :
    m / (1 - 2 / 3 * m * (t - a)) ≤ Global.scal (g t) x := by
  have hpos : ∀ s ∈ Icc a t, 0 < 1 - 2 / 3 * m * (s - a) := fun s hs => by
    rcases le_or_gt m 0 with hm | hm
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  have hd : ∀ s ∈ Icc a t, HasDerivAt (fun s => m / (1 - 2 / 3 * m * (s - a)))
      (2 / 3 * (m / (1 - 2 / 3 * m * (s - a))) ^ 2) s := fun s hs => by
    have := ((((hasDerivAt_id s).sub_const a).const_mul (2 / 3 * m)).const_sub 1).inv
      (hpos s hs).ne' |>.const_mul m
    refine (this.congr_deriv ?_)
    simp only [id_eq]
    field_simp
  have hst : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine MaximumPrinciple.le_of_ode (u := fun s => Global.scal (g s))
    (u' := fun s y => Global.lap (g s) (Global.scal (g s)) y + 2 * Global.ricNormSq (g s) y)
    (F := fun _ u => 2 / 3 * u ^ 2) (h.continuousOn_scal.mono (prod_mono hst subset_rfl))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs y => (h.hasDerivWithinAt_scal (hst (Ioc_subset_Icc_self hs)) y).mono
      (Icc_subset_Icc_right (hs.2.trans ht.2)))
    (fun s hs => (hd s (Ioc_subset_Icc_self hs)).hasDerivWithinAt) (fun K => ?_)
    (fun s _ => le_rfl) (fun s _ y hy => ?_) (by simpa using h0) (right_mem_Icc.2 ht.1) x
  · obtain ⟨L, hL⟩ := (show ContDiff ℝ 1 fun u : ℝ => 2 / 3 * u ^ 2 by fun_prop).contDiffOn
      |>.exists_lipschitzOnWith one_ne_zero (convex_Icc (-K) K) isCompact_Icc
    exact ⟨L, fun _ _ => hL⟩
  · exact (IsRicciFlowOn.le_deriv_scal (by norm_num) hy).trans' (by norm_num)

/-- If the scalar curvature of a closed three-manifold is at least `m`, then a Ricci flow on it ends
before the time `3 / (2 m)`. -/
theorem mul_sub_lt_one [Nonempty M] (h : IsRicciFlowOn g (Icc a b))
    (h0 : ∀ x, m ≤ Global.scal (g a) x) : 2 / 3 * m * (b - a) < 1 := by
  by_contra! h1
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨s, hs, s', hs', hss⟩ := h.nontrivial
  have hab : a ≤ b := hs.1.trans hs.2
  have hm : 0 < m := by
    by_contra! hm
    nlinarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuousOn_scal.comp
    (f := fun t => (t, x)) (by fun_prop) fun t ht => ⟨ht, mem_univ x⟩)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_Icc.2 hab))
  have hd : 0 < C + m + 1 := by positivity
  have ht : 2 / 3 * m * (a + 3 / (2 * m) * (1 - m / (C + m + 1)) - a) = 1 - m / (C + m + 1) := by
    field_simp
    ring
  have h2 : 0 < m / (C + m + 1) := div_pos hm hd
  have h3 : m / (C + m + 1) < 1 := (div_lt_one hd).2 (by linarith)
  have h4 : a + 3 / (2 * m) * (1 - m / (C + m + 1)) ∈ Icc a b := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 h3.le)), ?_⟩
    by_contra! h5
    nlinarith [mul_pos hm (sub_pos.2 h5)]
  have h5 := div_le_scal h h0 h4 (by rw [ht]; linarith) x
  rw [ht, sub_sub_cancel, div_div_cancel₀ hm.ne'] at h5
  have h6 := (le_abs_self _).trans (hC _ h4)
  rw [Function.comp_apply] at h6
  linarith

/-- If the scalar curvature of a closed three-manifold is at least `m`, then this stays so. -/
theorem le_scal (h : IsRicciFlowOn g (Icc a b)) (h0 : ∀ x, m ≤ Global.scal (g a) x) {t : ℝ}
    (ht : t ∈ Icc a b) (x : M) : m ≤ Global.scal (g t) x := by
  have : Nonempty M := ⟨x⟩
  have h1 := mul_sub_lt_one h h0
  have h2 : 0 < 1 - 2 / 3 * m * (t - a) := by
    rcases le_or_gt m 0 with hm | hm
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  refine le_trans ?_ (div_le_scal h h0 ht (by linarith) x)
  rw [le_div_iff₀ h2]
  nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.2 ht.1)]

end Published5

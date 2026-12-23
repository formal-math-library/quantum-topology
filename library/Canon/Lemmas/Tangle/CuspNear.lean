/-
The points of a family of tangles over a small disc round a cusp, at the times near the cusp
time.
-/
import Canon.Lemmas.Tangle.EventWindows

/-!
# Points near a cusp

* `TangleB.IsCuspEvent.exists_forall_mem_closedBall_imp`: near the time of a cusp event, the
  points of the tangle over a small disc round the cusp belong to the component of the cusp, at
  parameters close to the parameter of the cusp.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- NEAR. Near the time of a cusp event the points of the tangle over a small square round the
cusp are points of the component of the cusp at parameters close to that of the cusp, up to
integers for a closed component. -/
theorem IsCuspEvent.exists_forall_mem_closedBall_imp {G : ℝ → TangleB a c}
    (hG : IsSmoothFamily G) {e : ℝ} {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent G e κ t₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ᶠ u in 𝓝 e, ∀ k' τ', τ' ∈ familyDomain k' →
      proj (familyCurve G k' u τ') ∈ Metric.closedBall (projCurve G κ e t₀) ρ →
        k' = κ ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t₀| < r := by
  -- at the time of the cusp
  obtain ⟨r₁, hr₁, H⟩ := exists_pos_forall_mem_closedBall_imp hG e (fun _ : Unit => κ)
    (fun _ => t₀) (x₀ := projCurve G κ e t₀) (fun k' τ' hτ' heq => by
      obtain ⟨hk, m, hm, hτm⟩ := familyCurve_eq_imp G e hτ' h.mem (h.alone k' τ' hτ' heq)
      exact ⟨(), hk, m, hm, hτm⟩) hr
  -- the projections of the nearby times are uniformly close to the projection of the time `e`
  have hunif : ∀ᶠ u in 𝓝 e, ∀ k' : Fin a ⊕ Fin c, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve G k' u τ) (projCurve G k' e τ) < r₁ / 2 := by
    rw [Filter.eventually_all]
    intro k'
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have hc : Continuous fun z : ℝ × ℝ =>
        dist (projCurve G k' z.1 z.2) (projCurve G k' e z.2) :=
      (hG.contDiff_projCurve k').continuous.dist
        ((hG.contDiff_projCurve k').continuous.comp (continuous_const.prodMk continuous_snd))
    have h0 : dist (projCurve G k' e τ) (projCurve G k' e τ) < r₁ / 2 := by
      rw [dist_self]
      positivity
    exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds
      (show (fun z : ℝ × ℝ => dist (projCurve G k' z.1 z.2) (projCurve G k' e z.2)) (e, τ) ∈
        Iio (r₁ / 2) from h0))
  refine ⟨r₁ / 2, by positivity, ?_⟩
  filter_upwards [hunif] with u hu k' τ' hτ' hmem
  -- a parameter of the unit interval with the same point
  obtain ⟨n, hn, hn01, hneq⟩ : ∃ n : ℤ, (k'.isLeft → n = 0) ∧ τ' - n ∈ Icc (0 : ℝ) 1 ∧
      ∀ v, familyCurve G k' v (τ' - n) = familyCurve G k' v τ' := by
    cases k' with
    | inl i =>
      exact ⟨0, fun _ => rfl, by rw [Int.cast_zero, sub_zero]; exact hτ', fun v => by simp⟩
    | inr j =>
      refine ⟨⌊τ'⌋, by simp, ⟨Int.fract_nonneg τ', (Int.fract_lt_one τ').le⟩, fun v => ?_⟩
      have h1 := familyCurve_inr_add_int G j v (τ' - ⌊τ'⌋) ⌊τ'⌋
      rw [sub_add_cancel] at h1
      exact h1.symm
  have hdom : τ' - n ∈ familyDomain k' := by
    cases k' with
    | inl i => exact hn01
    | inr j => exact mem_univ _
  have h1 : projCurve G k' e (τ' - n) ∈ Metric.closedBall (projCurve G κ e t₀) r₁ := by
    rw [Metric.mem_closedBall] at hmem ⊢
    have h2 := hu k' (τ' - n) hn01
    have h3 : projCurve G k' u (τ' - n) = proj (familyCurve G k' u τ') := by
      simp only [projCurve, hneq]
    rw [h3, dist_comm] at h2
    calc dist (projCurve G k' e (τ' - n)) (projCurve G κ e t₀)
        ≤ dist (projCurve G k' e (τ' - n)) (proj (familyCurve G k' u τ')) +
          dist (proj (familyCurve G k' u τ')) (projCurve G κ e t₀) := dist_triangle _ _ _
      _ ≤ r₁ / 2 + r₁ / 2 := add_le_add h2.le hmem
      _ = r₁ := add_halves r₁
  obtain ⟨-, hk, m, hm, hlt⟩ := H k' (τ' - n) hdom h1
  refine ⟨hk, m + n, fun hl => by rw [hm hl, hn hl, add_zero], ?_⟩
  have h4 : τ' - ((m + n : ℤ) : ℝ) - t₀ = τ' - n - m - t₀ := by
    push_cast
    ring
  rw [h4]
  exact hlt

end TangleB

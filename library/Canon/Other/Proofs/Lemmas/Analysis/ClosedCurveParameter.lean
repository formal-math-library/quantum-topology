import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam

/-!
# Smooth dependence on the parameter of a closed curve

A point that moves smoothly on an embedded closed curve has, modulo the period, a smoothly
moving parameter: what is smooth and periodic in the parameter depends smoothly on the point.

## Main results

* `contDiff_comp_curve_parameter`.
-/

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace Canon

/-- If `γ (θ x)` is smooth, then so is `G (π x, θ x)`, for `G` periodic in the parameter. -/
theorem contDiff_comp_curve_parameter {E F X Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {γ : ℝ → E}
    (hγ : ContDiff ℝ ∞ γ) (hper : Periodic γ 1) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) {θ : X → ℝ}
    (hθ : ContDiff ℝ ∞ fun x => γ (θ x)) {π : X → Y} (hπ : ContDiff ℝ ∞ π) {G : Y × ℝ → F}
    (hG : ContDiff ℝ ∞ G) (hGper : ∀ y, Periodic (fun t => G (y, t)) 1) :
    ContDiff ℝ ∞ fun x => G (π x, θ x) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  set t₀ := θ x₀ with ht₀
  obtain ⟨U, hU, τ, hτ, hinv⟩ := exists_local_inverse hγ (hd t₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hinv
  set K := Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ Metric.ball t₀ (min δ (1 / 2))
  have hK : IsCompact (γ '' K) :=
    (isCompact_Icc.diff Metric.isOpen_ball).image hγ.continuous
  have hnot : γ t₀ ∉ γ '' K := by
    rintro ⟨t, ⟨ht, hnb⟩, e⟩
    obtain ⟨k, hk⟩ := hinj t t₀ e
    have hlt : |(k : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    exact hnb (by simp [show t = t₀ by simpa using hk.symm, hδ])
  have hev : ∀ᶠ x in 𝓝 x₀, γ (θ x) ∈ U ∧ γ (θ x) ∉ γ '' K :=
    hθ.continuous.continuousAt.eventually
      (inter_mem hU (hK.isClosed.isOpen_compl.mem_nhds hnot))
  have heq : (fun x => G (π x, θ x)) =ᶠ[𝓝 x₀] fun x => G (π x, τ (γ (θ x))) := by
    filter_upwards [hev] with x hx'
    have hx := hx'.2
    set k : ℤ := -round (θ x - t₀)
    have hk : |θ x + k - t₀| ≤ 1 / 2 := by
      rw [show θ x + k - t₀ = θ x - t₀ - (round (θ x - t₀) : ℤ) by simp [k]; ring]
      exact abs_sub_round (θ x - t₀)
    have hγk : γ (θ x + k) = γ (θ x) := by simpa using hper.int_mul k (θ x)
    have hb : θ x + k ∈ Metric.ball t₀ (min δ (1 / 2)) := by
      by_contra hn
      exact hx ⟨θ x + k, ⟨⟨by linarith [(abs_le.1 hk).1], by linarith [(abs_le.1 hk).2]⟩, hn⟩, hγk⟩
    have := (hball _ (Metric.ball_subset_ball (min_le_left _ _) hb)).2
    rw [hγk] at this
    rw [this]
    simpa using ((hGper (π x)).int_mul k (θ x)).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact hG.contDiffAt.comp x₀
    (hπ.contDiffAt.prodMk ((hτ.contDiffAt hU).comp x₀ hθ.contDiffAt))

end Canon

end

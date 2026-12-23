/-
The curve through a zero from a reading.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.LocalCurve
import Mathlib.Topology.Order.IntermediateValue

/-!
# The curve through a zero from a reading

Let small zeros of a bordered equation map to a space with a real function on it, the reading,
which differs along the zeros from the bordering functional by less than a small multiple of their
distance.  If near the point of `0` a point is the image of a small zero as soon as their readings
agree, the zeros with a given functional form an injective curve in the space whose small pieces
are neighbourhoods of the point.

* `FarTopology.InstantonClosed.exists_localCurve_of_reading`: the curve.
-/

open Set Metric Topology Filter

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {X : Type*} [TopologicalSpace X]

/-- **The curve from a reading.**  A reading close to the bordering functional on the zeros makes
their parametrisation injective, and nearby points with the reading of a zero being that zero make
the pieces of the curve neighbourhoods. -/
theorem exists_localCurve_of_reading (D : E →L[ℝ] F) (q : E →L[ℝ] ℝ) (S : F × ℝ →L[ℝ] E)
    (N : E → F) {c L ρ η : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (hDS : ∀ p, (D (S p), q (S p)) = p)
    (hSD : ∀ u, S (D u, q u) = u) (hS : ∀ p, ‖S p‖ ≤ c * ‖p‖) (hN0 : N 0 = 0)
    (hN : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N y - N z‖ ≤ L * ‖y - z‖) (hsmall : 2 * (c * L) ≤ 1)
    (Θ : E → X) (hΘ : ContinuousOn Θ {u | ‖u‖ ≤ ρ ∧ D u + N u = 0}) (g : X → ℝ)
    (hg : ContinuousAt g (Θ 0)) (hη0 : 0 ≤ η) (hη : 2 * c * η < 1)
    (hread : ∀ u u', ‖u‖ ≤ ρ → D u + N u = 0 → ‖u'‖ ≤ ρ → D u' + N u' = 0 →
      |g (Θ u) - g (Θ u') - q (u - u')| ≤ η * ‖u - u'‖)
    (hiso : ∀ᶠ y in 𝓝 (Θ 0), ∀ u, ‖u‖ ≤ ρ → D u + N u = 0 → g y = g (Θ u) → y = Θ u) :
    ∃ (v : ℝ → E) (σ : ℝ), 0 < σ ∧ ContinuousOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧ v 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (v (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      ∀ s, |s| ≤ σ → ‖v s‖ ≤ ρ ∧ D (v s) + N (v s) = 0 ∧ q (v s) = s ∧
        ∀ t, |t| ≤ σ → ‖v t - v s‖ ≤ 2 * c * |t - s| ∧
          ‖v t - v s - (t - s) • S (0, 1)‖ ≤ c * (L * ‖v t - v s‖) := by
  obtain ⟨w, hw⟩ := exists_zeroCurve D q S N hc hDS hSD hS hN0 hN hsmall
  set ρ' := ρ / (2 * c * ‖q‖ + 1) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'ρ : ρ' ≤ ρ := div_le_self hρ.le (le_add_of_nonneg_left (by positivity))
  have hq : ∀ u, ‖u‖ ≤ ρ' → 2 * c * |q u| ≤ ρ := fun u hu => by
    have h1 : ‖q u‖ ≤ ‖q‖ * ‖u‖ := q.le_opNorm u
    rw [Real.norm_eq_abs] at h1
    have h2 : ρ' * (2 * c * ‖q‖ + 1) = ρ := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * c * ‖q‖ by positivity)]
  have heq : ∀ u, ‖u‖ ≤ ρ' → D u + N u = 0 → u = w (q u) := fun u hu hu0 =>
    (hw (q u) (hq u hu)).2.2.2.1 u (hu.trans hρ'ρ) hu0 rfl
  have hdist : ∀ u u', ‖u‖ ≤ ρ' → D u + N u = 0 → ‖u'‖ ≤ ρ' → D u' + N u' = 0 →
      ‖u - u'‖ ≤ 2 * c * |q u - q u'| := fun u u' hu hu0 hu' hu0' => by
    have h := ((hw _ (hq u' hu')).2.2.2.2 _ (hq u hu)).1
    rwa [← heq u hu hu0, ← heq u' hu' hu0'] at h
  have hinj : InjOn Θ {u | ‖u‖ ≤ ρ' ∧ D u + N u = 0} := fun u hu u' hu' h => by
    have h1 := hread u u' (hu.1.trans hρ'ρ) hu.2 (hu'.1.trans hρ'ρ) hu'.2
    have h2 := hdist u u' hu.1 hu.2 hu'.1 hu'.2
    rw [h, sub_self, zero_sub, abs_neg, map_sub] at h1
    have h3 : |q u - q u'| = 0 := by
      nlinarith [abs_nonneg (q u - q u'), mul_le_mul_of_nonneg_left h2 hη0]
    rw [h3, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hnhds : ∀ δ > 0, Θ '' {u | ‖u‖ < δ ∧ D u + N u = 0} ∈ 𝓝 (Θ 0) := fun δ hδ => by
    set s₀ := min δ ρ' / (2 * c + 1) with hs₀
    have hm : 0 < min δ ρ' := lt_min hδ hρ'0
    have hs₀0 : 0 < s₀ := by positivity
    have hs₀' : 2 * c * s₀ < min δ ρ' := by
      have : s₀ * (2 * c + 1) = min δ ρ' := div_mul_cancel₀ _ (by positivity)
      linarith
    have hsm : ∀ s, |s| ≤ s₀ → 2 * c * |s| ≤ ρ ∧ ‖w s‖ < min δ ρ' := fun s hs => by
      have h1 : 2 * c * |s| < min δ ρ' :=
        (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hs₀'
      have h2 : 2 * c * |s| ≤ ρ := h1.le.trans ((min_le_right _ _).trans hρ'ρ)
      exact ⟨h2, ((hw s h2).1).trans_lt h1⟩
    have hz : ∀ s, |s| ≤ s₀ → ‖w s‖ ≤ ρ ∧ D (w s) + N (w s) = 0 := fun s hs =>
      ⟨(hw s (hsm s hs).1).1.trans (hsm s hs).1, (hw s (hsm s hs).1).2.1⟩
    set G := fun s => g (Θ (w s))
    have hG : ∀ s t, |s| ≤ s₀ → |t| ≤ s₀ → |G s - G t - (s - t)| ≤ 2 * c * η * |s - t| :=
        fun s t hs ht => by
      obtain ⟨h1, h2⟩ := hz s hs
      obtain ⟨h3, h4⟩ := hz t ht
      have h := hread _ _ h1 h2 h3 h4
      rw [map_sub, (hw s (hsm s hs).1).2.2.1, (hw t (hsm t ht).1).2.2.1] at h
      refine h.trans ?_
      rw [mul_comm (2 * c), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (((hw t (hsm t ht).1).2.2.2.2 s (hsm s hs).1).1) hη0
    have hGc : ContinuousOn G (Icc (-s₀) s₀) :=
      (LipschitzOnWith.of_dist_le_mul (K := (1 + 2 * c * η).toNNReal) fun s hs t ht => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        have h := hG s t (abs_le.2 hs) (abs_le.2 ht)
        have h' := abs_sub_abs_le_abs_sub (G s - G t) (s - t)
        linarith).continuousOn
    have hw0 : w 0 = 0 :=
      norm_le_zero_iff.1 (by simpa using (hw 0 (by simpa using hρ.le)).1)
    have hG0 : G 0 = g (Θ 0) := by simp only [G, hw0]
    have hspread : G (-s₀) < g (Θ 0) ∧ g (Θ 0) < G s₀ := by
      have h1 := abs_le.1 (hG s₀ 0 (abs_of_pos hs₀0).le (by simp [hs₀0.le]))
      have h2 := abs_le.1 (hG (-s₀) 0 (by simp [abs_of_pos hs₀0]) (by simp [hs₀0.le]))
      simp only [sub_zero, abs_neg, abs_of_pos hs₀0] at h1 h2
      have h3 : 2 * c * η * s₀ < s₀ := mul_lt_of_lt_one_left hs₀0 hη
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    filter_upwards [hiso, hg.eventually (Ioo_mem_nhds hspread.1 hspread.2)] with y hy hyI
    obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc (by linarith) hGc (Ioo_subset_Icc_self hyI)
    obtain ⟨h1, h2⟩ := hz s (abs_le.2 hs)
    exact ⟨w s, ⟨(hsm s (abs_le.2 hs)).2.trans_le (min_le_left _ _), h2⟩,
      (hy (w s) h1 h2 hGs.symm).symm⟩
  obtain ⟨v, σ, h1, h2, h3, h4, h5, h6⟩ := exists_localCurve D q S N hc hρ'0 hDS hSD hS hN0
    (fun y z hy hz => hN y z (hy.trans hρ'ρ) (hz.trans hρ'ρ)) hsmall Θ
    (hΘ.mono fun u hu => ⟨hu.1.trans hρ'ρ, hu.2⟩) hinj hnhds
  exact ⟨v, σ, h1, h2, h3, h4, h5, fun s hs => ⟨(h6 s hs).1.trans hρ'ρ, (h6 s hs).2⟩⟩

end FarTopology.InstantonClosed

end

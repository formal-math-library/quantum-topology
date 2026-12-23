/-
Points near sheets in a tube about a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeDistance
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Points near sheets in flat tubes

In a tube about a closed orbit let a surface consist of the graphs of functions. Then points near
the surface are near the graphs in their fibres.

## Main result

* `SeibergWitten.VortexPosition.eventually_forall_norm_sub_sheet_le`
-/

open Complex Filter Manifold Metric Set SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include hκ he

/-- **Points near sheets**: if points in a tube are near a surface that consists there of sheets,
then in flat coordinates they are near the sheets. -/
theorem eventually_forall_norm_sub_sheet_le (T : LinearTube e) {ν ρ d d₀ S S' M σ : ℝ}
    (hρ : ρ < T.radius) (hdρ : d < ρ) (hd₀ : 0 < d₀) (hS : S < S') (hσ : |σ| = 1) {q : ℕ}
    {a : Fin q → ℂ → ℂ}
    (ha : ∀ j b b', S ≤ b.re → S ≤ b'.re → ‖a j b - a j b'‖ ≤ M * ‖b - b'‖)
    {W : Set (ℝ × Y)} (hW : ∀ b x : ℂ, S ≤ b.re → x ≠ 0 → ‖x‖ < ρ →
      T.flatBox ν (σ * b, x) ∈ W → ∃ j, x = a j b) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {D : ℕ → Set (ℝ × Y)} {I : Set ℝ} (hI : I ⊆ Ici S')
    (hD : ∀ ε > 0, ∀ᶠ n in atTop, ∀ b x : ℂ, b.re ∈ I → ‖x‖ ∈ Icc d₀ d →
      let p := T.flatBox ν (σ * b, x)
      p ∈ D n → ∃ q ∈ W, dist (p.1, κ p.2) (q.1, κ q.2) ≤ ε * δ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b x : ℂ, b.re ∈ I → ‖x‖ < d → T.flatBox ν (σ * b, x) ∈ D n →
      ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - a j b‖ ≤ ε * δ n := by
  obtain ⟨C, hC, h1⟩ := LinearTube.exists_flatBox_eq hκ he T ν (hdρ.trans hρ)
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, (1 + |M|) * (C * η) ≤ ε := by
    refine ⟨ε / ((1 + |M|) * C), by positivity, le_of_eq ?_⟩
    field_simp
  have h2 : ∀ᶠ n in atTop, C * (η * δ n) < min (S' - S) (min d₀ (min (ρ - d) 1)) := by
    have h2 := (hδ.const_mul η).const_mul C
    rw [mul_zero, mul_zero] at h2
    exact h2.eventually_lt_const (by simp [hS, hd₀, hdρ])
  filter_upwards [hD η hη, h2] with n hn hn' b x hb hx hp
  rcases le_or_gt ‖x‖ d₀ with h3 | h3
  · exact .inl h3
  obtain ⟨p, hp, hpx⟩ := hn b x hb ⟨h3.le, hx.le⟩ hp
  simp only [lt_min_iff] at hn'
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn'
  obtain ⟨b', x', rfl, hb', hx'⟩ := h1 (σ * b) x p hx.le (hpx.trans (by
    rw [le_div_iff₀ hC, mul_comm]
    exact hn4.le))
  replace hb' := hb'.trans (mul_le_mul_of_nonneg_left hpx hC.le)
  replace hx' := hx'.trans (mul_le_mul_of_nonneg_left hpx hC.le)
  have hσ2 : (σ * σ : ℂ) = 1 := by
    rw [← ofReal_mul, ← abs_mul_abs_self, hσ, one_mul, ofReal_one]
  have h4 : ‖σ * b' - b‖ = ‖b' - σ * b‖ := by
    rw [← one_mul b, ← hσ2, mul_assoc, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, hσ,
      one_mul, ← mul_assoc, hσ2, one_mul]
  have h5 : S ≤ (σ * b' : ℂ).re := by
    have h5 := (abs_le.1 ((abs_re_le_norm (σ * b' - b)).trans (h4.trans_le hb'))).1
    have h6 : S' ≤ b.re := hI hb
    rw [sub_re] at h5
    linarith
  obtain ⟨j, hj⟩ := hW (σ * b') x' h5 (fun h6 => by
      rw [h6, zero_sub, norm_neg] at hx'
      exact h3.not_ge (hx'.trans hn2.le)) (by linarith [norm_le_norm_add_norm_sub' x' x])
          (by rwa [← mul_assoc, hσ2, one_mul])
  refine .inr ⟨j, ?_⟩
  have h6 : S ≤ b.re := hS.le.trans (hI hb)
  have h7 : ‖a j (σ * b') - a j b‖ ≤ |M| * (C * (η * δ n)) :=
    (ha j _ _ h5 h6).trans (mul_le_mul (le_abs_self M) (h4.trans_le hb') (norm_nonneg _)
      (abs_nonneg M))
  have h8 : 0 ≤ δ n := by
    have h8 := (norm_nonneg _).trans hb'
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h8 hC) hη
  calc ‖x - a j b‖ = ‖x - x' + (a j (σ * b') - a j b)‖ := by rw [hj, sub_add_sub_cancel]
    _ ≤ C * (η * δ n) + |M| * (C * (η * δ n)) :=
      (norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le hx') h7)
    _ = (1 + |M|) * (C * η) * δ n := by ring
    _ ≤ ε * δ n := mul_le_mul_of_nonneg_right hηε h8

end SeibergWitten.VortexPosition

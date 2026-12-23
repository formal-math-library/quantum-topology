/-
Positions of the zeros of lines near a flat zero of the field.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FieldPart
import Canon.Lemmas.SeibergWitten.FlatRay.LinesAlongRay
import Canon.Lemmas.SeibergWitten.FlatRay.PositionsAlong

/-!
# Positions of zeros near a flat zero of the field

Let the zeros of lines for large perturbations tend to a ray that starts at a zero of the field.
Near the start of the ray they are not farther from it than where they come in, up to a small
multiple of the width of a vortex.

## Main result

* `SeibergWitten.MovingField.exists_norm_le_of_alphaField_eq_zero`
-/

open Complex Filter Manifold Metric Set
open SeibergWitten.FlatRay SeibergWitten.VortexSurface
open SeibergWitten.MovingPath
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingField

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y} {R a c : ℝ}
  (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
  (hw : IsFlatFrame v n 1 (imQ m) w) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hc : 0 < c)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = (r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖)
  {d : ℝ → Y → Fin 3 → ℝ} (hd : ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 →
    d t (f p) ⬝ᵥ d t (f p) = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
      (c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m) = ρ • d t (f p))

include hf hR hi hw hu hn ha hc hr hW hσ hd

/-- **The positions of zeros** near a flat zero of the field: they are at most as far from the ray
as where they come in. -/
theorem exists_norm_le_of_alphaField_eq_zero {E : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HasZeroLimitOver he u (f '' ball 0 R) E r W σ z) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ ε > 0, ∃ η > 0, ∀ᶠ i in atTop, ∀ H, 0 ≤ H → H ≤ η →
      (∀ t, ∀ p : ℝ × ℂ, l / 2 ≤ p.1 → p.1 ≤ l → ‖p.2‖ < 2 * l →
        alphaField he u d (z i) t (f p) = 0 → ‖p.2‖ ≤ H) →
      ∀ t, ∀ p : ℝ × ℂ, 0 < p.1 → p.1 ≤ l / 2 → ‖p.2‖ < 2 * l →
        alphaField he u d (z i) t (f p) = 0 → ‖p.2‖ ≤ H + ε / √(r i * p.1 ^ 3) := by
  obtain ⟨D₀, h1⟩ := exists_norm_snd_le_along_ray
  obtain ⟨D₁, h2⟩ := exists_forall_isAlongRay hf hR hi hw hu hn ha hc hr hW hσ hz
  obtain ⟨L, h1⟩ := h1 (max D₀ D₁) (le_max_left _ _)
  obtain ⟨c₀, hc₀, h1⟩ := h1 L le_rfl
  obtain ⟨l₁, hl₁, h2⟩ := h2 (max D₀ D₁) (le_max_right _ _) L
  refine ⟨min l₁ (min (R / 3) √(c₀ / c)), by positivity, fun l hl hll ε hε => ?_⟩
  obtain ⟨K, hK, h1⟩ := h1 (c * l ^ 2) (by positivity) (by
    have h3 := pow_le_pow_left₀ hl.le (hll.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc] at h3
    linarith) (ε * √(a * c / 2)) (by positivity)
  refine ⟨l / K, by positivity, ?_⟩
  have h3 : ∀ᶠ i in atTop, K ≤ l ^ 3 * (r i * a / 2) :=
    (((hr.atTop_mul_const ha).atTop_div_const two_pos).const_mul_atTop
      (by positivity)).eventually_ge_atTop K
  filter_upwards [h2 l hl (hll.trans (min_le_left _ _)), h3, hr.eventually_gt_atTop 0] with i h2 h3
    hri H hH hHK h4 t p hp0 hpl hp2 hp
  have hκ : 0 < r i * a / 2 := by positivity
  have hlR : 3 * l ≤ R := by
    have := hll.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hball (q : ℝ × ℂ) (h0 : 0 < q.1) (h1 : q.1 ≤ l) (h2 : ‖q.2‖ < 2 * l) : q ∈ ball 0 R := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_of_nonneg h0.le]
    constructor <;> linarith
  have him : (l⁻¹ • ((t + p.1 * I, p.2) : ℂ × ℂ)).1.im = p.1 / l := by
    rw [Prod.smul_fst, Complex.smul_im, div_eq_inv_mul]
    simp
  have hnorm : ‖(l⁻¹ • ((t + p.1 * I, p.2) : ℂ × ℂ)).2‖ = ‖p.2‖ / l := by
    rw [Prod.smul_snd, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, div_eq_inv_mul]
  have h5 := h1 (H := H / l) h3 (by positivity) (by
    rw [mul_div_assoc', div_le_one hl]
    rwa [le_div_iff₀ hK, mul_comm] at hHK) h2 (fun q hq1 hq2 hq3 hq => ?_)
    (l⁻¹ • ((t + p.1 * I, p.2) : ℂ × ℂ)) ?_ ?_ ?_
      ((alphaField_eq_zero_iff hf hw hn hc hd hκ hl (hball p hp0 (by linarith) hp2) hp0 (z i)).1 hp)
  · have h7 : l ^ 3 * (r i * a / 2) * (c * l ^ 2 * (p.1 / l) ^ 3) =
        l ^ 2 * ((a * c / 2) * (r i * p.1 ^ 3)) := by
      field_simp
    have h8 : 0 < √(a * c / 2) := by positivity
    have h9 : 0 < √(r i * p.1 ^ 3) := by positivity
    rw [him, h7, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le, Real.sqrt_mul (by positivity),
      hnorm, div_le_iff₀ hl] at h5
    refine h5.trans_eq ?_
    field_simp
  · have h6 : q = l⁻¹ • (((l * q.1.re : ℝ) + (l * q.1.im : ℝ) * I, l • q.2) : ℂ × ℂ) := by
      refine Prod.ext (Complex.ext ?_ ?_) (inv_smul_smul₀ hl.ne' _).symm <;> simp [hl.ne']
    have h7 : ‖l • q.2‖ = l * ‖q.2‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
    have h8 : 0 < l * q.1.im := by nlinarith
    have h9 : l * q.1.im ≤ l := by nlinarith
    have h10 : ‖l • q.2‖ < 2 * l := by nlinarith
    rw [h6] at hq
    have h11 := h4 (l * q.1.re) (l * q.1.im, l • q.2) (by dsimp only; nlinarith) h9 h10
      ((alphaField_eq_zero_iff hf hw hn hc hd hκ hl (hball (l * q.1.im, l • q.2) h8 h9 h10) h8
        (z i)).2 hq)
    rw [le_div_iff₀ hl, mul_comm, ← h7]
    exact h11
  · rw [him]
    positivity
  · rw [him, div_le_iff₀ hl]
    linarith
  · rw [hnorm, div_lt_iff₀ hl]
    exact hp2

end SeibergWitten.MovingField

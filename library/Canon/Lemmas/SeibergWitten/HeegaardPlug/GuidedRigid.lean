/-
Handles, strips and numbers for the surfaces of guided fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaisedHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaySection

/-!
# Preparations for the surfaces of guided fields

The surface of a disc runs through a narrow strip into the handles, which have a barrier. We collect
what does not depend on the field: the rays before the barrier, the points of a narrow disc, and
numbers that are the same for all handles with the same radii.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.IsRaised.isFlatRay`
* `SeibergWitten.HeegaardPlug.eventually_ncard_narrowDisc`
* `SeibergWitten.HeegaardPlug.exists_forall_handle`
-/

open Complex Filter Set Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Before the barrier the ray of a raised handle is as flat as that of the handle. -/
theorem Handle.IsRaised.isFlatRay {w d : ℝ} {H H' : Handle w d} {a b : ℝ} (h : H.IsRaised H' a b)
    (ha : 1 ≤ a) {l : ℝ} (hl : l ≤ a) (hlH : l ≤ H.tubeLength) :
    H'.toExactField.IsFlatRay 1 1 l H.tubeWidth H'.speed H'.rate spacePoint := by
  have h1 := H.isFlatRay.mono hlH le_rfl
  have h2 (p : ℂ × ℝ) (hp : p ∈ rayDomain l H.tubeWidth) : p.1.re < a := by
    obtain hp | hp := hp
    · have h3 : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := hp
      have h4 := p.1.re_le_norm
      nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    · exact hp.1.2.trans_le hl
  have h3 (c : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : H'.vector c x = H.vector c x := by
    simp only [ExactField.vector, h.frame_eq]
  refine ⟨h1.contMDiffOn, fun p hp v => (h1.mfderiv_apply p hp v).trans (h3 _ _).symm,
    fun p hp => ?_⟩
  rw [ExactField.field_eq_of_eventually (G := H.toExactField) ?_ fun k => by rw [h.frame_eq],
    h1.field_apply p hp, h.speed_eq, h.rate_eq _ fun h => (h2 p hp).not_ge h.1]
  have h4 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (spacePoint p) := by fun_prop
  filter_upwards [h4.eventually_lt_const (h2 p hp)] with x hx
  exact h.form_eq x fun h => hx.not_ge h.1

/-- In a narrow strip a disc has as many points in a set, if the strip is only a little narrower. -/
theorem eventually_ncard_narrowDisc {X : Type*} {q : ℂ → X} {s : Set X}
    (hs : {ζ ∈ verticalStrip 0 1 | q ζ ∈ s}.Finite) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 4)) :
    ∀ᶠ μ in 𝓝[>] 0, {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧ narrowDisc ε μ q ζ ∈ s}.ncard =
      {ζ ∈ verticalStrip 0 1 | q ζ ∈ s}.ncard := by
  have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ ζ ∈ {ζ ∈ verticalStrip 0 1 | q ζ ∈ s},
      2 * μ < ζ.re ∧ 2 * μ < 1 - ζ.re := by
    refine (eventually_all_finite hs).2 fun ζ hζ => ?_
    have h2 : 0 < min ζ.re (1 - ζ.re) / 2 := half_pos (lt_min hζ.1.1 (sub_pos.2 hζ.1.2))
    filter_upwards [Ioo_mem_nhdsGT h2] with μ hμ
    constructor <;> linarith [hμ.2, min_le_left ζ.re (1 - ζ.re), min_le_right ζ.re (1 - ζ.re)]
  filter_upwards [h1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with μ h1 hμ
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have hl' : ((1 - 2 * ε + 2 * μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  rw [← ncard_image_of_injective {ζ ∈ verticalStrip 0 1 | q ζ ∈ s}
    (f := fun ζ : ℂ => ((1 - 2 * ε + 2 * μ : ℝ) * ζ + (ε - μ : ℝ) : ℂ)) fun ζ ζ' h =>
      mul_left_cancel₀ hl' (add_right_cancel h)]
  congr 1
  ext ζ
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨_, ⟨?_, h3⟩, by field_simp; ring⟩
    rw [Complex.HadamardThreeLines.verticalStrip, mem_preimage, div_ofReal_re, sub_re, ofReal_re]
    constructor
    · exact div_pos (by linarith [h2.1, hμ.1]) hl
    · rw [div_lt_one hl]
      linarith [h2.2, hμ.1]
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨h2, h3⟩ := h1 ζ hζ
    have h4 : ((1 - 2 * ε + 2 * μ : ℝ) * ζ + (ε - μ : ℝ) : ℂ).re =
      (1 - 2 * ε + 2 * μ) * ζ.re + (ε - μ) := by simp
    refine ⟨?_, ?_⟩
    · rw [h4]
      constructor <;> nlinarith [hε.1, hε.2, hμ.1, hμ.2]
    · rw [narrowDisc, add_sub_cancel_right, mul_div_cancel_left₀ _ hl']
      exact hζ.2

/-- Numbers that serve for all handles with the same radii depend on these radii only. -/
theorem exists_forall_handle {w : ℝ} {Q : ∀ {d : ℝ}, Handle w d → Handle w d → ℝ → Prop}
    (h : ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K, ∀ H' : Handle w d, H'.stretch = H.stretch →
      H'.radius = H.radius → Q H H' K) :
    ∃ (d₀ : ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), ∀ d ≥ d₀, ∀ H : Handle w d, ∃ H₀ : Handle w d,
      H₀.radius = H.radius ∧ Q H₀ H (K d H.stretch H.radius) := by
  obtain ⟨d₀, h⟩ := h
  choose K hK using h
  classical
  refine ⟨d₀, fun d s r => if h : d₀ ≤ d ∧ ∃ H : Handle w d, H.stretch = s ∧ H.radius = r then
    K d h.1 h.2.choose else 0, fun d hd H => ?_⟩
  have h1 : d₀ ≤ d ∧ ∃ H₀ : Handle w d, H₀.stretch = H.stretch ∧ H₀.radius = H.radius :=
    ⟨hd, H, rfl, rfl⟩
  refine ⟨h1.2.choose, h1.2.choose_spec.2, ?_⟩
  simp only [dif_pos h1]
  exact hK d h1.1 _ H h1.2.choose_spec.1.symm h1.2.choose_spec.2.symm

end SeibergWitten.HeegaardPlug

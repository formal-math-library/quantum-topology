/-
The blend of a rectangle of a relative link of the cylinder with the cone over one of its ends:
the local analysis near the end.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-!
# The blend with the cone over an end: local analysis

Let `F (u, s, t)` be a smooth family of maps of the `(s, t)`-plane into a real inner product
space, `u ∈ [0, 1]` the time, and `c` a point.  The blend of `F (u, ·)` with the cone over its
end arc `t ↦ F (u, 0, t)` with apex `c` moves the point `F (u, s, t)` the fraction
`τ χ(s / ε)` of the way to the point at depth `s` on the segment from `F (u, 0, t)` to `c`.

The main result `Skein.RelKauffmanCylinder.exists_endBlend_local` says that, when along the end
the end arc is injective, the differential of `F (u, ·)` is injective, and some covector vanishes
on the velocity of the end arc, is negative on the direction to `c` and nonpositive on the inward
velocity, the blend is an immersion and injective on a strip `[0, S₁] × [-1, 1]` whose depth
`S₁` does not depend on the profile `χ`, on `ε`, on the stage `τ` or on the time `u`, provided
`x χ(x)` never decreases faster than at a rate `δ` which depends on `F` and `c` only.

## Route

The partial derivatives of the blend are `(1 - λ) v + λ w + O(s)` and `e + O(s)`, where `v` is
the inward velocity, `w` the direction to `c`, `e` the velocity of the end arc and
`λ = τ (χ + x χ')` at `x = s / ε` lies in `[-δ, 1]`
(`Skein.RelKauffmanCylinder.EndBlendLocal.blend_s_estimate`, `blend_t_estimate`).  A vector
orthogonal to `e` with positive inner products with `v` and `w`
(`Skein.RelKauffmanCylinder.EndBlendLocal.coneNormal`) and the vector `e` itself give two
functionals for which the system of the two partial derivatives is dominated by its diagonal
(`Skein.RelKauffmanCylinder.EndBlendLocal.EndBounds.key`,
`Skein.RelKauffmanCylinder.EndBlendLocal.eq_zero_of_dominant_system`): this is the immersion, and,
by Rolle's theorem along the segment joining two points with the same image, the injectivity for
points whose second coordinates are close.  Points whose second coordinates are not close have
images close to distant points of the end arc.
-/

open Set
open scoped ContDiff RealInnerProductSpace

namespace Skein

namespace RelKauffmanCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace EndBlendLocal

/-! ### A normal positive on two vectors -/

/-- The part of `x` orthogonal to `e`, scaled by the square of the norm of `e`. -/
def perpTo (e x : E) : E := ‖e‖ ^ 2 • x - ⟪x, e⟫ • e

/-- A vector orthogonal to `e` whose inner products with `v` and with `w` are positive as soon
as `v` and `w` are not opposite modulo `e`. -/
def coneNormal (e v w : E) : E := ‖perpTo e w‖ • perpTo e v + ‖perpTo e v‖ • perpTo e w

/-- The scaled orthogonal part is orthogonal to `e`. -/
theorem inner_perpTo_self (e x : E) : ⟪perpTo e x, e⟫ = 0 := by
  unfold perpTo
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Against a vector orthogonal to `e`, the scaled orthogonal part of `x` is as good as `x`. -/
theorem inner_perpTo_right {e y : E} (hy : ⟪y, e⟫ = 0) (x : E) :
    ⟪y, perpTo e x⟫ = ‖e‖ ^ 2 * ⟪y, x⟫ := by
  unfold perpTo
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hy, mul_zero, sub_zero]

/-- The vector `coneNormal e v w` is orthogonal to `e`. -/
theorem inner_coneNormal_self (e v w : E) : ⟪coneNormal e v w, e⟫ = 0 := by
  unfold coneNormal
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_perpTo_self,
    inner_perpTo_self, mul_zero, mul_zero, add_zero]

/-- If `v` and `e` are linearly independent and some covector vanishes on `e`, is negative on `w`
and nonpositive on `v`, then `v` and `w` are not opposite modulo `e`, and the vector
`coneNormal e v w` has positive inner products with both. -/
theorem inner_coneNormal_pos {e v w : E}
    (hind : ∀ α β : ℝ, α • v + β • e = 0 → α = 0 ∧ β = 0) (ℓ : E →L[ℝ] ℝ) (he : ℓ e = 0)
    (hw : ℓ w < 0) (hv : ℓ v ≤ 0) :
    0 < ⟪coneNormal e v w, v⟫ ∧ 0 < ⟪coneNormal e v w, w⟫ := by
  have he0 : e ≠ 0 := by
    rintro rfl
    have := (hind 0 1 (by simp)).2
    exact one_ne_zero this
  have hne : 0 < ‖e‖ ^ 2 := by positivity
  set a := perpTo e v with ha
  set b := perpTo e w with hb
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : (‖e‖ ^ 2) • v + (-⟪v, e⟫) • e = 0 := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact h0
    exact hne.ne' (hind _ _ h1).1
  have hℓa : ℓ a = ‖e‖ ^ 2 * ℓ v := by
    rw [ha, perpTo, map_sub, map_smul, map_smul, he, smul_zero, sub_zero, smul_eq_mul]
  have hℓb : ℓ b = ‖e‖ ^ 2 * ℓ w := by
    rw [hb, perpTo, map_sub, map_smul, map_smul, he, smul_zero, sub_zero, smul_eq_mul]
  have hℓb' : ℓ b < 0 := by
    rw [hℓb]
    exact mul_neg_of_pos_of_neg hne hw
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hℓb'
    exact lt_irrefl _ hℓb'
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hcs : 0 < ‖a‖ * ‖b‖ + ⟪a, b⟫ := by
    have h1 : -(‖a‖ * ‖b‖) ≤ ⟪a, b⟫ := neg_le_of_abs_le (abs_real_inner_le_norm a b)
    rcases (neg_le_iff_add_nonneg'.1 h1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : ⟪a, -b⟫ = ‖a‖ * ‖-b‖ := by
        rw [inner_neg_right, norm_neg]
        linarith
      have h3 := (inner_eq_norm_mul_iff_real).1 h2
      rw [norm_neg] at h3
      have h4 := congrArg ℓ h3
      rw [map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul, hℓa] at h4
      have h5 : ‖b‖ * (‖e‖ ^ 2 * ℓ v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hbpos.le (mul_nonpos_of_nonneg_of_nonpos hne.le hv)
      have h6 : 0 < ‖a‖ * -ℓ b := mul_pos hapos (neg_pos.2 hℓb')
      linarith
  have hn : ⟪coneNormal e v w, e⟫ = 0 := inner_coneNormal_self e v w
  have h1 : ‖e‖ ^ 2 * ⟪coneNormal e v w, v⟫ = ‖a‖ * (‖a‖ * ‖b‖ + ⟪a, b⟫) := by
    rw [← inner_perpTo_right hn v, ← ha]
    unfold coneNormal
    rw [← ha, ← hb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm a b]
    ring
  have h2 : ‖e‖ ^ 2 * ⟪coneNormal e v w, w⟫ = ‖b‖ * (‖a‖ * ‖b‖ + ⟪a, b⟫) := by
    rw [← inner_perpTo_right hn w, ← hb]
    unfold coneNormal
    rw [← ha, ← hb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  constructor
  · refine (mul_pos_iff_of_pos_left hne).1 ?_
    rw [h1]
    exact mul_pos hapos hcs
  · refine (mul_pos_iff_of_pos_left hne).1 ?_
    rw [h2]
    exact mul_pos hbpos hcs

/-! ### The profile -/

/-- A differentiable nonincreasing function `χ` with values in `[0, 1]` for which `x χ(x)` never
decreases faster than at the rate `δ`: on the half-line `x ≥ 0` the function `x χ'(x)` lies in
`[-(1 + δ), 0]` and the derivative `χ(x) + x χ'(x)` of `x χ(x)` lies in `[-δ, 1]`. -/
theorem profile_bounds {χ : ℝ → ℝ} {δ : ℝ} (hχ : Differentiable ℝ χ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hanti : Antitone χ)
    (hslow : ∀ x, -δ ≤ deriv (fun y => y * χ y) x) {x : ℝ} (hx : 0 ≤ x) :
    x * deriv χ x ≤ 0 ∧ -(1 + δ) ≤ x * deriv χ x ∧ -δ ≤ χ x + x * deriv χ x ∧
      χ x + x * deriv χ x ≤ 1 := by
  have hd : deriv χ x ≤ 0 := hanti.deriv_nonpos
  have hprod : deriv (fun y => y * χ y) x = χ x + x * deriv χ x := by
    have h := ((hasDerivAt_id x).mul (hχ x).hasDerivAt).deriv
    simp only [id_eq, one_mul] at h
    exact h
  have h1 : x * deriv χ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hd
  have h2 := hslow x
  rw [hprod] at h2
  have h3 := h01 x
  refine ⟨h1, by linarith, h2, by linarith⟩

/-! ### Estimates of the partial derivatives of the blend -/

/-- The partial derivative of the blend along the first variable is, up to an error of the order
of `s`, the combination `v + λ (w - v)` of the inward velocity `v` and the direction `w` to the
apex, with `λ = τ (χ + x χ')`. -/
theorem blend_s_estimate {Fs v w D : E} {τ χx dχ ε s L δ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hχ : 0 ≤ χx ∧ χx ≤ 1) (hε : 0 < ε) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hd0 : s / ε * dχ ≤ 0) (hd1 : -(1 + δ) ≤ s / ε * dχ) (hδ : δ ≤ 1)
    (h1 : ‖Fs - v‖ ≤ L * s) (h2 : ‖D - s • (w - v)‖ ≤ L * s ^ 2) :
    ‖Fs + τ • ((dχ / ε) • D + χx • (w - Fs)) - (v + (τ * (χx + s / ε * dχ)) • (w - v))‖ ≤
      3 * L * s := by
  have key : Fs + τ • ((dχ / ε) • D + χx • (w - Fs)) - (v + (τ * (χx + s / ε * dχ)) • (w - v)) =
      (1 - τ * χx) • (Fs - v) + (τ * (dχ / ε)) • (D - s • (w - v)) := by
    have hs' : s / ε * dχ = dχ / ε * s := by ring
    rw [hs']
    module
  rw [key]
  have hτχ : 0 ≤ τ * χx ∧ τ * χx ≤ 1 :=
    ⟨mul_nonneg hτ.1 hχ.1, mul_le_one₀ hτ.2 hχ.1 hχ.2⟩
  have hA : ‖(1 - τ * χx) • (Fs - v)‖ ≤ L * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 - τ * χx) * ‖Fs - v‖ ≤ 1 * ‖Fs - v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ L * s := by rw [one_mul]; exact h1
  have hB : ‖(τ * (dχ / ε)) • (D - s • (w - v))‖ ≤ 2 * L * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ.1]
    have h3 : |dχ / ε| * s ≤ 2 := by
      have h4 : |dχ / ε| * s = |s / ε * dχ| := by
        rw [abs_mul, abs_div, abs_div, abs_of_nonneg hs, abs_of_pos hε]
        ring
      rw [h4, abs_of_nonpos hd0]
      linarith
    calc τ * |dχ / ε| * ‖D - s • (w - v)‖ ≤ 1 * |dχ / ε| * (L * s ^ 2) := by
          gcongr
          exact hτ.2
      _ = |dχ / ε| * s * (L * s) := by ring
      _ ≤ 2 * (L * s) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hL hs)
      _ = 2 * L * s := by ring
  calc ‖(1 - τ * χx) • (Fs - v) + (τ * (dχ / ε)) • (D - s • (w - v))‖
      ≤ ‖(1 - τ * χx) • (Fs - v)‖ + ‖(τ * (dχ / ε)) • (D - s • (w - v))‖ := norm_add_le _ _
    _ ≤ L * s + 2 * L * s := add_le_add hA hB
    _ = 3 * L * s := by ring

/-- The partial derivative of the blend along the second variable is, up to an error of the
order of `s`, the velocity `e` of the end arc. -/
theorem blend_t_estimate {Ft e : E} {τ χx s L M : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hχ : 0 ≤ χx ∧ χx ≤ 1) (hs : 0 ≤ s) (h : ‖Ft - e‖ ≤ L * s) (he : ‖e‖ ≤ M) :
    ‖Ft + τ • (χx • ((1 - s) • e - Ft)) - e‖ ≤ (L + M) * s := by
  have key : Ft + τ • (χx • ((1 - s) • e - Ft)) - e =
      (1 - τ * χx) • (Ft - e) - (τ * χx * s) • e := by
    module
  rw [key]
  have hτχ : 0 ≤ τ * χx ∧ τ * χx ≤ 1 :=
    ⟨mul_nonneg hτ.1 hχ.1, mul_le_one₀ hτ.2 hχ.1 hχ.2⟩
  have hA : ‖(1 - τ * χx) • (Ft - e)‖ ≤ L * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 - τ * χx) * ‖Ft - e‖ ≤ 1 * ‖Ft - e‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ L * s := by rw [one_mul]; exact h
  have hB : ‖(τ * χx * s) • e‖ ≤ M * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτχ.1 hs)]
    have hM : 0 ≤ M := (norm_nonneg e).trans he
    calc τ * χx * s * ‖e‖ ≤ 1 * s * M := by
          gcongr
          exact hτχ.2
      _ = M * s := by ring
  calc ‖(1 - τ * χx) • (Ft - e) - (τ * χx * s) • e‖
      ≤ ‖(1 - τ * χx) • (Ft - e)‖ + ‖(τ * χx * s) • e‖ := norm_sub_le _ _
    _ ≤ L * s + M * s := add_le_add hA hB
    _ = (L + M) * s := by ring

/-- A pair of reals solving a homogeneous system whose diagonal dominates vanishes. -/
theorem eq_zero_of_dominant_system {α β a b c d c₁ c₂ K₁ K₂ : ℝ} (h1 : α * a + β * b = 0)
    (h2 : α * c + β * d = 0) (ha : c₁ ≤ a) (hb : |b| ≤ K₁) (hd : c₂ ≤ d) (hc : |c| ≤ K₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : K₁ * K₂ < c₁ * c₂) : α = 0 ∧ β = 0 := by
  have hK₁ : 0 ≤ K₁ := (abs_nonneg b).trans hb
  have hK₂ : 0 ≤ K₂ := (abs_nonneg c).trans hc
  have e1 : |α| * c₁ ≤ |β| * K₁ := by
    have h3 : |α| * a = |β| * |b| := by
      have h4 : α * a = -(β * b) := by linarith
      have h5 := congrArg abs h4
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hc₁.trans_le ha)] at h5
      exact h5
    calc |α| * c₁ ≤ |α| * a := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ = |β| * |b| := h3
      _ ≤ |β| * K₁ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have e2 : |β| * c₂ ≤ |α| * K₂ := by
    have h3 : |β| * d = |α| * |c| := by
      have h4 : β * d = -(α * c) := by linarith
      have h5 := congrArg abs h4
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hc₂.trans_le hd)] at h5
      exact h5
    calc |β| * c₂ ≤ |β| * d := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = |α| * |c| := h3
      _ ≤ |α| * K₂ := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have e3 : |α| * (c₁ * c₂ - K₁ * K₂) ≤ 0 := by
    have h3 : |α| * c₁ * c₂ ≤ |β| * K₁ * c₂ := mul_le_mul_of_nonneg_right e1 hc₂.le
    have h4 : |β| * c₂ * K₁ ≤ |α| * K₂ * K₁ := mul_le_mul_of_nonneg_right e2 hK₁
    nlinarith
  have hα : α = 0 := by
    by_contra hne
    have h3 : 0 < |α| * (c₁ * c₂ - K₁ * K₂) := mul_pos (abs_pos.2 hne) (by linarith)
    linarith
  refine ⟨hα, ?_⟩
  rw [hα, abs_zero, zero_mul] at e2
  by_contra hne
  have h3 : 0 < |β| * c₂ := mul_pos (abs_pos.2 hne) hc₂
  linarith

/-- The estimates of the partial derivatives `Bs`, `Bt` of the blend at a point, tested against
the normal `n₀` and the velocity `e₀` of the end arc at a nearby base point. -/
theorem blend_pointwise {n₀ e₀ v₀ w₀ vt wt et Bs Bt : E} {c₀ m₂ M L d s δ lam : ℝ}
    (hne : ⟪n₀, e₀⟫ = 0) (hnv : c₀ ≤ ⟪n₀, v₀⟫) (hnw : c₀ ≤ ⟪n₀, w₀⟫) (hn : ‖n₀‖ ≤ M)
    (he₀ : ‖e₀‖ ≤ M) (hm : m₂ ≤ ‖e₀‖ ^ 2) (hv : ‖vt - v₀‖ ≤ L * d) (hw : ‖wt - w₀‖ ≤ L * d)
    (he : ‖et - e₀‖ ≤ L * d) (hvt : ‖vt‖ ≤ M) (hwt : ‖wt‖ ≤ M) (hlam : -δ ≤ lam ∧ lam ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hBs : ‖Bs - (vt + lam • (wt - vt))‖ ≤ 3 * L * s) (hBt : ‖Bt - et‖ ≤ (L + M) * s) :
    c₀ - 2 * M * L * d - 2 * δ * M ^ 2 - 3 * M * L * s ≤ ⟪n₀, Bs⟫ ∧
      |⟪n₀, Bt⟫| ≤ M * L * d + M * (L + M) * s ∧
      m₂ - M * L * d - M * (L + M) * s ≤ ⟪e₀, Bt⟫ ∧
      |⟪e₀, Bs⟫| ≤ M * (3 * M + 3 * L) := by
  have hM : 0 ≤ M := (norm_nonneg n₀).trans hn
  have hLd : 0 ≤ L * d := mul_nonneg hL hd
  have hLs : 0 ≤ L * s := mul_nonneg hL hs.1
  -- inner products with differences
  have i1 : |⟪n₀, vt - v₀⟫| ≤ M * (L * d) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn hv (norm_nonneg _) hM)
  have i2 : |⟪n₀, wt - w₀⟫| ≤ M * (L * d) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn hw (norm_nonneg _) hM)
  have i3 : |⟪n₀, et - e₀⟫| ≤ M * (L * d) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn he (norm_nonneg _) hM)
  have i4 : |⟪n₀, Bs - (vt + lam • (wt - vt))⟫| ≤ M * (3 * L * s) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn hBs (norm_nonneg _) hM)
  have i5 : |⟪n₀, Bt - et⟫| ≤ M * ((L + M) * s) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn hBt (norm_nonneg _) hM)
  have i6 : |⟪e₀, et - e₀⟫| ≤ M * (L * d) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul he₀ he (norm_nonneg _) hM)
  have i7 : |⟪e₀, Bt - et⟫| ≤ M * ((L + M) * s) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul he₀ hBt (norm_nonneg _) hM)
  have hwv : ‖wt - vt‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
  have i8 : |⟪n₀, wt - vt⟫| ≤ M * (2 * M) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn hwv (norm_nonneg _) hM)
  -- the four claims
  have ea : c₀ - M * (L * d) ≤ ⟪n₀, vt⟫ := by
    have h1 : ⟪n₀, vt⟫ = ⟪n₀, v₀⟫ + ⟪n₀, vt - v₀⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have h2 := neg_le_of_abs_le i1
    linarith
  have eb : c₀ - M * (L * d) ≤ ⟪n₀, wt⟫ := by
    have h1 : ⟪n₀, wt⟫ = ⟪n₀, w₀⟫ + ⟪n₀, wt - w₀⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have h2 := neg_le_of_abs_le i2
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ⟪n₀, Bs⟫ = ⟪n₀, vt⟫ + lam * ⟪n₀, wt - vt⟫ +
        ⟪n₀, Bs - (vt + lam • (wt - vt))⟫ := by
      rw [← real_inner_smul_right, ← inner_add_right, ← inner_add_right, add_sub_cancel]
    have h2 := neg_le_of_abs_le i4
    have h3 : c₀ - M * (L * d) - 2 * δ * M ^ 2 ≤ ⟪n₀, vt⟫ + lam * ⟪n₀, wt - vt⟫ := by
      rcases le_total 0 lam with hl | hl
      · have h4 : ⟪n₀, vt⟫ + lam * ⟪n₀, wt - vt⟫ = (1 - lam) * ⟪n₀, vt⟫ + lam * ⟪n₀, wt⟫ := by
          rw [inner_sub_right]
          ring
        rw [h4]
        have h5 : (1 - lam) * (c₀ - M * (L * d)) ≤ (1 - lam) * ⟪n₀, vt⟫ :=
          mul_le_mul_of_nonneg_left ea (by linarith [hlam.2])
        have h6 : lam * (c₀ - M * (L * d)) ≤ lam * ⟪n₀, wt⟫ :=
          mul_le_mul_of_nonneg_left eb hl
        have h7 : 0 ≤ 2 * δ * M ^ 2 := mul_nonneg (mul_nonneg zero_le_two hδ.1) (sq_nonneg M)
        linarith
      · have h4 : -(δ * (M * (2 * M))) ≤ lam * ⟪n₀, wt - vt⟫ := by
          have h5 : |lam * ⟪n₀, wt - vt⟫| ≤ δ * (M * (2 * M)) := by
            rw [abs_mul]
            exact mul_le_mul (by rw [abs_of_nonpos hl]; linarith [hlam.1]) i8 (abs_nonneg _)
              hδ.1
          exact neg_le_of_abs_le h5
        have h6 : δ * (M * (2 * M)) = 2 * δ * M ^ 2 := by ring
        linarith
    have e1 : 0 ≤ M * (L * d) := mul_nonneg hM hLd
    have e2 : M * (3 * L * s) = 3 * M * L * s := by ring
    have e3 : 2 * M * L * d = 2 * (M * (L * d)) := by ring
    linarith
  · have h1 : ⟪n₀, Bt⟫ = ⟪n₀, et - e₀⟫ + ⟪n₀, Bt - et⟫ := by
      rw [← inner_add_right, sub_add_sub_cancel', inner_sub_right, hne, sub_zero]
    rw [h1]
    calc |⟪n₀, et - e₀⟫ + ⟪n₀, Bt - et⟫| ≤ |⟪n₀, et - e₀⟫| + |⟪n₀, Bt - et⟫| := abs_add_le _ _
      _ ≤ M * (L * d) + M * ((L + M) * s) := add_le_add i3 i5
      _ = M * L * d + M * (L + M) * s := by ring
  · have h1 : ⟪e₀, Bt⟫ = ‖e₀‖ ^ 2 + ⟪e₀, et - e₀⟫ + ⟪e₀, Bt - et⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← inner_add_right]
      congr 1
      abel
    have h2 := neg_le_of_abs_le i6
    have h3 := neg_le_of_abs_le i7
    have e1 : M * L * d = M * (L * d) := by ring
    have e2 : M * (L + M) * s = M * ((L + M) * s) := by ring
    linarith
  · have h1 : ‖Bs‖ ≤ 3 * M + 3 * L := by
      have h2 : Bs = vt + lam • (wt - vt) + (Bs - (vt + lam • (wt - vt))) := by abel
      have h3 : ‖lam • (wt - vt)‖ ≤ 2 * M := by
        rw [norm_smul, Real.norm_eq_abs]
        have h4 : |lam| ≤ 1 := abs_le.2 ⟨by linarith [hlam.1, hδ.2], hlam.2⟩
        calc |lam| * ‖wt - vt‖ ≤ 1 * (2 * M) :=
              mul_le_mul h4 hwv (norm_nonneg _) zero_le_one
          _ = 2 * M := one_mul _
      have h5 : 3 * L * s ≤ 3 * L := by nlinarith [hs.2]
      calc ‖Bs‖ = ‖vt + lam • (wt - vt) + (Bs - (vt + lam • (wt - vt)))‖ := by rw [← h2]
        _ ≤ ‖vt‖ + ‖lam • (wt - vt)‖ + ‖Bs - (vt + lam • (wt - vt))‖ := norm_add₃_le
        _ ≤ M + 2 * M + 3 * L := by linarith
        _ = 3 * M + 3 * L := by ring
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul he₀ h1 (norm_nonneg _) hM)

/-! ### Partial derivatives -/

/-- The partial derivative of `F` along its second variable `s`. -/
noncomputable def dS (F : ℝ × ℝ × ℝ → E) (x : ℝ × ℝ × ℝ) : E := fderiv ℝ F x (0, 1, 0)

/-- The partial derivative of `F` along its third variable `t`. -/
noncomputable def dT (F : ℝ × ℝ × ℝ → E) (x : ℝ × ℝ × ℝ) : E := fderiv ℝ F x (0, 0, 1)

/-- The partial derivative along `s` of a smooth map is smooth. -/
theorem contDiff_dS {F : ℝ × ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dS F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The partial derivative along `t` of a smooth map is smooth. -/
theorem contDiff_dT {F : ℝ × ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dT F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivative of `F` along the line of the variable `s`. -/
theorem hasDerivAt_s {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (u s t : ℝ) :
    HasDerivAt (fun s' => F (u, s', t)) (dS F (u, s, t)) s := by
  have h : HasDerivAt (fun s' : ℝ => ((u, s', t) : ℝ × ℝ × ℝ)) (0, 1, 0) s :=
    (hasDerivAt_const s u).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact (hF (u, s, t)).hasFDerivAt.comp_hasDerivAt s h

/-- The derivative of `F` along the line of the variable `t`. -/
theorem hasDerivAt_t {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (u s t : ℝ) :
    HasDerivAt (fun t' => F (u, s, t')) (dT F (u, s, t)) t := by
  have h : HasDerivAt (fun t' : ℝ => ((u, s, t') : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const t u).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact (hF (u, s, t)).hasFDerivAt.comp_hasDerivAt t h

/-- The differential of the map `F (u, ·)` of the `(s, t)`-plane, through the two partial
derivatives. -/
theorem fderiv_slice {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (u s t α β : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (s, t) (α, β) =
      α • dS F (u, s, t) + β • dT F (u, s, t) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => ((u, q) : ℝ × ℝ × ℝ))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (s, t) :=
    (hasFDerivAt_const u (s, t)).prodMk (hasFDerivAt_id (s, t))
  have h2 : fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (s, t) = _ :=
    ((hF (u, s, t)).hasFDerivAt.comp (s, t) h).fderiv
  rw [h2]
  have h3 : ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (α, β) =
      α • ((0, 1, 0) : ℝ × ℝ × ℝ) + β • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp
  rw [ContinuousLinearMap.comp_apply, h3, map_add, map_smul, map_smul]
  rfl

/-- The blend of the map `F (u, ·)` with the cone over its end arc `s = 0` with apex `c`. -/
noncomputable def blend (F : ℝ × ℝ × ℝ → E) (c : E) (χ : ℝ → ℝ) (ε τ u : ℝ) (q : ℝ × ℝ) : E :=
  F (u, q) + τ • (χ (q.1 / ε) • (c + (1 - q.1) • (F (u, 0, q.2) - c) - F (u, q)))

/-- The partial derivative of the blend along the first variable. -/
noncomputable def blendS (F : ℝ × ℝ × ℝ → E) (c : E) (χ : ℝ → ℝ) (ε τ u s t : ℝ) : E :=
  dS F (u, s, t) + τ • ((deriv χ (s / ε) / ε) • (c + (1 - s) • (F (u, 0, t) - c) - F (u, s, t)) +
    χ (s / ε) • (c - F (u, 0, t) - dS F (u, s, t)))

/-- The partial derivative of the blend along the second variable. -/
noncomputable def blendT (F : ℝ × ℝ × ℝ → E) (χ : ℝ → ℝ) (ε τ u s t : ℝ) : E :=
  dT F (u, s, t) + τ • (χ (s / ε) • ((1 - s) • dT F (u, 0, t) - dT F (u, s, t)))

/-- The derivative of the blend along the line of the variable `s`. -/
theorem hasDerivAt_blend_s {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (c : E) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) (ε τ u s t : ℝ) :
    HasDerivAt (fun s' => blend F c χ ε τ u (s', t)) (blendS F c χ ε τ u s t) s := by
  have h₁ := hasDerivAt_s hF u s t
  have h₂ : HasDerivAt (fun s' => χ (s' / ε)) (deriv χ (s / ε) / ε) s := by
    have h := (hχ (s / ε)).hasDerivAt.comp s ((hasDerivAt_id s).div_const ε)
    simp only [id_eq, mul_one_div] at h
    exact h
  have h₃ : HasDerivAt (fun s' => c + (1 - s') • (F (u, 0, t) - c) - F (u, s', t))
      (c - F (u, 0, t) - dS F (u, s, t)) s := by
    have h : HasDerivAt (fun s' => c + (1 - s') • (F (u, 0, t) - c) - F (u, s', t))
        ((0 - 1 : ℝ) • (F (u, 0, t) - c) - dS F (u, s, t)) s :=
      ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const
        (F (u, 0, t) - c)).const_add c).sub h₁
    exact h.congr_deriv (by module)
  have h : HasDerivAt (fun s' => blend F c χ ε τ u (s', t))
      (dS F (u, s, t) + τ • (χ (s / ε) • (c - F (u, 0, t) - dS F (u, s, t)) +
        (deriv χ (s / ε) / ε) • (c + (1 - s) • (F (u, 0, t) - c) - F (u, s, t)))) s :=
    h₁.add ((h₂.smul h₃).const_smul τ)
  exact h.congr_deriv (by unfold blendS; rw [add_comm (χ (s / ε) • _)])

/-- The derivative of the blend along the line of the variable `t`. -/
theorem hasDerivAt_blend_t {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (c : E) (χ : ℝ → ℝ)
    (ε τ u s t : ℝ) :
    HasDerivAt (fun t' => blend F c χ ε τ u (s, t')) (blendT F χ ε τ u s t) t := by
  have k₁ := hasDerivAt_t hF u s t
  have k₀ := hasDerivAt_t hF u 0 t
  have h₃ : HasDerivAt (fun t' => c + (1 - s) • (F (u, 0, t') - c) - F (u, s, t'))
      ((1 - s) • dT F (u, 0, t) - dT F (u, s, t)) t := by
    have h := ((((k₀.sub_const c).const_smul (1 - s)).const_add c).sub k₁)
    exact h
  exact k₁.add ((h₃.const_smul (χ (s / ε))).const_smul τ)

/-- The blend is differentiable. -/
theorem differentiable_blend {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (c : E) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) (ε τ u : ℝ) : Differentiable ℝ (blend F c χ ε τ u) := by
  unfold blend
  fun_prop

/-- The differential of the blend, through its two partial derivatives. -/
theorem fderiv_blend {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (c : E) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) (ε τ u s t α β : ℝ) :
    fderiv ℝ (blend F c χ ε τ u) (s, t) (α, β) =
      α • blendS F c χ ε τ u s t + β • blendT F χ ε τ u s t := by
  have hd := (differentiable_blend hF c hχ ε τ u (s, t)).hasFDerivAt
  have h1 : HasDerivAt (fun s' : ℝ => ((s', t) : ℝ × ℝ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have h2 : HasDerivAt (fun t' : ℝ => ((s, t') : ℝ × ℝ)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have d1 := hd.comp_hasDerivAt s h1
  have d2 := hd.comp_hasDerivAt t h2
  have e1 : fderiv ℝ (blend F c χ ε τ u) (s, t) (1, 0) = blendS F c χ ε τ u s t :=
    d1.unique (hasDerivAt_blend_s hF c hχ ε τ u s t)
  have e2 : fderiv ℝ (blend F c χ ε τ u) (s, t) (0, 1) = blendT F χ ε τ u s t :=
    d2.unique (hasDerivAt_blend_t hF c χ ε τ u s t)
  have e3 : ((α, β) : ℝ × ℝ) = α • ((1, 0) : ℝ × ℝ) + β • ((0, 1) : ℝ × ℝ) := by simp
  rw [e3, map_add, map_smul, map_smul, e1, e2]

/-! ### Constants -/

/-- The box of the parameters `(u, s, t)`. -/
def box : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)

/-- The box of the parameters is compact. -/
theorem isCompact_box : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The box of the parameters is convex. -/
theorem convex_box : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- The normal field of the end analysis. -/
noncomputable def endNormal (F : ℝ × ℝ × ℝ → E) (c : E) (x : ℝ × ℝ × ℝ) : E :=
  coneNormal (dT F x) (dS F x) (c - F x)

/-- The normal field is continuous. -/
theorem continuous_endNormal {F : ℝ × ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (c : E) :
    Continuous (endNormal F c) := by
  have h0 : Continuous F := hF.continuous
  have h1 : Continuous (dS F) := (contDiff_dS hF).continuous
  have h2 : Continuous (dT F) := (contDiff_dT hF).continuous
  unfold endNormal coneNormal perpTo
  fun_prop

/-- The constants of the end analysis. -/
structure EndBounds (F : ℝ × ℝ × ℝ → E) (c : E) (L M c₀ : ℝ) : Prop where
  /-- The Lipschitz constant is at least one. -/
  one_le_L : 1 ≤ L
  /-- The bound is at least one. -/
  one_le_M : 1 ≤ M
  /-- The lower bound is positive. -/
  pos : 0 < c₀
  /-- The map is Lipschitz on the box. -/
  lipF : ∀ x ∈ box, ∀ y ∈ box, ‖F x - F y‖ ≤ L * ‖x - y‖
  /-- Its partial derivative along `s` is Lipschitz on the box. -/
  lipS : ∀ x ∈ box, ∀ y ∈ box, ‖dS F x - dS F y‖ ≤ L * ‖x - y‖
  /-- Its partial derivative along `t` is Lipschitz on the box. -/
  lipT : ∀ x ∈ box, ∀ y ∈ box, ‖dT F x - dT F y‖ ≤ L * ‖x - y‖
  /-- The direction to the apex is bounded on the box. -/
  bdW : ∀ x ∈ box, ‖c - F x‖ ≤ M
  /-- The partial derivative along `s` is bounded on the box. -/
  bdS : ∀ x ∈ box, ‖dS F x‖ ≤ M
  /-- The partial derivative along `t` is bounded on the box. -/
  bdT : ∀ x ∈ box, ‖dT F x‖ ≤ M
  /-- The normal field is bounded on the box. -/
  bdN : ∀ x ∈ box, ‖endNormal F c x‖ ≤ M
  /-- Along the end, the normal field is uniformly positive on the inward velocity. -/
  posS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    c₀ ≤ ⟪endNormal F c (u, 0, t), dS F (u, 0, t)⟫
  /-- Along the end, the normal field is uniformly positive on the direction to the apex. -/
  posW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    c₀ ≤ ⟪endNormal F c (u, 0, t), c - F (u, 0, t)⟫
  /-- The velocity of the end arc is uniformly away from zero. -/
  posT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, c₀ ≤ ‖dT F (u, 0, t)‖ ^ 2

/-- The constants of the end analysis exist: Lipschitz constants and bounds by compactness of the
box, the positivity from the hypotheses on the end arc. -/
theorem exists_endBounds (F : ℝ × ℝ × ℝ → E) (hF : ContDiff ℝ ∞ F) (c : E)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t)))
    (hcov : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ ℓ : E →L[ℝ] ℝ,
      ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (0, 1)) = 0 ∧ ℓ (c - F (u, 0, t)) < 0 ∧
      ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (1, 0)) ≤ 0) :
    ∃ L M c₀ : ℝ, EndBounds F c L M c₀ := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hS := contDiff_dS hF
  have hT := contDiff_dT hF
  -- Lipschitz constants
  obtain ⟨K₀, hK₀⟩ := hF.contDiffOn.exists_lipschitzOnWith (s := box) (by simp) convex_box
    isCompact_box
  obtain ⟨K₁, hK₁⟩ := hS.contDiffOn.exists_lipschitzOnWith (s := box) (by simp) convex_box
    isCompact_box
  obtain ⟨K₂, hK₂⟩ := hT.contDiffOn.exists_lipschitzOnWith (s := box) (by simp) convex_box
    isCompact_box
  -- bounds
  obtain ⟨C₀, hC₀⟩ := isCompact_box.exists_bound_of_continuousOn
    (f := fun x => c - F x) (continuous_const.sub hF.continuous).continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_box.exists_bound_of_continuousOn hS.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_box.exists_bound_of_continuousOn hT.continuous.continuousOn
  obtain ⟨C₃, hC₃⟩ := isCompact_box.exists_bound_of_continuousOn
    (continuous_endNormal hF c).continuousOn
  -- positivity
  have hslice : ∀ u t α β, fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (α, β) =
      α • dS F (u, 0, t) + β • dT F (u, 0, t) := fun u t α β => fderiv_slice hFd u 0 t α β
  have hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ α β : ℝ,
      α • dS F (u, 0, t) + β • dT F (u, 0, t) = 0 → α = 0 ∧ β = 0 := by
    intro u hu t ht α β h
    have h1 : fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (α, β) =
        fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (0, 0) := by
      rw [hslice, h, hslice, zero_smul, zero_smul, add_zero]
    have h2 := himm u hu t ht h1
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < ⟪endNormal F c (u, 0, t), dS F (u, 0, t)⟫ ∧
      0 < ⟪endNormal F c (u, 0, t), c - F (u, 0, t)⟫ ∧ 0 < ‖dT F (u, 0, t)‖ ^ 2 := by
    intro u hu t ht
    obtain ⟨ℓ, h1, h2, h3⟩ := hcov u hu t ht
    rw [hslice, zero_smul, one_smul, zero_add] at h1
    rw [hslice, zero_smul, one_smul, add_zero] at h3
    have h4 := inner_coneNormal_pos (hind u hu t ht) ℓ h1 h2 h3
    refine ⟨h4.1, h4.2, ?_⟩
    have h5 : dT F (u, 0, t) ≠ 0 := by
      intro h0
      have := (hind u hu t ht 0 1 (by rw [zero_smul, one_smul, zero_add, h0])).2
      exact one_ne_zero this
    positivity
  let g : ℝ × ℝ → ℝ := fun p => min (min ⟪endNormal F c (p.1, 0, p.2), dS F (p.1, 0, p.2)⟫
    ⟪endNormal F c (p.1, 0, p.2), c - F (p.1, 0, p.2)⟫) (‖dT F (p.1, 0, p.2)‖ ^ 2)
  have hg : Continuous g := by
    have h0 : Continuous F := hF.continuous
    have h1 : Continuous (dS F) := hS.continuous
    have h2 : Continuous (dT F) := hT.continuous
    have h3 := continuous_endNormal hF c
    fun_prop
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⟨(0, 0), by simp⟩ hg.continuousOn
  have hg₀ : 0 < g p₀ := by
    have h := hpos p₀.1 hp₀.1 p₀.2 hp₀.2
    exact lt_min (lt_min h.1 h.2.1) h.2.2
  have hmin' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, g p₀ ≤ g (u, t) :=
    fun u hu t ht => hmin (Set.mk_mem_prod hu ht)
  refine ⟨max 1 (max K₀ (max K₁ K₂)), max 1 (max C₀ (max C₁ (max C₂ C₃))), g p₀,
    le_max_left _ _, le_max_left _ _, hg₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    refine (hK₀.norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_max_of_le_right (le_max_left _ _)
  · intro x hx y hy
    refine (hK₁.norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · intro x hx y hy
    refine (hK₂.norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · intro x hx
    exact (hC₀ x hx).trans (le_max_of_le_right (le_max_left _ _))
  · intro x hx
    exact (hC₁ x hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · intro x hx
    exact (hC₂ x hx).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  · intro x hx
    exact (hC₃ x hx).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
  · intro u hu t ht
    exact (hmin' u hu t ht).trans ((min_le_left _ _).trans (min_le_left _ _))
  · intro u hu t ht
    exact (hmin' u hu t ht).trans ((min_le_left _ _).trans (min_le_right _ _))
  · intro u hu t ht
    exact (hmin' u hu t ht).trans (min_le_right _ _)

/-- The distance of two parameters that differ in the variable `s` only. -/
theorem norm_sub_slice_s (u s t : ℝ) : ‖((u, s, t) : ℝ × ℝ × ℝ) - (u, 0, t)‖ = |s| := by
  simp [Prod.norm_def]

/-- The distance of two parameters on the end `s = 0` that differ in the variable `t` only. -/
theorem norm_sub_slice_t (u t t₀ : ℝ) :
    ‖((u, 0, t) : ℝ × ℝ × ℝ) - (u, 0, t₀)‖ = |t - t₀| := by
  simp [Prod.norm_def]

/-- The parameters of the box. -/
theorem mem_box {u s t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : ((u, s, t) : ℝ × ℝ × ℝ) ∈ box :=
  Set.mk_mem_prod hu (Set.mk_mem_prod hs ht)

/-- The end `s = 0` belongs to the unit interval. -/
theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- The first order expansion of `F` at the end `s = 0`. -/
theorem EndBounds.taylor {F : ℝ × ℝ × ℝ → E} {c : E} {L M c₀ : ℝ} (hB : EndBounds F c L M c₀)
    (hFd : Differentiable ℝ F) {u s t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖F (u, s, t) - F (u, 0, t) - s • dS F (u, 0, t)‖ ≤ L * s ^ 2 := by
  have hL : 0 ≤ L := zero_le_one.trans hB.one_le_L
  have hder : ∀ x ∈ Icc (0 : ℝ) s, HasDerivWithinAt
      (fun s' => F (u, s', t) - s' • dS F (u, 0, t)) (dS F (u, x, t) - dS F (u, 0, t))
      (Icc (0 : ℝ) s) x := by
    intro x _
    have h := (hasDerivAt_s hFd u x t).sub ((hasDerivAt_id x).smul_const (dS F (u, 0, t)))
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have hbd : ∀ x ∈ Icc (0 : ℝ) s, ‖dS F (u, x, t) - dS F (u, 0, t)‖ ≤ L * s := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hs.2⟩
    have h := hB.lipS _ (mem_box hu hx' ht) _ (mem_box hu zero_mem_Icc ht)
    rw [norm_sub_slice_s, abs_of_nonneg hx.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx.2 hL)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc 0 s)
    (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1, zero_smul, sub_zero] at h
  have e : F (u, s, t) - F (u, 0, t) - s • dS F (u, 0, t) =
      F (u, s, t) - s • dS F (u, 0, t) - F (u, 0, t) := by abel
  rw [e]
  exact h.trans (le_of_eq (by ring))

/-- The estimates of the partial derivatives of the blend at the point `(s, t)`, tested against
the normal and the velocity of the end arc at the base point `t₀`. -/
theorem EndBounds.key {F : ℝ × ℝ × ℝ → E} {c : E} {L M c₀ : ℝ} (hB : EndBounds F c L M c₀)
    (hFd : Differentiable ℝ F) {χ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hχ : Differentiable ℝ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hanti : Antitone χ)
    (hslow : ∀ x, -δ ≤ deriv (fun y => y * χ y) x) {ε : ℝ} (hε : 0 < ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    c₀ - 2 * M * L * |t - t₀| - 2 * δ * M ^ 2 - 3 * M * L * s ≤
        ⟪endNormal F c (u, 0, t₀), blendS F c χ ε τ u s t⟫ ∧
      |⟪endNormal F c (u, 0, t₀), blendT F χ ε τ u s t⟫| ≤
        M * L * |t - t₀| + M * (L + M) * s ∧
      c₀ - M * L * |t - t₀| - M * (L + M) * s ≤ ⟪dT F (u, 0, t₀), blendT F χ ε τ u s t⟫ ∧
      |⟪dT F (u, 0, t₀), blendS F c χ ε τ u s t⟫| ≤ M * (3 * M + 3 * L) := by
  have hL : 0 ≤ L := zero_le_one.trans hB.one_le_L
  have hb0 := mem_box hu zero_mem_Icc ht₀
  have hbt := mem_box hu zero_mem_Icc ht
  have hbs := mem_box hu hs ht
  obtain ⟨p1, p2, p3, p4⟩ := profile_bounds hχ h01 hanti hslow (div_nonneg hs.1 hε.le)
  have hlam : -δ ≤ τ * (χ (s / ε) + s / ε * deriv χ (s / ε)) ∧
      τ * (χ (s / ε) + s / ε * deriv χ (s / ε)) ≤ 1 := by
    constructor
    · rcases le_total 0 (χ (s / ε) + s / ε * deriv χ (s / ε)) with h | h
      · exact (neg_nonpos.2 hδ.1).trans (mul_nonneg hτ.1 h)
      · have h1 : χ (s / ε) + s / ε * deriv χ (s / ε) ≤
            τ * (χ (s / ε) + s / ε * deriv χ (s / ε)) := by
          nlinarith [hτ.2]
        exact p3.trans h1
    · rcases le_total 0 (χ (s / ε) + s / ε * deriv χ (s / ε)) with h | h
      · exact (mul_le_one₀ hτ.2 h p4)
      · exact (mul_nonpos_of_nonneg_of_nonpos hτ.1 h).trans zero_le_one
  have hv : ‖dS F (u, 0, t) - dS F (u, 0, t₀)‖ ≤ L * |t - t₀| := by
    have h := hB.lipS _ hbt _ hb0
    rwa [norm_sub_slice_t] at h
  have hw : ‖c - F (u, 0, t) - (c - F (u, 0, t₀))‖ ≤ L * |t - t₀| := by
    have h := hB.lipF _ hb0 _ hbt
    rw [norm_sub_slice_t, abs_sub_comm] at h
    have e : c - F (u, 0, t) - (c - F (u, 0, t₀)) = F (u, 0, t₀) - F (u, 0, t) := by abel
    rwa [e]
  have he : ‖dT F (u, 0, t) - dT F (u, 0, t₀)‖ ≤ L * |t - t₀| := by
    have h := hB.lipT _ hbt _ hb0
    rwa [norm_sub_slice_t] at h
  have hBs : ‖blendS F c χ ε τ u s t - (dS F (u, 0, t) +
      (τ * (χ (s / ε) + s / ε * deriv χ (s / ε))) • (c - F (u, 0, t) - dS F (u, 0, t)))‖ ≤
      3 * L * s := by
    refine blend_s_estimate hτ (h01 _) hε hs.1 hL p1 p2 hδ.2 ?_ ?_
    · have h := hB.lipS _ hbs _ hbt
      rwa [norm_sub_slice_s, abs_of_nonneg hs.1] at h
    · have h := hB.taylor hFd hu hs ht
      have e : c + (1 - s) • (F (u, 0, t) - c) - F (u, s, t) -
          s • (c - F (u, 0, t) - dS F (u, 0, t)) =
          -(F (u, s, t) - F (u, 0, t) - s • dS F (u, 0, t)) := by
        module
      rw [e, norm_neg]
      exact h
  have hBt : ‖blendT F χ ε τ u s t - dT F (u, 0, t)‖ ≤ (L + M) * s := by
    refine blend_t_estimate hτ (h01 _) hs.1 ?_ (hB.bdT _ hbt)
    have h := hB.lipT _ hbs _ hbt
    rwa [norm_sub_slice_s, abs_of_nonneg hs.1] at h
  exact blend_pointwise (inner_coneNormal_self _ _ _) (hB.posS u hu t₀ ht₀)
    (hB.posW u hu t₀ ht₀) (hB.bdN _ hb0) (hB.bdT _ hb0) (hB.posT u hu t₀ ht₀) hv hw he
    (hB.bdS _ hbt) (hB.bdW _ hbt) hlam hδ hs (abs_nonneg _) hL hBs hBt

/-- The distance of the blend to the end arc. -/
theorem EndBounds.norm_blend_sub_le {F : ℝ × ℝ × ℝ → E} {c : E} {L M c₀ : ℝ}
    (hB : EndBounds F c L M c₀) {χ : ℝ → ℝ} (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (ε : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖blend F c χ ε τ u (s, t) - F (u, 0, t)‖ ≤ (2 * L + M) * s := by
  have hbt := mem_box hu zero_mem_Icc ht
  have hbs := mem_box hu hs ht
  have h1 : ‖F (u, s, t) - F (u, 0, t)‖ ≤ L * s := by
    have h := hB.lipF _ hbs _ hbt
    rwa [norm_sub_slice_s, abs_of_nonneg hs.1] at h
  have h2 : ‖c - F (u, 0, t)‖ ≤ M := hB.bdW _ hbt
  have hτχ : 0 ≤ τ * χ (s / ε) ∧ τ * χ (s / ε) ≤ 1 :=
    ⟨mul_nonneg hτ.1 (h01 _).1, mul_le_one₀ hτ.2 (h01 _).1 (h01 _).2⟩
  have e : blend F c χ ε τ u (s, t) - F (u, 0, t) =
      (1 - τ * χ (s / ε)) • (F (u, s, t) - F (u, 0, t)) +
        (τ * χ (s / ε) * s) • (c - F (u, 0, t)) := by
    unfold blend
    module
  rw [e]
  have hA : ‖(1 - τ * χ (s / ε)) • (F (u, s, t) - F (u, 0, t))‖ ≤ L * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτχ.2])]
    calc (1 - τ * χ (s / ε)) * ‖F (u, s, t) - F (u, 0, t)‖
        ≤ 1 * ‖F (u, s, t) - F (u, 0, t)‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hτχ.1]) (norm_nonneg _)
      _ ≤ L * s := by rw [one_mul]; exact h1
  have hB' : ‖(τ * χ (s / ε) * s) • (c - F (u, 0, t))‖ ≤ M * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτχ.1 hs.1)]
    have hM : 0 ≤ M := (norm_nonneg _).trans h2
    calc τ * χ (s / ε) * s * ‖c - F (u, 0, t)‖ ≤ 1 * s * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right hτχ.2 hs.1) h2 (norm_nonneg _)
            (by linarith [hs.1])
      _ = M * s := by ring
  calc ‖(1 - τ * χ (s / ε)) • (F (u, s, t) - F (u, 0, t)) +
        (τ * χ (s / ε) * s) • (c - F (u, 0, t))‖
      ≤ ‖(1 - τ * χ (s / ε)) • (F (u, s, t) - F (u, 0, t))‖ +
        ‖(τ * χ (s / ε) * s) • (c - F (u, 0, t))‖ := norm_add_le _ _
    _ ≤ L * s + M * s := add_le_add hA hB'
    _ ≤ (2 * L + M) * s := by
      have hL : 0 ≤ L := zero_le_one.trans hB.one_le_L
      nlinarith [mul_nonneg hL hs.1]

omit [InnerProductSpace ℝ E] in
/-- Points of the end arc whose parameters are not close are not close, uniformly in the time. -/
theorem exists_arc_separation {F : ℝ × ℝ × ℝ → E} (hF : Continuous F)
    (harc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      F (u, 0, t) = F (u, 0, t') → t = t') {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η ≤ |t - t'| → d ≤ ‖F (u, 0, t) - F (u, 0, t')‖ := by
  let K : Set (ℝ × ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩
    {p | η ≤ |p.2.1 - p.2.2|}
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const (by fun_prop))
  let g : ℝ × ℝ × ℝ → ℝ := fun p => ‖F (p.1, 0, p.2.1) - F (p.1, 0, p.2.2)‖
  have hg : Continuous g := by fun_prop
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨1, zero_lt_one, fun u hu t ht t' ht' h => ?_⟩
    have hmem : ((u, t, t') : ℝ × ℝ × ℝ) ∈ K := ⟨Set.mk_mem_prod hu (Set.mk_mem_prod ht ht'), h⟩
    rw [hKe] at hmem
    exact hmem.elim
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKn hg.continuousOn
    refine ⟨g p₀, ?_, fun u hu t ht t' ht' h => ?_⟩
    · refine norm_pos_iff.2 (sub_ne_zero.2 fun heq => ?_)
      have h1 := harc p₀.1 hp₀.1.1 p₀.2.1 hp₀.1.2.1 p₀.2.2 hp₀.1.2.2 heq
      have h2 : η ≤ |p₀.2.1 - p₀.2.2| := hp₀.2
      rw [h1, sub_self, abs_zero] at h2
      exact absurd h2 (not_le.2 hη)
    · exact hmin (show ((u, t, t') : ℝ × ℝ × ℝ) ∈ K from
        ⟨Set.mk_mem_prod hu (Set.mk_mem_prod ht ht'), h⟩)

end EndBlendLocal

open EndBlendLocal in
/-- **The blend near one end, local analysis.**  `F (u, s, t)` is a smooth family of
maps of the `(s, t)`-plane, `u ∈ [0, 1]` the time; along the end `s = 0`, for `t ∈ [-1, 1]`,
the end arc `t ↦ F (u, 0, t)` is injective, the differential of `F (u, ·)` is injective, and
some covector vanishes on the velocity of the end arc, is negative on the direction from the
end arc to the point `c` and nonpositive on the inward velocity.  Then there are `δ > 0`,
`S₁ > 0` and `C` such that for every smooth nonincreasing `χ` with values in `[0, 1]` for which
`x χ(x)` never decreases faster than at the rate `δ`, every `ε > 0`, every stage `τ ∈ [0, 1]` and
every time `u ∈ [0, 1]` the blend of `F (u, ·)` with the cone over its end arc with apex `c`
is an immersion at the points of `[0, S₁] × [-1, 1]`, is injective on `[0, S₁] × [-1, 1]`, and
stays at a distance at most `C s` from the point `F (u, 0, t)` of the end arc. -/
theorem exists_endBlend_local (F : ℝ × ℝ × ℝ → E) (hF : ContDiff ℝ ∞ F) (c : E)
    (harc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      F (u, 0, t) = F (u, 0, t') → t = t')
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t)))
    (hcov : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ ℓ : E →L[ℝ] ℝ,
      ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (0, 1)) = 0 ∧ ℓ (c - F (u, 0, t)) < 0 ∧
      ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (1, 0)) ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S₁ : ℝ, 0 < S₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → Antitone χ →
        (∀ x, -δ ≤ deriv (fun y => y * χ y) x) →
        ∀ ε : ℝ, 0 < ε → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
          (∀ s ∈ Icc (0 : ℝ) S₁, ∀ t ∈ Icc (-1 : ℝ) 1,
            Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => F (u, q) +
              τ • (χ (q.1 / ε) • (c + (1 - q.1) • (F (u, 0, q.2) - c) - F (u, q)))) (s, t))) ∧
          (∀ s ∈ Icc (0 : ℝ) S₁, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) S₁,
            ∀ t' ∈ Icc (-1 : ℝ) 1,
            F (u, s, t) + τ • (χ (s / ε) • (c + (1 - s) • (F (u, 0, t) - c) - F (u, s, t))) =
              F (u, s', t') +
                τ • (χ (s' / ε) • (c + (1 - s') • (F (u, 0, t') - c) - F (u, s', t'))) →
            s = s' ∧ t = t') ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            ‖F (u, s, t) + τ • (χ (s / ε) • (c + (1 - s) • (F (u, 0, t) - c) - F (u, s, t))) -
              F (u, 0, t)‖ ≤ C * s := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  obtain ⟨L, M, c₀, hB⟩ := exists_endBounds F hF c himm hcov
  have hL := hB.one_le_L
  have hM := hB.one_le_M
  have hc₀ := hB.pos
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = M * (3 * M + 3 * L) := ⟨_, rfl⟩
  have hK₂0 : 0 < K₂ := by rw [hK₂]; positivity
  -- the rate
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (c₀ / (12 * M ^ 2)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδM : 2 * δ * M ^ 2 ≤ c₀ / 6 := by
    have h : δ ≤ c₀ / (12 * M ^ 2) := by rw [hδ]; exact min_le_right _ _
    have h2 : δ * (12 * M ^ 2) ≤ c₀ := (le_div_iff₀ (by positivity)).1 h
    linarith
  -- the width of the near zone
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : ℝ, η₁ = min (c₀ / (12 * M * L)) (c₀ ^ 2 / (16 * M * L * K₂)) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η₁ := by rw [hη₁]; exact lt_min (by positivity) (by positivity)
  have hη_a : 2 * M * L * η₁ ≤ c₀ / 6 := by
    have h : η₁ ≤ c₀ / (12 * M * L) := by rw [hη₁]; exact min_le_left _ _
    have h2 : η₁ * (12 * M * L) ≤ c₀ := (le_div_iff₀ (by positivity)).1 h
    linarith
  have hη_c : M * L * η₁ * K₂ ≤ c₀ ^ 2 / 16 := by
    have h : η₁ ≤ c₀ ^ 2 / (16 * M * L * K₂) := by rw [hη₁]; exact min_le_right _ _
    have h2 : η₁ * (16 * M * L * K₂) ≤ c₀ ^ 2 := (le_div_iff₀ (by positivity)).1 h
    linarith
  obtain ⟨d₁, hd₁, hsep⟩ := exists_arc_separation hF.continuous harc hη0
  -- the distance constant and the depth
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * L + M := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = min 1 (min (c₀ / (18 * M * L)) (min (c₀ / (4 * M * (L + M)))
      (min (c₀ ^ 2 / (16 * M * (L + M) * K₂)) (d₁ / (4 * C))))) := ⟨_, rfl⟩
  have hS0 : 0 < S₁ := by
    rw [hS₁]
    exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hS1 : S₁ ≤ 1 := by rw [hS₁]; exact min_le_left _ _
  have hS_d : 3 * M * L * S₁ ≤ c₀ / 6 := by
    have h : S₁ ≤ c₀ / (18 * M * L) := by
      rw [hS₁]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : S₁ * (18 * M * L) ≤ c₀ := (le_div_iff₀ (by positivity)).1 h
    linarith
  have hS_e : M * (L + M) * S₁ ≤ c₀ / 4 := by
    have h : S₁ ≤ c₀ / (4 * M * (L + M)) := by
      rw [hS₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : S₁ * (4 * M * (L + M)) ≤ c₀ := (le_div_iff₀ (by positivity)).1 h
    linarith
  have hS_f : M * (L + M) * S₁ * K₂ ≤ c₀ ^ 2 / 16 := by
    have h : S₁ ≤ c₀ ^ 2 / (16 * M * (L + M) * K₂) := by
      rw [hS₁]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : S₁ * (16 * M * (L + M) * K₂) ≤ c₀ ^ 2 := (le_div_iff₀ (by positivity)).1 h
    linarith
  have hS_g : 2 * C * S₁ ≤ d₁ / 2 := by
    have h : S₁ ≤ d₁ / (4 * C) := by
      rw [hS₁]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : S₁ * (4 * C) ≤ d₁ := (le_div_iff₀ (by positivity)).1 h
    linarith
  refine ⟨δ, hδ0, S₁, hS0, C, hC0, ?_⟩
  intro χ hχ h01 hanti hslow ε hε τ hτ u hu
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  -- a homogeneous system for the two partial derivatives has only the zero solution
  have sys : ∀ t₀ ∈ Icc (-1 : ℝ) 1, ∀ s₁ ∈ Icc (0 : ℝ) S₁, ∀ t₁ ∈ Icc (-1 : ℝ) 1,
      |t₁ - t₀| ≤ η₁ → ∀ s₂ ∈ Icc (0 : ℝ) S₁, ∀ t₂ ∈ Icc (-1 : ℝ) 1, |t₂ - t₀| ≤ η₁ →
      ∀ α β : ℝ,
      ⟪endNormal F c (u, 0, t₀),
        α • blendS F c χ ε τ u s₁ t₁ + β • blendT F χ ε τ u s₁ t₁⟫ = 0 →
      ⟪dT F (u, 0, t₀), α • blendS F c χ ε τ u s₂ t₂ + β • blendT F χ ε τ u s₂ t₂⟫ = 0 →
      α = 0 ∧ β = 0 := by
    intro t₀ ht₀ s₁ hs₁ t₁ ht₁ hd₁' s₂ hs₂ t₂ ht₂ hd₂' α β h1 h2
    have hs₁' : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1, hs₁.2.trans hS1⟩
    have hs₂' : s₂ ∈ Icc (0 : ℝ) 1 := ⟨hs₂.1, hs₂.2.trans hS1⟩
    obtain ⟨a1, a2, -, -⟩ :=
      hB.key hFd ⟨hδ0.le, hδ1⟩ hχd h01 hanti hslow hε hτ hu ht₀ hs₁' ht₁
    obtain ⟨-, -, b3, b4⟩ :=
      hB.key hFd ⟨hδ0.le, hδ1⟩ hχd h01 hanti hslow hε hτ hu ht₀ hs₂' ht₂
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1 h2
    have hML : 0 ≤ M * L := by positivity
    have hMLM : 0 ≤ M * (L + M) := by positivity
    rw [← hK₂] at b4
    refine eq_zero_of_dominant_system (c₁ := c₀ / 2) (c₂ := c₀ / 2)
      (K₁ := M * L * η₁ + M * (L + M) * S₁) (K₂ := K₂) h1 h2 ?_ ?_ ?_ b4 (by positivity)
      (by positivity) ?_
    · have e1 : 2 * M * L * |t₁ - t₀| ≤ 2 * M * L * η₁ :=
        mul_le_mul_of_nonneg_left hd₁' (by positivity)
      have e2 : 3 * M * L * s₁ ≤ 3 * M * L * S₁ :=
        mul_le_mul_of_nonneg_left hs₁.2 (by positivity)
      linarith
    · have e1 : M * L * |t₁ - t₀| ≤ M * L * η₁ := mul_le_mul_of_nonneg_left hd₁' hML
      have e2 : M * (L + M) * s₁ ≤ M * (L + M) * S₁ := mul_le_mul_of_nonneg_left hs₁.2 hMLM
      linarith
    · have e1 : M * L * |t₂ - t₀| ≤ M * L * η₁ := mul_le_mul_of_nonneg_left hd₂' hML
      have e2 : M * (L + M) * s₂ ≤ M * (L + M) * S₁ := mul_le_mul_of_nonneg_left hs₂.2 hMLM
      linarith
    · have e1 : (M * L * η₁ + M * (L + M) * S₁) * K₂ =
          M * L * η₁ * K₂ + M * (L + M) * S₁ * K₂ := by ring
      have e2 : 0 < c₀ ^ 2 := by positivity
      rw [e1]
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- immersion
    intro s hs t ht
    change Function.Injective (fderiv ℝ (blend F c χ ε τ u) (s, t))
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨α, β⟩ := a
    rw [fderiv_blend hFd c hχd] at ha
    have h0 : |t - t| ≤ η₁ := by rw [sub_self, abs_zero]; exact hη0.le
    have h := sys t ht s hs t ht h0 s hs t ht h0 α β (by rw [ha, inner_zero_right])
      (by rw [ha, inner_zero_right])
    rw [h.1, h.2]
    rfl
  · -- injectivity
    intro s hs t ht s' hs' t' ht' heq
    change blend F c χ ε τ u (s, t) = blend F c χ ε τ u (s', t') at heq
    rcases le_or_gt |t' - t| η₁ with hnear | hfar
    · have hBγ : ∀ r : ℝ, HasDerivAt
          (fun r : ℝ => blend F c χ ε τ u (s + r * (s' - s), t + r * (t' - t)))
          ((s' - s) • blendS F c χ ε τ u (s + r * (s' - s)) (t + r * (t' - t)) +
            (t' - t) • blendT F χ ε τ u (s + r * (s' - s)) (t + r * (t' - t))) r := by
        intro r
        have h1 : HasDerivAt (fun r : ℝ => s + r * (s' - s)) (s' - s) r := by
          have h := ((hasDerivAt_id r).mul_const (s' - s)).const_add s
          rw [one_mul] at h
          exact h
        have h2 : HasDerivAt (fun r : ℝ => t + r * (t' - t)) (t' - t) r := by
          have h := ((hasDerivAt_id r).mul_const (t' - t)).const_add t
          rw [one_mul] at h
          exact h
        have h := (differentiable_blend hFd c hχd ε τ u
          (s + r * (s' - s), t + r * (t' - t))).hasFDerivAt.comp_hasDerivAt r (h1.prodMk h2)
        exact h.congr_deriv (fderiv_blend hFd c hχd ε τ u _ _ _ _)
      have rolle : ∀ y : E, ∃ r ∈ Ioo (0 : ℝ) 1,
          ⟪y, (s' - s) • blendS F c χ ε τ u (s + r * (s' - s)) (t + r * (t' - t)) +
            (t' - t) • blendT F χ ε τ u (s + r * (s' - s)) (t + r * (t' - t))⟫ = 0 := by
        intro y
        have hd : ∀ r : ℝ, HasDerivAt
            (fun r : ℝ => ⟪y, blend F c χ ε τ u (s + r * (s' - s), t + r * (t' - t))⟫)
            ⟪y, (s' - s) • blendS F c χ ε τ u (s + r * (s' - s)) (t + r * (t' - t)) +
              (t' - t) • blendT F χ ε τ u (s + r * (s' - s)) (t + r * (t' - t))⟫ r :=
          fun r => (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt r (hBγ r)
        have hends : ⟪y, blend F c χ ε τ u (s + 0 * (s' - s), t + 0 * (t' - t))⟫ =
            ⟪y, blend F c χ ε τ u (s + 1 * (s' - s), t + 1 * (t' - t))⟫ := by
          rw [zero_mul, zero_mul, add_zero, add_zero, one_mul, one_mul, add_sub_cancel,
            add_sub_cancel, heq]
        exact exists_hasDerivAt_eq_zero zero_lt_one
          (fun r _ => (hd r).continuousAt.continuousWithinAt) hends (fun r _ => hd r)
      have hmem : ∀ r ∈ Ioo (0 : ℝ) 1, s + r * (s' - s) ∈ Icc (0 : ℝ) S₁ ∧
          t + r * (t' - t) ∈ Icc (-1 : ℝ) 1 ∧ |t + r * (t' - t) - t| ≤ η₁ := by
        intro r hr
        refine ⟨(convex_Icc (0 : ℝ) S₁).add_smul_sub_mem hs hs' ⟨hr.1.le, hr.2.le⟩,
          (convex_Icc (-1 : ℝ) 1).add_smul_sub_mem ht ht' ⟨hr.1.le, hr.2.le⟩, ?_⟩
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hr.1]
        calc r * |t' - t| ≤ 1 * |t' - t| := mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg _)
          _ ≤ η₁ := by rw [one_mul]; exact hnear
      obtain ⟨r₁, hr₁, e₁⟩ := rolle (endNormal F c (u, 0, t))
      obtain ⟨r₂, hr₂, e₂⟩ := rolle (dT F (u, 0, t))
      obtain ⟨m1, m2, m3⟩ := hmem r₁ hr₁
      obtain ⟨m1', m2', m3'⟩ := hmem r₂ hr₂
      have h := sys t ht _ m1 _ m2 m3 _ m1' _ m2' m3' (s' - s) (t' - t) e₁ e₂
      exact ⟨(sub_eq_zero.1 h.1).symm, (sub_eq_zero.1 h.2).symm⟩
    · exfalso
      have h1 := hB.norm_blend_sub_le h01 ε hτ hu ⟨hs.1, hs.2.trans hS1⟩ ht
      have h2 := hB.norm_blend_sub_le h01 ε hτ hu ⟨hs'.1, hs'.2.trans hS1⟩ ht'
      have h3 := hsep u hu t ht t' ht' (by rw [abs_sub_comm]; exact hfar.le)
      rw [← hC] at h1 h2
      have h4 : ‖F (u, 0, t) - F (u, 0, t')‖ ≤ C * s' + C * s := by
        have e : F (u, 0, t) - F (u, 0, t') = (blend F c χ ε τ u (s', t') - F (u, 0, t')) -
            (blend F c χ ε τ u (s, t) - F (u, 0, t)) := by
          rw [heq]
          abel
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add h2 h1)
      have h5 : C * s' + C * s ≤ 2 * C * S₁ := by
        have e1 : C * s ≤ C * S₁ := mul_le_mul_of_nonneg_left hs.2 hC0.le
        have e2 : C * s' ≤ C * S₁ := mul_le_mul_of_nonneg_left hs'.2 hC0.le
        linarith
      linarith
  · -- distance to the end arc
    intro s hs t ht
    have h := hB.norm_blend_sub_le h01 ε hτ hu hs ht
    rw [← hC] at h
    exact h

end RelKauffmanCylinder

end Skein

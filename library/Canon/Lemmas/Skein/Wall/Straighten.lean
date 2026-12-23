/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straightening of the trace of a band on a wall

In `ℝ³`, with the coordinate `q 0` across a wall, `q 1` along the wall and `q 2` the height, let
a band `β` cross the wall `q 0 = 0` transversally along its core at the parameter `(s₀, 0)`.
Near that parameter the points of the band which lie on the wall form a curve, the trace
`t ↦ β (τ t, t)`.  This file moves the trace into the vertical line through the crossing point
`x = β (s₀, 0)`, upwards, by a smooth family of diffeomorphisms of `ℝ³` which starts at the
identity, is supported in a small ball about `x`, fixes `x` and preserves the coordinate across
the wall.

The family is a twist followed by a shear.  The twist is the rotation about the axis through `x`
across the wall, by an angle which is cut off radially; it makes the trace vertical and upward
to first order at `x`.  The height is then a coordinate on the twisted trace near `x`, and the
shear moves the points of the wall along the wall, by the function of the height whose graph the
twisted trace is, cut off so that its values and its slope are small.

## Main definitions

* `Skein.KRel.wallTwist`: the twist, cut off radially.
* `Skein.KRel.wallShear`: the displacement of the shear.

## Main results

* `Skein.KRel.exists_contDiff_lipschitzWith_eventuallyEq`: a smooth function on the line which
  vanishes to first order at a point agrees near it with a smooth function with small values
  and small Lipschitz constant.
* `Skein.KRel.exists_wallStraightening`: the straightening of the trace of a band on the wall.
-/

open scoped ContDiff Topology NNReal Manifold
open Set Function

noncomputable section

namespace Skein.KRel

/-- The radial cut-off about the point `x`: `1` where `‖q - x‖ ^ 2 ≤ ρ` and `0` where
`2 * ρ ≤ ‖q - x‖ ^ 2`. -/
def radialCutoff (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (2 - ‖q - x‖ ^ 2 / ρ)

/-- The radial cut-off is smooth. -/
theorem contDiff_radialCutoff (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    ContDiff ℝ ∞ (radialCutoff x ρ) := by
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ‖q - x‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (h1.div_const ρ))

/-- The radial cut-off is `1` near the centre. -/
theorem radialCutoff_of_sq_le {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : ‖q - x‖ ^ 2 ≤ ρ) :
    radialCutoff x ρ q = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : ‖q - x‖ ^ 2 / ρ ≤ 1 := (div_le_one hρ).2 h
    linarith)

/-- The radial cut-off vanishes far from the centre. -/
theorem radialCutoff_of_le_sq {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : 2 * ρ ≤ ‖q - x‖ ^ 2) :
    radialCutoff x ρ q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ ‖q - x‖ ^ 2 / ρ := (le_div_iff₀ hρ).2 h
    linarith)

/-- The radial cut-off is nonnegative. -/
theorem radialCutoff_nonneg (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ radialCutoff x ρ q :=
  Real.smoothTransition.nonneg _

/-- The radial cut-off is at most `1`. -/
theorem radialCutoff_le_one (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    radialCutoff x ρ q ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The rotation by the angle `φ` about the axis through `x` in the direction of the coordinate
`0`. -/
def axisTwist (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, x 1 + (Real.cos φ * (q 1 - x 1) - Real.sin φ * (q 2 - x 2)),
    x 2 + (Real.sin φ * (q 1 - x 1) + Real.cos φ * (q 2 - x 2))]

/-- The rotation about the axis preserves the coordinate `0`. -/
@[simp]
theorem axisTwist_apply_zero (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisTwist x φ q 0 = q 0 := rfl

/-- The coordinate `1` of a rotated point. -/
@[simp]
theorem axisTwist_apply_one (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisTwist x φ q 1 = x 1 + (Real.cos φ * (q 1 - x 1) - Real.sin φ * (q 2 - x 2)) := rfl

/-- The coordinate `2` of a rotated point. -/
@[simp]
theorem axisTwist_apply_two (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisTwist x φ q 2 = x 2 + (Real.sin φ * (q 1 - x 1) + Real.cos φ * (q 2 - x 2)) := rfl

/-- The rotation by the angle `0` is the identity. -/
theorem axisTwist_zero (x q : EuclideanSpace ℝ (Fin 3)) : axisTwist x 0 q = q := by
  ext i
  fin_cases i <;> simp [axisTwist]

/-- The rotations fix the point `x` of the axis. -/
theorem axisTwist_self (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) : axisTwist x φ x = x := by
  ext i
  fin_cases i <;> simp [axisTwist]

/-- The rotation by `-φ` undoes the rotation by `φ`. -/
theorem axisTwist_neg_axisTwist (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : axisTwist x (-φ) (axisTwist x φ q) = q := by
  ext i
  fin_cases i
  · rfl
  · change axisTwist x (-φ) (axisTwist x φ q) 1 = q 1
    simp only [axisTwist_apply_one, axisTwist_apply_two, Real.cos_neg, Real.sin_neg]
    linear_combination (q 1 - x 1) * Real.cos_sq_add_sin_sq φ
  · change axisTwist x (-φ) (axisTwist x φ q) 2 = q 2
    simp only [axisTwist_apply_one, axisTwist_apply_two, Real.cos_neg, Real.sin_neg]
    linear_combination (q 2 - x 2) * Real.cos_sq_add_sin_sq φ

/-- The rotations about the axis through `x` preserve the distance to `x`. -/
theorem norm_axisTwist_sub_sq (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ‖axisTwist x φ q - x‖ ^ 2 = ‖q - x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, axisTwist_apply_zero, axisTwist_apply_one, axisTwist_apply_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination ((q 1 - x 1) ^ 2 + (q 2 - x 2) ^ 2) * Real.cos_sq_add_sin_sq φ

/-- The radial cut-off about `x` is invariant under the rotations about the axis through `x`. -/
theorem radialCutoff_axisTwist (x : EuclideanSpace ℝ (Fin 3)) (ρ φ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    radialCutoff x ρ (axisTwist x φ q) = radialCutoff x ρ q := by
  rw [radialCutoff, norm_axisTwist_sub_sq, radialCutoff]


/-- The axisTwist about the axis through `x`, cut off radially: the rotation by the angle
`a * radialCutoff x ρ q`. -/
def wallTwist (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  axisTwist x (p.1 * radialCutoff x ρ p.2) p.2

/-- The twist is smooth in the angle and the point. -/
theorem contDiff_wallTwist (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    ContDiff ℝ ∞ (wallTwist x ρ) := by
  have hang : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 * radialCutoff x ρ p.2 :=
    contDiff_fst.mul ((contDiff_radialCutoff x ρ).comp contDiff_snd)
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    contDiff_euclidean.1 contDiff_snd
  have hcos := Real.contDiff_cos.comp hang
  have hsin := Real.contDiff_sin.comp hang
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact contDiff_const.add ((hcos.mul ((hc 1).sub contDiff_const)).sub
      (hsin.mul ((hc 2).sub contDiff_const)))
  · exact contDiff_const.add ((hsin.mul ((hc 1).sub contDiff_const)).add
      (hcos.mul ((hc 2).sub contDiff_const)))

/-- The twist preserves the coordinate `0`. -/
@[simp]
theorem wallTwist_apply_zero (x : EuclideanSpace ℝ (Fin 3)) (ρ a : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : wallTwist x ρ (a, q) 0 = q 0 := rfl

/-- The radial cut-off is invariant under the twist. -/
theorem radialCutoff_wallTwist (x : EuclideanSpace ℝ (Fin 3)) (ρ a : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    radialCutoff x ρ (wallTwist x ρ (a, q)) = radialCutoff x ρ q :=
  radialCutoff_axisTwist x ρ _ q

/-- The twist by `-a` undoes the twist by `a`. -/
theorem wallTwist_neg_wallTwist (x : EuclideanSpace ℝ (Fin 3)) (ρ a : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    wallTwist x ρ (-a, wallTwist x ρ (a, q)) = q := by
  change axisTwist x (-a * radialCutoff x ρ (wallTwist x ρ (a, q)))
    (axisTwist x (a * radialCutoff x ρ q) q) = q
  rw [radialCutoff_wallTwist, neg_mul, axisTwist_neg_axisTwist]

/-- The twist by `0` is the identity. -/
theorem wallTwist_zero (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    wallTwist x ρ (0, q) = q := by
  change axisTwist x (0 * radialCutoff x ρ q) q = q
  rw [zero_mul, axisTwist_zero]

/-- The twist fixes the point `x`. -/
theorem wallTwist_self (x : EuclideanSpace ℝ (Fin 3)) (ρ a : ℝ) : wallTwist x ρ (a, x) = x :=
  axisTwist_self x _

/-- The twist is the identity far from `x`. -/
theorem wallTwist_of_le_sq {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : 2 * ρ ≤ ‖q - x‖ ^ 2) : wallTwist x ρ (a, q) = q := by
  change axisTwist x (a * radialCutoff x ρ q) q = q
  rw [radialCutoff_of_le_sq hρ h, mul_zero, axisTwist_zero]

/-- Near `x` the twist is the rotation by the angle `a`. -/
theorem wallTwist_of_sq_le {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : ‖q - x‖ ^ 2 ≤ ρ) :
    wallTwist x ρ (a, q) = axisTwist x a q := by
  change axisTwist x (a * radialCutoff x ρ q) q = axisTwist x a q
  rw [radialCutoff_of_sq_le hρ h, mul_one]

/-- The displacement of the shear along the coordinate `1`, by the function `g` of the
coordinate `2`, cut off radially about `x`. -/
def wallShear (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (g : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-(Real.smoothTransition p.1 * (g (p.2 2) * radialCutoff x ρ p.2))) •
    EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- The displacement of the shear is smooth. -/
theorem contDiff_wallShear (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (wallShear x ρ g) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g (p.2 2) :=
    hg.comp (contDiff_euclidean.1 contDiff_snd 2)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => radialCutoff x ρ p.2 :=
    (contDiff_radialCutoff x ρ).comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((h3.mul (h1.mul h2)).neg).smul contDiff_const

/-- The displacement of the shear has no component across the wall. -/
theorem wallShear_apply_zero (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (g : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    wallShear x ρ g p 0 = 0 := by
  simp [wallShear]

/-- The component of the displacement of the shear along the wall. -/
theorem wallShear_apply_one (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (g : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    wallShear x ρ g p 1 = -(Real.smoothTransition p.1 * (g (p.2 2) * radialCutoff x ρ p.2)) := by
  simp [wallShear]

/-- The displacement of the shear has no vertical component. -/
theorem wallShear_apply_two (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (g : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    wallShear x ρ g p 2 = 0 := by
  simp [wallShear]

/-- The displacement of the shear vanishes at the time `0`. -/
theorem wallShear_zero (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (g : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : wallShear x ρ g (0, q) = 0 := by
  simp [wallShear, Real.smoothTransition.zero]

/-- The displacement of the shear vanishes far from `x`. -/
theorem wallShear_of_le_sq {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ → ℝ)
    (v : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (h : 2 * ρ ≤ ‖q - x‖ ^ 2) :
    wallShear x ρ g (v, q) = 0 := by
  simp [wallShear, radialCutoff_of_le_sq hρ h]

/-- The displacement of the shear vanishes at the heights at which the profile vanishes. -/
theorem wallShear_of_eq_zero (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) {g : ℝ → ℝ} (v : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : g (q 2) = 0) : wallShear x ρ g (v, q) = 0 := by
  simp [wallShear, h]

/-- The displacement of the shear has Lipschitz constant `1 / 2` when the values and the
Lipschitz constant of the profile `g` are small. -/
theorem lipschitzWith_wallShear (x : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) {g : ℝ → ℝ} {κ L : ℝ≥0}
    (hg : LipschitzWith κ g) (hgb : ∀ z, |g z| ≤ κ) (hω : LipschitzWith L (radialCutoff x ρ))
    (hκ : κ * (L + 1) ≤ 1 / 2) (v : ℝ) :
    LipschitzWith (1 / 2) fun q => wallShear x ρ g (v, q) := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  have h1 : wallShear x ρ g (v, q) - wallShear x ρ g (v, q') =
      (-(Real.smoothTransition v *
        (g (q 2) * radialCutoff x ρ q - g (q' 2) * radialCutoff x ρ q'))) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp only [wallShear, ← sub_smul]
    congr 1
    ring
  have h2 : |q 2 - q' 2| ≤ dist q q' := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (q - q') 2
  have h3 : |g (q 2) - g (q' 2)| ≤ κ * dist q q' := by
    have := hg.dist_le_mul (q 2) (q' 2)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left h2 κ.coe_nonneg)
  have h4 : |radialCutoff x ρ q - radialCutoff x ρ q'| ≤ L * dist q q' := by
    have := hω.dist_le_mul q q'
    rwa [Real.dist_eq] at this
  have h5 : |g (q 2) * radialCutoff x ρ q - g (q' 2) * radialCutoff x ρ q'| ≤
      (κ : ℝ) * (L + 1) * dist q q' := by
    have e : g (q 2) * radialCutoff x ρ q - g (q' 2) * radialCutoff x ρ q' =
        g (q 2) * (radialCutoff x ρ q - radialCutoff x ρ q') +
          (g (q 2) - g (q' 2)) * radialCutoff x ρ q' := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (radialCutoff_nonneg x ρ q')]
    have a1 : |g (q 2)| * |radialCutoff x ρ q - radialCutoff x ρ q'| ≤ κ * (L * dist q q') :=
      mul_le_mul (hgb _) h4 (abs_nonneg _) κ.coe_nonneg
    have a2 : |g (q 2) - g (q' 2)| * radialCutoff x ρ q' ≤ κ * dist q q' * 1 :=
      mul_le_mul h3 (radialCutoff_le_one x ρ q') (radialCutoff_nonneg x ρ q')
        (mul_nonneg κ.coe_nonneg dist_nonneg)
    linarith
  rw [dist_eq_norm, h1, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_nonneg (Real.smoothTransition.nonneg v)]
  have h6 : Real.smoothTransition v *
      |g (q 2) * radialCutoff x ρ q - g (q' 2) * radialCutoff x ρ q'| ≤
      1 * ((κ : ℝ) * (L + 1) * dist q q') :=
    mul_le_mul (Real.smoothTransition.le_one v) h5 (abs_nonneg _) zero_le_one
  have h7 : ((κ : ℝ) * (L + 1)) ≤ 1 / 2 := by exact_mod_cast hκ
  have h8 : (κ : ℝ) * (L + 1) * dist q q' ≤ 1 / 2 * dist q q' :=
    mul_le_mul_of_nonneg_right h7 dist_nonneg
  have h9 : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  rw [h9]
  linarith

/-- A map with a differentiable two-sided inverse has invertible derivatives. -/
theorem isInvertible_fderiv_of_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → V} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hgf : ∀ z, g (f z) = z)
    (hfg : ∀ z, f (g z) = z) (z : V) : (fderiv ℝ f z).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := fderiv ℝ g (f z)) ?_ ?_
  · have h1 : fderiv ℝ (f ∘ g) (f z) = ContinuousLinearMap.id ℝ V := by
      rw [show f ∘ g = id from funext hfg]
      exact fderiv_id
    rw [fderiv_comp (f z) (hf _) (hg _), hgf] at h1
    exact h1
  · have h1 : fderiv ℝ (g ∘ f) z = ContinuousLinearMap.id ℝ V := by
      rw [show g ∘ f = id from funext hgf]
      exact fderiv_id
    rwa [fderiv_comp z (hg _) (hf _)] at h1

/-- An angle which turns a nonzero vector `(a, b)` of the plane into the positive second
axis. -/
theorem exists_angle {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ θ : ℝ, Real.cos θ * a - Real.sin θ * b = 0 ∧ 0 < Real.sin θ * a + Real.cos θ * b := by
  have hz : (⟨b, a⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rcases h with h | h
    · exact h h2
    · exact h h1
  have hn : 0 < ‖(⟨b, a⟩ : ℂ)‖ := norm_pos_iff.2 hz
  refine ⟨Complex.arg ⟨b, a⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hz, Complex.sin_arg]
    ring
  · rw [Complex.cos_arg hz, Complex.sin_arg]
    have h3 : a / ‖(⟨b, a⟩ : ℂ)‖ * a + b / ‖(⟨b, a⟩ : ℂ)‖ * b =
        (a ^ 2 + b ^ 2) / ‖(⟨b, a⟩ : ℂ)‖ := by ring
    rw [h3]
    refine div_pos ?_ hn
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity


/-- **Cut-off of a function which vanishes to first order.**  A smooth function on the line
which vanishes to first order at `z₀` agrees near `z₀` with a smooth function whose values and
whose Lipschitz constant are as small as we please. -/
theorem exists_contDiff_lipschitzWith_eventuallyEq {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {z₀ : ℝ}
    (hk0 : k z₀ = 0) (hk1 : deriv k z₀ = 0) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z₀] k ∧ (∀ z, |g z| ≤ κ) ∧ LipschitzWith κ g := by
  -- the model cut-off: `1` on `[-1, 1]` and `0` outside `(-2, 2)`
  set ζ : ℝ → ℝ := fun u => Real.smoothTransition (2 - u ^ 2) with hζ
  have hζc : ContDiff ℝ ∞ ζ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hζ1 : ∀ u, |u| ≤ 1 → ζ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by nlinarith [abs_le.1 hu, sq_abs u, abs_nonneg u])
  have hζ0 : ∀ u, 2 ≤ |u| → ζ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, abs_nonneg u])
  have hζnn : ∀ u, 0 ≤ ζ u := fun u => Real.smoothTransition.nonneg _
  have hζle : ∀ u, ζ u ≤ 1 := fun u => Real.smoothTransition.le_one _
  have hζsupp : HasCompactSupport ζ :=
    HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun u hu => hζ0 u (by
      by_contra hcon
      exact hu (abs_le.1 (not_le.1 hcon).le))
  obtain ⟨L, hL⟩ := hζc.lipschitzWith_of_hasCompactSupport hζsupp (by simp)
  -- the derivative of `k` is small near `z₀`
  set κ' : ℝ := κ / (2 * L + 1) with hκ'
  have hden : (0 : ℝ) < 2 * L + 1 := by positivity
  have hκ'pos : 0 < κ' := div_pos (by exact_mod_cast hκ) hden
  have hκ'le : κ' ≤ κ := div_le_self κ.coe_nonneg (by linarith [L.coe_nonneg])
  have hκ'eq : (2 * L + 1) * κ' = κ := by
    rw [hκ']
    field_simp
  have hev : ∀ᶠ z in 𝓝 z₀, |deriv k z| < κ' := by
    have h2 : Filter.Tendsto (fun z => |deriv k z|) (𝓝 z₀) (𝓝 |deriv k z₀|) :=
      ((hk.continuous_deriv (by simp)).abs).continuousAt
    rw [hk1, abs_zero] at h2
    exact h2.eventually (gt_mem_nhds hκ'pos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η : ℝ := min (r / 3) (1 / 2) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη3 : 3 * η ≤ r := by
    have := min_le_left (r / 3) (1 / 2 : ℝ)
    linarith
  have hη2 : 2 * η ≤ 1 := by
    have := min_le_right (r / 3) (1 / 2 : ℝ)
    linarith
  have hdk : ∀ z, |z - z₀| ≤ 2 * η → |deriv k z| ≤ κ' := fun z hz =>
    (hball (by rw [Real.dist_eq]; linarith)).le
  -- the values of `k` are small on the ball of radius `2 * η`
  have hkb : ∀ z, |z - z₀| ≤ 2 * η → |k z| ≤ κ' * (2 * η) := by
    intro z hz
    have h1 := (convex_ball z₀ r).norm_image_sub_le_of_norm_deriv_le (f := k) (C := κ')
      (fun y _ => hk.differentiable (by simp) y) (fun y hy => (hball hy).le)
      (Metric.mem_ball_self hr)
      (show z ∈ Metric.ball z₀ r by rw [Metric.mem_ball, Real.dist_eq]; linarith)
    rw [hk0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hz hκ'pos.le)
  -- the cut-off at the scale `η`
  set c : ℝ → ℝ := fun z => ζ ((z - z₀) / η) with hc
  have hcc : ContDiff ℝ ∞ c := hζc.comp ((contDiff_id.sub contDiff_const).div_const η)
  have hc0 : ∀ z, 2 * η < |z - z₀| → c z = 0 := fun z hz => hζ0 _ (by
    rw [abs_div, abs_of_pos hηpos, le_div_iff₀ hηpos]
    exact hz.le)
  have hdc : ∀ z, |deriv c z| ≤ L / η := by
    intro z
    have h1 : HasDerivAt c (deriv ζ ((z - z₀) / η) * (1 / η)) z :=
      ((hζc.differentiable (by simp) _).hasDerivAt).comp z
        (((hasDerivAt_id z).sub_const z₀).div_const η)
    have h2 : |deriv ζ ((z - z₀) / η)| ≤ L := norm_deriv_le_of_lipschitz hL
    rw [h1.deriv, abs_mul, abs_of_pos (one_div_pos.2 hηpos), div_eq_mul_one_div (L : ℝ) η]
    exact mul_le_mul_of_nonneg_right h2 (one_div_pos.2 hηpos).le
  have hgc : ContDiff ℝ ∞ fun z => c z * k z := hcc.mul hk
  refine ⟨fun z => c z * k z, hgc, ?_, fun z => ?_, ?_⟩
  · have hop : ∀ᶠ z in 𝓝 z₀, dist z z₀ < η := Metric.ball_mem_nhds z₀ hηpos
    filter_upwards [hop] with z hz
    have h1 : c z = 1 := hζ1 _ (by
      rw [abs_div, abs_of_pos hηpos, div_le_one hηpos]
      rw [Real.dist_eq] at hz
      exact hz.le)
    rw [h1, one_mul]
  · change |c z * k z| ≤ (κ : ℝ)
    by_cases hz : |z - z₀| ≤ 2 * η
    · rw [abs_mul, abs_of_nonneg (hζnn _)]
      have h1 : |k z| ≤ κ := (hkb z hz).trans (by nlinarith)
      calc c z * |k z| ≤ 1 * κ := mul_le_mul (hζle _) h1 (abs_nonneg _) zero_le_one
        _ = κ := one_mul _
    · rw [hc0 z (not_le.1 hz), zero_mul, abs_zero]
      exact κ.coe_nonneg
  · refine lipschitzWith_of_nnnorm_deriv_le (hgc.differentiable (by simp)) fun z => ?_
    have hgoal : |deriv (fun z => c z * k z) z| ≤ κ := by
      by_cases hz : |z - z₀| ≤ 2 * η
      · have h1 : HasDerivAt (fun z => c z * k z) (deriv c z * k z + c z * deriv k z) z :=
          ((hcc.differentiable (by simp) z).hasDerivAt).mul
            ((hk.differentiable (by simp) z).hasDerivAt)
        rw [h1.deriv]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hζnn _)]
        have a1 : |deriv c z| * |k z| ≤ L / η * (κ' * (2 * η)) :=
          mul_le_mul (hdc z) (hkb z hz) (abs_nonneg _) (div_nonneg L.coe_nonneg hηpos.le)
        have a2 : c z * |deriv k z| ≤ 1 * κ' :=
          mul_le_mul (hζle _) (hdk z hz) (abs_nonneg _) zero_le_one
        have a3 : L / η * (κ' * (2 * η)) = 2 * L * κ' := by
          field_simp
        rw [a3] at a1
        linarith
      · have hop : IsOpen {y : ℝ | 2 * η < |y - z₀|} :=
          isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)
        have hev0 : (fun z => c z * k z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hop.mem_nhds (not_le.1 hz)] with y hy
          rw [hc0 y hy, zero_mul]
        rw [hev0.deriv_eq, deriv_const, abs_zero]
        exact κ.coe_nonneg
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hgoal


/-- The coordinates of the derivative of a curve in `ℝ³`. -/
theorem hasDerivAt_euclidean_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (h : HasDerivAt γ γ' s) (i : Fin 3) :
    HasDerivAt (fun s => γ s i) (γ' i) s := by
  have h1 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h
  exact h1

/-- The straightening of the trace of a band on the wall, for a band which is smooth on the
whole plane. -/
theorem exists_wallStraightening_of_contDiff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : ContDiff ℝ ∞ β) {s₀ : ℝ}
    (hs₀ : (s₀, (0 : ℝ)) ∈ U) (himm : Injective (fderiv ℝ β (s₀, 0))) (h0 : β (s₀, 0) 0 = 0)
    (hd : fderiv ℝ β (s₀, 0) (1, 0) 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ → ℝ) (δ₀ t₀ : ℝ),
      0 < δ₀ ∧ 0 < t₀ ∧ ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ τ ∧ τ 0 = s₀ ∧
      Icc (s₀ - δ₀) (s₀ + δ₀) ×ˢ Icc (-t₀) t₀ ⊆ U ∧
      (∀ z, h (0, z) = z) ∧ (∀ v z, z ∉ Metric.closedBall (β (s₀, 0)) ε → h (v, z) = z) ∧
      (∀ v, h (v, β (s₀, 0)) = β (s₀, 0)) ∧ (∀ v z, h (v, z) 0 = z 0) ∧
      (∀ v, Bijective fun z => h (v, z)) ∧
      (∀ v z, (fderiv ℝ (fun z => h (v, z)) z).IsInvertible) ∧
      (∀ t ∈ Icc (-t₀) t₀, τ t ∈ Ioo (s₀ - δ₀) (s₀ + δ₀)) ∧
      (∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₀) t₀,
        (β (s, t) 0 = 0 ↔ s = τ t) ∧ fderiv ℝ β (s, t) (1, 0) 0 ≠ 0) ∧
      (∀ t ∈ Icc (-t₀) t₀, h (1, β (τ t, t)) 1 = β (s₀, 0) 1) ∧
      StrictMonoOn (fun t => h (1, β (τ t, t)) 2) (Icc (-t₀) t₀) := by
  set x : EuclideanSpace ℝ (Fin 3) := β (s₀, 0) with hx
  have hβd : ∀ p, HasFDerivAt β (fderiv ℝ β p) p := fun p =>
    (hβ.differentiable (by simp) p).hasFDerivAt
  -- the points of the band on the wall: the implicit function theorem
  have hΦc : ContDiff ℝ ∞ fun p : ℝ × ℝ => β (p.2, p.1) 0 :=
    contDiff_euclidean.1 (hβ.comp (contDiff_snd.prodMk contDiff_fst)) 0
  have hds : HasDerivAt (fun s => β (s, 0) 0) (fderiv ℝ β (s₀, 0) (1, 0) 0) s₀ := by
    have h1 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ 0)
    exact hasDerivAt_euclidean_apply ((hβd (s₀, 0)).comp_hasDerivAt s₀ h1) 0
  have hcont : Continuous fun p : ℝ × ℝ => fderiv ℝ β p (1, 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      ((hβ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hnhd : ∀ᶠ p in 𝓝 ((s₀, 0) : ℝ × ℝ), p ∈ U ∧ fderiv ℝ β p (1, 0) 0 ≠ 0 :=
    (hU.eventually_mem hs₀).and (hcont.continuousAt.eventually_ne hd)
  obtain ⟨r, hr, hrbox⟩ := Metric.eventually_nhds_iff.1 hnhd
  obtain ⟨τ, ε₁, δ, hε₁, hδ, hδr, hτ, hτ0, hsol⟩ :=
    ParametricMorse.exists_contDiff_implicit hΦc (p₀ := (0 : ℝ)) (y₀ := s₀) h0
      (by rw [hds.deriv]; exact hd) hr
  -- the trace of the band on the wall
  set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => β (τ t, t) with hΓ
  have hΓc : ContDiff ℝ ∞ Γ := hβ.comp (hτ.prodMk contDiff_id)
  have hΓ0 : Γ 0 = x := by
    simp only [hΓ, hτ0, hx]
  set D : EuclideanSpace ℝ (Fin 3) := fderiv ℝ β (s₀, 0) (deriv τ 0, 1) with hD
  have hΓd : HasDerivAt Γ D 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (τ t, t)) (deriv τ 0, (1 : ℝ)) 0 :=
      ((hτ.differentiable (by simp) 0).hasDerivAt).prodMk (hasDerivAt_id 0)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (τ t, t)) 0 (hβd _) h1
    rw [hτ0] at h2
    exact h2
  have hD0 : D 0 = 0 := by
    have h2 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => Γ t 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₁] with t ht
      exact ((hsol t ht).2.1).symm
    exact ((hasDerivAt_euclidean_apply hΓd 0).congr_of_eventuallyEq h2).unique
      (hasDerivAt_const 0 0)
  have hDne : D ≠ 0 := by
    intro hD0'
    have h1 : fderiv ℝ β (s₀, 0) (deriv τ 0, 1) = fderiv ℝ β (s₀, 0) 0 := by
      rw [map_zero]
      exact hD0'
    exact one_ne_zero (congrArg Prod.snd (himm h1))
  have hab : D 1 ≠ 0 ∨ D 2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply hDne
    ext i
    fin_cases i
    · exact hD0
    · exact hcon.1
    · exact hcon.2
  obtain ⟨θ, hθ0, hθpos⟩ := exists_angle hab
  -- the axisTwist, and the trace after the axisTwist
  set ρ : ℝ := ε ^ 2 / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hout : ∀ q, q ∉ Metric.closedBall x ε → 2 * ρ ≤ ‖q - x‖ ^ 2 := by
    intro q hq
    rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hq
    have h1 : ε ^ 2 ≤ ‖q - x‖ ^ 2 := pow_le_pow_left₀ hε.le hq.le 2
    rw [hρ]
    linarith
  set T : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    wallTwist x ρ (Real.smoothTransition p.1 * θ, p.2) with hT
  have hTc : ContDiff ℝ ∞ T :=
    (contDiff_wallTwist x ρ).comp
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk
        contDiff_snd)
  have hTΓ : ContDiff ℝ ∞ fun t => T (1, Γ t) := hTc.comp (contDiff_const.prodMk hΓc)
  set Y : ℝ → ℝ := fun t => T (1, Γ t) 2 with hY
  set K : ℝ → ℝ := fun t => T (1, Γ t) 1 - x 1 with hK
  have hYc : ContDiff ℝ ∞ Y := contDiff_euclidean.1 hTΓ 2
  have hKc : ContDiff ℝ ∞ K := (contDiff_euclidean.1 hTΓ 1).sub contDiff_const
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ‖Γ t - x‖ ^ 2 < ρ := by
    have h1 : Continuous fun t => ‖Γ t - x‖ ^ 2 :=
      ((hΓc.continuous.sub continuous_const).norm).pow 2
    have h2 : ‖Γ 0 - x‖ ^ 2 < ρ := by
      rw [hΓ0, sub_self, norm_zero]
      simpa using hρpos
    exact h1.continuousAt.eventually_lt continuousAt_const h2
  have hT1 : ∀ t, ‖Γ t - x‖ ^ 2 ≤ ρ → T (1, Γ t) = axisTwist x θ (Γ t) := by
    intro t ht
    simp only [hT, Real.smoothTransition.one, one_mul]
    exact wallTwist_of_sq_le hρpos θ ht
  have hYd : HasDerivAt Y (Real.sin θ * D 1 + Real.cos θ * D 2) 0 := by
    have h1 : HasDerivAt
        (fun t => x 2 + (Real.sin θ * (Γ t 1 - x 1) + Real.cos θ * (Γ t 2 - x 2)))
        (Real.sin θ * D 1 + Real.cos θ * D 2) 0 := by
      have a1 := ((hasDerivAt_euclidean_apply hΓd 1).sub_const (x 1)).const_mul (Real.sin θ)
      have a2 := ((hasDerivAt_euclidean_apply hΓd 2).sub_const (x 2)).const_mul (Real.cos θ)
      exact (a1.add a2).const_add (x 2)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ht
    simp only [hY]
    rw [hT1 t ht.le, axisTwist_apply_two]
  have hKd : HasDerivAt K 0 0 := by
    have h1 : HasDerivAt
        (fun t => x 1 + (Real.cos θ * (Γ t 1 - x 1) - Real.sin θ * (Γ t 2 - x 2)) - x 1)
        (Real.cos θ * D 1 - Real.sin θ * D 2) 0 := by
      have a1 := ((hasDerivAt_euclidean_apply hΓd 1).sub_const (x 1)).const_mul (Real.cos θ)
      have a2 := ((hasDerivAt_euclidean_apply hΓd 2).sub_const (x 2)).const_mul (Real.sin θ)
      exact ((a1.sub a2).const_add (x 1)).sub_const (x 1)
    rw [hθ0] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ht
    simp only [hK]
    rw [hT1 t ht.le, axisTwist_apply_one]
  have hTx : ∀ v, T (v, x) = x := fun v => wallTwist_self x ρ _
  have hY0 : Y 0 = x 2 := by
    simp only [hY, hΓ0, hTx]
  have hK0 : K 0 = 0 := by
    simp only [hK, hΓ0, hTx, sub_self]
  have hY'pos : 0 < deriv Y 0 := by
    rw [hYd.deriv]
    exact hθpos
  -- the height after the axisTwist is a coordinate on the trace
  have hΨc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.2 - p.1 :=
    (hYc.comp contDiff_snd).sub contDiff_fst
  obtain ⟨ψ, ε₂, δ₂, hε₂, hδ₂, -, hψ, hψ0, hψsol⟩ :=
    ParametricMorse.exists_contDiff_implicit hΨc (p₀ := Y 0) (y₀ := (0 : ℝ)) (sub_self _)
      (by
        have h1 : deriv (fun t => Y t - Y 0) 0 = deriv Y 0 := deriv_sub_const (Y 0)
        rw [h1]
        exact hY'pos.ne') one_pos
  set k : ℝ → ℝ := fun z => K (ψ z) with hk
  have hkc : ContDiff ℝ ∞ k := hKc.comp hψ
  have hk0 : k (Y 0) = 0 := by
    simp only [hk, hψ0, hK0]
  have hk1 : deriv k (Y 0) = 0 := by
    have h1 : HasDerivAt K 0 (ψ (Y 0)) := by
      rw [hψ0]
      exact hKd
    have h2 := h1.comp (Y 0) ((hψ.differentiable (by simp) (Y 0)).hasDerivAt)
    rw [zero_mul] at h2
    exact h2.deriv
  -- the shear
  have hsupp : HasCompactSupport (radialCutoff x ρ) :=
    HasCompactSupport.intro (isCompact_closedBall x ε) fun q hq =>
      radialCutoff_of_le_sq hρpos (hout q hq)
  obtain ⟨L, hL⟩ := (contDiff_radialCutoff x ρ).lipschitzWith_of_hasCompactSupport hsupp (by simp)
  set κ : ℝ≥0 := 1 / (2 * (L + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  have hκL : κ * (L + 1) ≤ 1 / 2 := by
    rw [hκ]
    refine le_of_eq ?_
    field_simp
  obtain ⟨g, hgc, hgk, hgb, hgL⟩ :=
    exists_contDiff_lipschitzWith_eventuallyEq hkc hk0 hk1 hκpos
  have hPc : ContDiff ℝ ∞ (wallShear x ρ g) := contDiff_wallShear x ρ hgc
  have hPv : ∀ v, ContDiff ℝ ∞ fun q => wallShear x ρ g (v, q) := fun v =>
    hPc.comp (contDiff_const.prodMk contDiff_id)
  have hlip : ∀ v, LipschitzWith (1 / 2) fun q => wallShear x ρ g (v, q) :=
    lipschitzWith_wallShear x ρ hgL hgb hL hκL
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  set Sh : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) := fun v =>
    SmoothPerturbation.diffeomorph (fun q => wallShear x ρ g (v, q)) (hlip v) hhalf (hPv v)
    with hSh
  set h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    T p + wallShear x ρ g (p.1, T p) with hh
  have hhc : ContDiff ℝ ∞ h := hTc.add (hPc.comp (contDiff_fst.prodMk hTc))
  have hhSh : ∀ v q, h (v, q) = Sh v (T (v, q)) := fun v q => rfl
  -- the inverses
  set T' : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    wallTwist x ρ (-(Real.smoothTransition p.1 * θ), p.2) with hT'
  have hT'c : ContDiff ℝ ∞ T' :=
    (contDiff_wallTwist x ρ).comp
      ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).neg).prodMk
        contDiff_snd)
  have hT'T : ∀ v q, T' (v, T (v, q)) = q := fun v q => wallTwist_neg_wallTwist x ρ _ q
  have hTT' : ∀ v q, T (v, T' (v, q)) = q := fun v q => by
    have h1 := wallTwist_neg_wallTwist x ρ (-(Real.smoothTransition v * θ)) q
    rwa [neg_neg] at h1
  have hl : ∀ v z, T' (v, (Sh v).symm (h (v, z))) = z := fun v z => by
    rw [hhSh, Diffeomorph.symm_apply_apply, hT'T]
  have hr' : ∀ v z, h (v, T' (v, (Sh v).symm z)) = z := fun v z => by
    rw [hhSh, hTT', Diffeomorph.apply_symm_apply]
  have hg0 : g (x 2) = 0 := by
    rw [← hY0, hgk.eq_of_nhds, hk0]
  -- the size of the box
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < ε₁ ∧ |τ t - s₀| < δ / 2 ∧ ‖Γ t - x‖ ^ 2 < ρ ∧
      dist (Y t) (Y 0) < ε₂ ∧ dist t 0 < δ₂ ∧ g (Y t) = k (Y t) ∧ 0 < deriv Y t ∧
      dist t 0 < r := by
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < ε₁ := Metric.ball_mem_nhds 0 hε₁
    have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), |τ t - s₀| < δ / 2 := by
      have h1 : Continuous fun t => |τ t - s₀| := (hτ.continuous.sub continuous_const).abs
      have h2 : |τ 0 - s₀| < δ / 2 := by
        rw [hτ0, sub_self, abs_zero]
        positivity
      exact h1.continuousAt.eventually_lt continuousAt_const h2
    have e4 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (Y t) (Y 0) < ε₂ :=
      hYc.continuous.continuousAt.eventually (Metric.ball_mem_nhds (Y 0) hε₂)
    have e5 : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < δ₂ := Metric.ball_mem_nhds 0 hδ₂
    have e6 : ∀ᶠ t in 𝓝 (0 : ℝ), g (Y t) = k (Y t) :=
      hYc.continuous.continuousAt.eventually hgk
    have e7 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv Y t :=
      continuousAt_const.eventually_lt (hYc.continuous_deriv (by simp)).continuousAt hY'pos
    have e8 : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < r := Metric.ball_mem_nhds 0 hr
    filter_upwards [e1, e2, hnear, e4, e5, e6, e7, e8] with t h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨r₀, hr₀, hr₀all⟩ := Metric.eventually_nhds_iff.1 hev
  have hIcc : ∀ t ∈ Icc (-(r₀ / 2)) (r₀ / 2), dist t 0 < r₀ := by
    intro t ht
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.2 ht) (by linarith)
  have hhY : ∀ t, h (1, β (τ t, t)) 2 = Y t := by
    intro t
    change (T (1, Γ t) + wallShear x ρ g (1, T (1, Γ t))) 2 = Y t
    rw [PiLp.add_apply, wallShear_apply_two, add_zero]
  refine ⟨h, τ, δ / 2, r₀ / 2, by positivity, by positivity, hhc, hτ, hτ0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain ⟨-, -, -, -, -, -, -, h8⟩ := hr₀all (hIcc t ht)
    refine (hrbox (y := (s, t)) ?_).1
    rw [Prod.dist_eq]
    refine max_lt ?_ h8
    rw [Real.dist_eq]
    have : |s - s₀| ≤ δ / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  · intro z
    change T (0, z) + wallShear x ρ g (0, T (0, z)) = z
    rw [wallShear_zero, add_zero]
    simp only [hT, Real.smoothTransition.zero, zero_mul]
    exact wallTwist_zero x ρ z
  · intro v z hz
    have h1 : T (v, z) = z := wallTwist_of_le_sq hρpos _ (hout z hz)
    change T (v, z) + wallShear x ρ g (v, T (v, z)) = z
    rw [h1, wallShear_of_le_sq hρpos g v (hout z hz), add_zero]
  · intro v
    change T (v, x) + wallShear x ρ g (v, T (v, x)) = x
    rw [hTx, wallShear_of_eq_zero x ρ v hg0, add_zero]
  · intro v z
    change (T (v, z) + wallShear x ρ g (v, T (v, z))) 0 = z 0
    rw [PiLp.add_apply, wallShear_apply_zero, add_zero]
    rfl
  · intro v
    exact Function.bijective_iff_has_inverse.2
      ⟨fun z => T' (v, (Sh v).symm z), hl v, hr' v⟩
  · intro v z
    refine isInvertible_fderiv_of_inverse (g := fun z => T' (v, (Sh v).symm z)) ?_ ?_ (hl v)
      (hr' v) z
    · exact (hhc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    · exact (hT'c.comp (contDiff_const.prodMk
        (contMDiff_iff_contDiff.1 (Sh v).symm.contMDiff))).differentiable (by simp)
  · intro t ht
    obtain ⟨-, h2, -⟩ := hr₀all (hIcc t ht)
    have := abs_lt.1 h2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro s hs t ht
    obtain ⟨h1, -, -, -, -, -, -, h8⟩ := hr₀all (hIcc t ht)
    have hsδ : |s - s₀| ≤ δ / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨⟨fun hβ0 => (hsol t h1).2.2 s (by linarith) hβ0, ?_⟩, ?_⟩
    · rintro rfl
      exact (hsol t h1).2.1
    · refine (hrbox (y := (s, t)) ?_).2
      rw [Prod.dist_eq]
      refine max_lt ?_ h8
      rw [Real.dist_eq]
      linarith
  · intro t ht
    obtain ⟨-, -, h3, h4, h5, h6, -, -⟩ := hr₀all (hIcc t ht)
    have hψY : ψ (Y t) = t := by
      refine ((hψsol (Y t) h4).2.2 t ?_ (sub_self _)).symm
      rwa [Real.dist_eq] at h5
    have hgY : g (Y t) = T (1, Γ t) 1 - x 1 := by
      rw [h6]
      simp only [hk, hψY, hK]
    change (T (1, Γ t) + wallShear x ρ g (1, T (1, Γ t))) 1 = x 1
    rw [PiLp.add_apply, wallShear_apply_one]
    have hrad : radialCutoff x ρ (T (1, Γ t)) = 1 := by
      rw [show T (1, Γ t) = wallTwist x ρ (Real.smoothTransition 1 * θ, Γ t) from rfl,
        radialCutoff_wallTwist, radialCutoff_of_sq_le hρpos h3.le]
    change T (1, Γ t) 1 +
      -(Real.smoothTransition 1 * (g (Y t) * radialCutoff x ρ (T (1, Γ t)))) = x 1
    rw [hrad, hgY, Real.smoothTransition.one]
    ring
  · have hfun : (fun t => h (1, β (τ t, t)) 2) = Y := funext hhY
    rw [hfun]
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hYc.continuous.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    exact (hr₀all (hIcc t (Ioo_subset_Icc_self ht))).2.2.2.2.2.2.1

/-- **Straightening of the trace of a band on the wall.**  Let `β` be a smooth map of an open
set of the plane into `ℝ³`, immersive at `(s₀, 0)`, whose core `s ↦ β (s, 0)` crosses the plane
`q 0 = 0` transversally at `s₀`.  Then on a box about `(s₀, 0)` the points of the band which lie
on the wall form the graph `s = τ t` of a smooth function, and for every `ε > 0` there is a
smooth family `h (v, ·)` of diffeomorphisms of `ℝ³`, starting at the identity, supported in the
ball of radius `ε` about `x = β (s₀, 0)`, which fix `x`, preserve the coordinate `q 0`, and
whose end `h (1, ·)` carries the trace `t ↦ β (τ t, t)`, `|t| ≤ t₀`, into the vertical line
through `x`, upwards. -/
theorem exists_wallStraightening {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : ContDiffOn ℝ ∞ β U) {s₀ : ℝ}
    (hs₀ : (s₀, (0 : ℝ)) ∈ U) (himm : Injective (fderiv ℝ β (s₀, 0))) (h0 : β (s₀, 0) 0 = 0)
    (hd : fderiv ℝ β (s₀, 0) (1, 0) 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ → ℝ) (δ₀ t₀ : ℝ),
      0 < δ₀ ∧ 0 < t₀ ∧ ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ τ ∧ τ 0 = s₀ ∧
      Icc (s₀ - δ₀) (s₀ + δ₀) ×ˢ Icc (-t₀) t₀ ⊆ U ∧
      (∀ z, h (0, z) = z) ∧ (∀ v z, z ∉ Metric.closedBall (β (s₀, 0)) ε → h (v, z) = z) ∧
      (∀ v, h (v, β (s₀, 0)) = β (s₀, 0)) ∧ (∀ v z, h (v, z) 0 = z 0) ∧
      (∀ v, Bijective fun z => h (v, z)) ∧
      (∀ v z, (fderiv ℝ (fun z => h (v, z)) z).IsInvertible) ∧
      (∀ t ∈ Icc (-t₀) t₀, τ t ∈ Ioo (s₀ - δ₀) (s₀ + δ₀)) ∧
      (∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₀) t₀,
        (β (s, t) 0 = 0 ↔ s = τ t) ∧ fderiv ℝ β (s, t) (1, 0) 0 ≠ 0) ∧
      (∀ t ∈ Icc (-t₀) t₀, h (1, β (τ t, t)) 1 = β (s₀, 0) 1) ∧
      StrictMonoOn (fun t => h (1, β (τ t, t)) 2) (Icc (-t₀) t₀) := by
  -- a band which is smooth on the whole plane and agrees with the given one near `(s₀, 0)`
  obtain ⟨β', hβ', V, hV, hsV, hVU, hVeq⟩ :=
    HigherBord.exists_contDiff_eventuallyEq_of_contDiffAt hU hs₀
      fun y hy => hβ.contDiffAt (hU.mem_nhds hy)
  have hfd : ∀ p ∈ V, fderiv ℝ β' p = fderiv ℝ β p := fun p hp =>
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [hV.mem_nhds hp] with y hy using hVeq y hy)
  have hx : β' (s₀, 0) = β (s₀, 0) := hVeq _ hsV
  obtain ⟨h, τ, δ₀, t₀, hδ₀, ht₀, hh, hτ, hτ0, hbox, hh0, hsupp, hfix, hcoord, hbij, hinv,
      hτmem, hwall, htr1, htr2⟩ :=
    exists_wallStraightening_of_contDiff hV hβ' hsV (by rw [hfd _ hsV]; exact himm)
      (by rw [hx]; exact h0) (by rw [hfd _ hsV]; exact hd) hε
  have hmem : ∀ t ∈ Icc (-t₀) t₀, (τ t, t) ∈ V := fun t ht =>
    hbox ⟨Ioo_subset_Icc_self (hτmem t ht), ht⟩
  refine ⟨h, τ, δ₀, t₀, hδ₀, ht₀, hh, hτ, hτ0, hbox.trans hVU, hh0, ?_, ?_, hcoord, hbij, hinv,
    hτmem, ?_, ?_, ?_⟩
  · rw [← hx]
    exact hsupp
  · rw [← hx]
    exact hfix
  · intro s hs t ht
    have hp : (s, t) ∈ V := hbox ⟨hs, ht⟩
    rw [← hVeq _ hp, ← hfd _ hp]
    exact hwall s hs t ht
  · intro t ht
    rw [← hVeq _ (hmem t ht), ← hx]
    exact htr1 t ht
  · intro t ht t' ht' htt'
    have h1 := htr2 ht ht' htt'
    simp only at h1 ⊢
    rwa [hVeq _ (hmem t ht), hVeq _ (hmem t' ht')] at h1

end Skein.KRel

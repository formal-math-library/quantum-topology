/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CanonBandImmersion
import Canon.Lemmas.Knot.FramedTwist

/-!
# The field and the core velocity of the standard band

Along the core of the standard band `Skein.RelKauffmanCylinder.canonBand` the derivative across
the band (its field) is a positive multiple of the horizontal unit vector
`(sin α, -cos α, 0)` at the angle `α` of the first framed point turned by the twist angle, and
the velocity of the core is normal to it.

## Main definitions

* `canonSpeed w τ`: the speed across the standard band at its core.
* `canonDir α`: the horizontal unit vector `(sin α, -cos α, 0)`.

## Main results

* `canonSpeed_pos`, `contDiff_canonSpeed`, `contDiff_canonDir`: the speed is positive, and the
  speed and the directions are smooth.
* `fderiv_canonBand_zero_one`, `hasDerivAt_canonBand_snd`, `hasDerivAt_canonBand_snd_mul`: the
  field of the standard band, also for bands of another width.
* `fderiv_canonBand_one_zero`, `fderiv_canonBand_one_zero_of_mem`: the velocity of the core; it
  is vertical where the core runs along the axis.
* `fderiv_canonBand_one_zero_cross`, `fderiv_canonBand_one_zero_inner`: the velocity of the
  core is normal to the field.
* `canonDir_add`, `canonDir_add_eq_cross`, `cross_e3_canonDir`, `norm_canonDir`,
  `canonTwist_eq_add`: turning the directions, and the twist angle with full twists.
* `normalRot_canonDir_of_pos`, `normalRot_canonDir_of_neg`, `normalRot_canonDir`,
  `normalRot_canonDir_canonTwist_of_not_mem`, `normalRot_canonDir_canonTwist_of_pos`,
  `normalRot_canonDir_canonTwist_of_neg`: the field of the band with full twists is the field
  of the band without full twists, turned about the velocity of the core.
* `deriv_eq_of_eqOn_Icc`, `fderiv_one_zero_eq_of_core_eq`,
  `inner_canonDir_fderiv_one_zero_of_core_eq`, `fderiv_one_zero_eq_vertical_of_core_eq`: the
  velocity of a core which, over an interval of parameters, is the core of a standard band.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### The field of the standard band along its core -/

section Field

variable {θa θb w : ℝ} {n g : ℕ} {γ : ℝ → ℝ}

/-- The speed across the standard band at its core. -/
def canonSpeed (w τ : ℝ) : ℝ :=
  (1 - straighten τ) * w * (radLow τ + radLow (1 - τ)) + straighten τ / 32

/-- The horizontal unit vector `(sin α, -cos α, 0)`: the direction of the straight cross-section
of a standard band whose first framed point, turned by the twist angle, is at the angle `α`. -/
def canonDir (α : ℝ) : E3 := !₂[Real.sin α, -Real.cos α, 0]

/-- The speed across the standard band at its core is positive. -/
theorem canonSpeed_pos (hw : 0 < w) (τ : ℝ) : 0 < canonSpeed w τ := by
  unfold canonSpeed
  rcases le_total τ (1 / 2) with h | h
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
    rcases le_total τ (3 / 8) with h' | h'
    · have := radLow_mul_mul_add_straighten_pos h' hw
      linarith
    · rw [radLow_of_ge h', straighten_of_mem (by linarith) (by linarith)]
      norm_num
  · rw [radLow_of_ge (τ := τ) (by linarith)]
    rcases le_total (5 / 8) τ with h' | h'
    · have := radLow_mul_mul_add_straighten_pos (τ := 1 - τ) (by linarith) hw
      rw [straighten_one_sub] at this
      linarith
    · rw [radLow_of_ge (τ := 1 - τ) (by linarith), straighten_of_mem (by linarith) (by linarith)]
      norm_num

/-- The speed across the standard band at its core is a smooth function. -/
theorem contDiff_canonSpeed (w : ℝ) : ContDiff ℝ ∞ (canonSpeed w) := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => radLow (1 - τ) :=
    contDiff_radLow.comp (contDiff_const.sub contDiff_id)
  exact (((contDiff_const.sub contDiff_straighten).mul contDiff_const).mul
    (contDiff_radLow.add h1)).add (contDiff_straighten.div_const 32)

/-- The directions depend smoothly on the angle. -/
theorem contDiff_canonDir : ContDiff ℝ ∞ canonDir :=
  StripSlide.contDiff_vec Real.contDiff_sin Real.contDiff_cos.neg contDiff_const

/-- The directions are horizontal. -/
@[simp]
theorem canonDir_apply_two (α : ℝ) : canonDir α 2 = 0 := by
  simp [canonDir]

/-- The quarter turn of a direction about the vertical axis. -/
theorem cross_e3_canonDir (α : ℝ) :
    Knot.cross !₂[0, 0, 1] (canonDir α) = !₂[Real.cos α, Real.sin α, 0] := by
  ext i
  fin_cases i <;> simp [Knot.cross, canonDir]

/-- The velocity across the standard band at its core is the speed `canonSpeed w τ` times the
direction of the first framed point turned by the twist angle: the two horizontal
coordinates. -/
theorem canonBand_cross_eq (hγ : IsTwistAngle θa θb γ) (τ : ℝ) :
    radLow τ * (1 - straighten τ) * w * Real.sin θa -
        radLow (1 - τ) * (1 - straighten τ) * w * Real.sin θb +
        1 / 32 * straighten τ * Real.sin (θa + γ τ) =
      canonSpeed w τ * Real.sin (θa + γ τ) ∧
    -(radLow τ * (1 - straighten τ) * w * Real.cos θa) +
        radLow (1 - τ) * (1 - straighten τ) * w * Real.cos θb -
        1 / 32 * straighten τ * Real.cos (θa + γ τ) =
      canonSpeed w τ * -Real.cos (θa + γ τ) := by
  obtain ⟨-, hγ0, k, hγ1⟩ := hγ
  unfold canonSpeed
  rcases le_total τ (1 / 2) with h | h
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
    rcases le_total τ (3 / 8) with h' | h'
    · rw [hγ0 τ h', add_zero]
      constructor <;> ring
    · rw [radLow_of_ge h']
      constructor <;> ring
  · rw [radLow_of_ge (τ := τ) (by linarith)]
    rcases le_total (5 / 8) τ with h' | h'
    · have hs : Real.sin (θa + γ τ) = -Real.sin θb := by
        rw [hγ1 τ h', show θa + (θb - θa + Real.pi + 2 * Real.pi * k) =
          θb + Real.pi + (k : ℝ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi,
          Real.sin_add_pi]
      have hc : Real.cos (θa + γ τ) = -Real.cos θb := by
        rw [hγ1 τ h', show θa + (θb - θa + Real.pi + 2 * Real.pi * k) =
          θb + Real.pi + (k : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
          Real.cos_add_pi]
      rw [hs, hc]
      constructor <;> ring
    · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
      constructor <;> ring

/-- **The field of the standard band**: the derivative across the band at its core is the
speed `canonSpeed w τ` times the direction of the first framed point turned by the twist
angle. -/
theorem fderiv_canonBand_zero_one (hγ : IsTwistAngle θa θb γ) (τ : ℝ) :
    fderiv ℝ (canonBand θa θb w n g γ) (τ, 0) (0, 1) =
      canonSpeed w τ • canonDir (θa + γ τ) := by
  have hF : DifferentiableAt ℝ (canonBand θa θb w n g γ) (τ, 0) :=
    (contDiff_canonBand θa θb w n g hγ.1).differentiable (by simp) _
  obtain ⟨e0, e1⟩ := canonBand_cross_eq (w := w) hγ τ
  have h0 := (StripSlide.hasDerivAt_snd_coord hF 0).unique
    (hasDerivAt_canonBand_zero θa θb w n g γ τ 0)
  have h1 := (StripSlide.hasDerivAt_snd_coord hF 1).unique
    (hasDerivAt_canonBand_one θa θb w n g γ τ 0)
  have h2 := (StripSlide.hasDerivAt_snd_coord hF 2).unique
    (by simpa using hasDerivAt_const (0 : ℝ) (canonHeight n g τ))
  simp only [mul_zero, sub_zero, add_zero] at h0 h1
  ext k
  fin_cases k
  · simpa [canonDir, h0] using e0
  · simpa [canonDir, h1] using e1
  · simpa [canonDir] using h2

/-- The derivative across the standard band at its core. -/
theorem hasDerivAt_canonBand_snd (hγ : IsTwistAngle θa θb γ) (τ : ℝ) :
    HasDerivAt (fun t => canonBand θa θb w n g γ (τ, t))
      (canonSpeed w τ • canonDir (θa + γ τ)) 0 := by
  have hF : DifferentiableAt ℝ (canonBand θa θb w n g γ) (τ, 0) :=
    (contDiff_canonBand θa θb w n g hγ.1).differentiable (by simp) _
  have h1 : HasDerivAt (fun y : ℝ => (τ, y)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 τ).prodMk (hasDerivAt_id 0)
  have h2 := hF.hasFDerivAt.comp_hasDerivAt 0 h1
  rw [fderiv_canonBand_zero_one hγ τ] at h2
  exact h2

/-- The derivative across the standard band at its core, for a band of another width. -/
theorem hasDerivAt_canonBand_snd_mul (hγ : IsTwistAngle θa θb γ) (τ c : ℝ) :
    HasDerivAt (fun t => canonBand θa θb w n g γ (τ, c * t))
      ((c * canonSpeed w τ) • canonDir (θa + γ τ)) 0 := by
  have h : HasDerivAt (fun t => canonBand θa θb w n g γ (τ, t))
      (canonSpeed w τ • canonDir (θa + γ τ)) (c * 0) := by
    rw [mul_zero]
    exact hasDerivAt_canonBand_snd hγ τ
  have hc : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h' := h.scomp (0 : ℝ) hc
  rw [smul_smul] at h'
  exact h'

/-- The radius of the core near the smaller framed point is constant from `τ = 3/8` on. -/
theorem deriv_radLow_of_gt {τ : ℝ} (h : 3 / 8 < τ) : deriv radLow τ = 0 := by
  have he : radLow =ᶠ[nhds τ] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact radLow_of_ge (le_of_lt hx)
  rw [he.deriv_eq, deriv_const]

/-- **The velocity of the core of the standard band.** -/
theorem fderiv_canonBand_one_zero (hγ : ContDiff ℝ ∞ γ) (τ : ℝ) :
    fderiv ℝ (canonBand θa θb w n g γ) (τ, 0) (1, 0) =
      !₂[deriv radLow τ * Real.cos θa - deriv radLow (1 - τ) * Real.cos θb,
        deriv radLow τ * Real.sin θa - deriv radLow (1 - τ) * Real.sin θb,
        deriv (canonHeight n g) τ] := by
  have hF : DifferentiableAt ℝ (canonBand θa θb w n g γ) (τ, 0) :=
    (contDiff_canonBand θa θb w n g hγ).differentiable (by simp) _
  have hr : HasDerivAt radLow (deriv radLow τ) τ :=
    (contDiff_radLow.differentiable (by simp) τ).hasDerivAt
  have hr' : HasDerivAt (fun x : ℝ => radLow (1 - x)) (-deriv radLow (1 - τ)) τ := by
    have h1 : HasDerivAt radLow (deriv radLow (1 - τ)) (1 - τ) :=
      (contDiff_radLow.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    exact (h1.comp τ h2).congr_deriv (by ring)
  have h0 := (StripSlide.hasDerivAt_fst_coord hF 0).unique
    (f₁' := deriv radLow τ * Real.cos θa - deriv radLow (1 - τ) * Real.cos θb) (by
      have e : (fun x => canonBand θa θb w n g γ (x, 0) 0) = fun x : ℝ =>
          radLow x * Real.cos θa + radLow (1 - x) * Real.cos θb := by
        funext x
        rw [canonBand_core]
        simp
      rw [e]
      exact ((hr.mul_const _).add (hr'.mul_const _)).congr_deriv (by ring))
  have h1 := (StripSlide.hasDerivAt_fst_coord hF 1).unique
    (f₁' := deriv radLow τ * Real.sin θa - deriv radLow (1 - τ) * Real.sin θb) (by
      have e : (fun x => canonBand θa θb w n g γ (x, 0) 1) = fun x : ℝ =>
          radLow x * Real.sin θa + radLow (1 - x) * Real.sin θb := by
        funext x
        rw [canonBand_core]
        simp
      rw [e]
      exact ((hr.mul_const _).add (hr'.mul_const _)).congr_deriv (by ring))
  have h2 := (StripSlide.hasDerivAt_fst_coord hF 2).unique
    (f₁' := deriv (canonHeight n g) τ) (by
      simpa using ((contDiff_canonHeight n g).differentiable (by simp) τ).hasDerivAt)
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The velocity of the core of the standard band is normal to the field of the band: in
coordinates. -/
theorem fderiv_canonBand_one_zero_cross (hγ : IsTwistAngle θa θb γ) (τ : ℝ) :
    fderiv ℝ (canonBand θa θb w n g γ) (τ, 0) (1, 0) 0 * Real.sin (θa + γ τ) -
      fderiv ℝ (canonBand θa θb w n g γ) (τ, 0) (1, 0) 1 * Real.cos (θa + γ τ) = 0 := by
  rw [fderiv_canonBand_one_zero hγ.1 τ]
  obtain ⟨-, hγ0, k, hγ1⟩ := hγ
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have key : (deriv radLow τ * Real.cos θa - deriv radLow (1 - τ) * Real.cos θb) *
        Real.sin (θa + γ τ) -
      (deriv radLow τ * Real.sin θa - deriv radLow (1 - τ) * Real.sin θb) *
        Real.cos (θa + γ τ) =
      deriv radLow τ * Real.sin (θa + γ τ - θa) -
        deriv radLow (1 - τ) * Real.sin (θa + γ τ - θb) := by
    rw [Real.sin_sub (θa + γ τ) θa, Real.sin_sub (θa + γ τ) θb]
    ring
  rw [key]
  rcases le_or_gt τ (3 / 8) with h | h
  · rw [deriv_radLow_of_gt (τ := 1 - τ) (by linarith), hγ0 τ h]
    simp
  · rw [deriv_radLow_of_gt h]
    rcases lt_or_ge τ (5 / 8) with h' | h'
    · rw [deriv_radLow_of_gt (τ := 1 - τ) (by linarith)]
      simp
    · rw [hγ1 τ h', show θa + (θb - θa + Real.pi + 2 * Real.pi * k) - θb =
        Real.pi + (k : ℝ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi, Real.sin_pi]
      simp

/-- The velocity of the core of the standard band is normal to the field of the band. -/
theorem fderiv_canonBand_one_zero_inner (hγ : IsTwistAngle θa θb γ) (τ : ℝ) :
    inner ℝ (fderiv ℝ (canonBand θa θb w n g γ) (τ, 0) (1, 0)) (canonDir (θa + γ τ)) = 0 := by
  have h := fderiv_canonBand_one_zero_cross (w := w) (n := n) (g := g) hγ τ
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [canonDir, dotProduct, Fin.sum_univ_three]
  simp
  linear_combination h

/-- Where the core of the standard band runs along the axis of the cylinder, its velocity is
vertical, of the height `slabStep n`. -/
theorem fderiv_canonBand_one_zero_of_mem (hγ : ContDiff ℝ ∞ γ) {τ : ℝ} (h0 : 3 / 8 < τ)
    (h1 : τ < 5 / 8) :
    fderiv ℝ (canonBand θa θb w n g γ) (τ, 0) (1, 0) = !₂[0, 0, slabStep n] := by
  rw [fderiv_canonBand_one_zero hγ τ, deriv_radLow_of_gt h0,
    deriv_radLow_of_gt (τ := 1 - τ) (by linarith),
    (hasDerivAt_canonHeight (n := n) (g := g) (by linarith) (by linarith)).deriv]
  simp

/-- The addition formula for the directions: turning `canonDir α` by the angle `β` about the
vertical axis. -/
theorem canonDir_add (α β : ℝ) :
    canonDir (α + β) =
      Real.cos β • canonDir α + Real.sin β • (!₂[Real.cos α, Real.sin α, 0] : E3) := by
  ext k
  fin_cases k
  · simp [canonDir, Real.sin_add]
    ring
  · simp [canonDir, Real.cos_add]
    ring
  · simp [canonDir]

/-- The addition formula for the directions, with the quarter turn about the vertical axis as
a cross product. -/
theorem canonDir_add_eq_cross (α β : ℝ) :
    canonDir (α + β) =
      Real.cos β • canonDir α + Real.sin β • Knot.cross !₂[0, 0, 1] (canonDir α) := by
  rw [cross_e3_canonDir, canonDir_add]

/-- The directions are unit vectors. -/
theorem norm_canonDir (α : ℝ) : ‖canonDir α‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [canonDir]

/-- The standard twist angle with `K` full twists is the one without full twists plus `K` turns
made while the core runs along the axis. -/
theorem canonTwist_eq_add (θa θb : ℝ) (K : ℤ) (τ : ℝ) :
    canonTwist θa θb K τ = canonTwist θa θb 0 τ +
      2 * Real.pi * K * Real.smoothTransition (4 * τ - 3 / 2) := by
  simp only [canonTwist, Int.cast_zero, mul_zero, add_zero]
  ring

/-- The directions have the period of a full turn. -/
theorem canonDir_add_int_mul_two_pi (α : ℝ) (k : ℤ) :
    canonDir (α + k * (2 * Real.pi)) = canonDir α := by
  simp only [canonDir, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Outside the part of the standard band whose core runs along the axis, the full twists do
not change the direction of the cross-sections. -/
theorem canonDir_canonTwist_of_not_mem (θa θb : ℝ) (K : ℤ) {τ : ℝ}
    (h : τ ≤ 3 / 8 ∨ 5 / 8 ≤ τ) :
    canonDir (θa + canonTwist θa θb K τ) = canonDir (θa + canonTwist θa θb 0 τ) := by
  rw [canonTwist_eq_add θa θb K τ]
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, ← add_assoc,
      show 2 * Real.pi * (K : ℝ) = (K : ℝ) * (2 * Real.pi) by ring,
      canonDir_add_int_mul_two_pi]

/-- The length of a vertical vector. -/
theorem norm_vertical (c : ℝ) : ‖(!₂[0, 0, c] : E3)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

/-- Turning a multiple of a direction about a vertical axis pointing upwards. -/
theorem normalRot_canonDir_of_pos {c : ℝ} (hc : 0 < c) (a α φ : ℝ) :
    Knot.normalRot !₂[0, 0, c] (a • canonDir α) φ = a • canonDir (α + φ) := by
  have hn : ‖(!₂[0, 0, c] : E3)‖ = c := by rw [norm_vertical, abs_of_pos hc]
  have hq : Knot.normalQuarter !₂[0, 0, c] (a • canonDir α) =
      a • (!₂[Real.cos α, Real.sin α, 0] : E3) := by
    rw [Knot.normalQuarter, hn]
    ext k
    fin_cases k <;> simp [Knot.cross, canonDir] <;> field_simp
  rw [Knot.normalRot, hq, canonDir_add]
  module

/-- Turning a multiple of a direction about a vertical axis pointing downwards. -/
theorem normalRot_canonDir_of_neg {c : ℝ} (hc : c < 0) (a α φ : ℝ) :
    Knot.normalRot !₂[0, 0, c] (a • canonDir α) φ = a • canonDir (α - φ) := by
  have hn : ‖(!₂[0, 0, c] : E3)‖ = -c := by rw [norm_vertical, abs_of_neg hc]
  have hc' : c ≠ 0 := hc.ne
  have hq : Knot.normalQuarter !₂[0, 0, c] (a • canonDir α) =
      -(a • (!₂[Real.cos α, Real.sin α, 0] : E3)) := by
    rw [Knot.normalQuarter, hn]
    ext k
    fin_cases k <;> simp [Knot.cross, canonDir] <;> field_simp
  rw [Knot.normalRot, hq, sub_eq_add_neg, canonDir_add, Real.cos_neg, Real.sin_neg]
  module

/-- Turning a multiple of a direction about a vertical axis: the angle is counted with the sign
of the axis. -/
theorem normalRot_canonDir {c sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (hc : 0 < sg * c)
    (q α φ : ℝ) :
    Knot.normalRot !₂[0, 0, c] ((sg * q) • canonDir α) φ =
      (sg * q) • canonDir (α + sg * φ) := by
  rcases hsg with rfl | rfl
  · rw [normalRot_canonDir_of_pos (by linarith), one_mul φ]
  · rw [normalRot_canonDir_of_neg (by linarith), neg_one_mul φ, sub_eq_add_neg]

/-- Where the core of the standard band does not run along the axis, turning the field of the
band without full twists by the angle of the full twists, about any axis, gives the field of
the band with full twists: the angle is a multiple of a full turn there. -/
theorem normalRot_canonDir_canonTwist_of_not_mem (T : E3) (θa θb : ℝ) (K : ℤ) (a : ℝ) {τ : ℝ}
    (h : τ ≤ 3 / 8 ∨ 5 / 8 ≤ τ) :
    Knot.normalRot T (a • canonDir (θa + canonTwist θa θb 0 τ))
        (2 * Real.pi * K * Real.smoothTransition (4 * τ - 3 / 2)) =
      a • canonDir (θa + canonTwist θa θb K τ) ∧
    Knot.normalRot T (a • canonDir (θa + canonTwist θa θb 0 τ))
        (2 * Real.pi * K * (1 - Real.smoothTransition (4 * τ - 3 / 2))) =
      a • canonDir (θa + canonTwist θa θb K τ) := by
  rw [canonDir_canonTwist_of_not_mem θa θb K h]
  have hK : Knot.normalRot T (a • canonDir (θa + canonTwist θa θb 0 τ)) (2 * Real.pi * K) =
      a • canonDir (θa + canonTwist θa θb 0 τ) := by
    have := Knot.normalRot_add_int_mul T (a • canonDir (θa + canonTwist θa θb 0 τ)) 0 K
    rw [zero_add, Knot.normalRot_zero] at this
    rw [show 2 * Real.pi * (K : ℝ) = (K : ℝ) * (2 * Real.pi) by ring]
    exact this
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero, mul_one,
      Knot.normalRot_zero]
    exact ⟨rfl, hK⟩
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, sub_self, mul_zero,
      Knot.normalRot_zero]
    exact ⟨hK, rfl⟩

/-- Turning the field of the standard band without full twists about a vertical axis pointing
upwards, by the angle of the full twists, gives the field of the band with full twists. -/
theorem normalRot_canonDir_canonTwist_of_pos {c : ℝ} (hc : 0 < c) (θa θb : ℝ) (K : ℤ)
    (a τ : ℝ) :
    Knot.normalRot !₂[0, 0, c] (a • canonDir (θa + canonTwist θa θb 0 τ))
        (2 * Real.pi * K * Real.smoothTransition (4 * τ - 3 / 2)) =
      a • canonDir (θa + canonTwist θa θb K τ) := by
  rw [normalRot_canonDir_of_pos hc, canonTwist_eq_add θa θb K τ, add_assoc]

/-- Turning the field of the standard band without full twists about a vertical axis pointing
downwards, by the complementary angle of the full twists, gives the field of the band with full
twists. -/
theorem normalRot_canonDir_canonTwist_of_neg {c : ℝ} (hc : c < 0) (θa θb : ℝ) (K : ℤ)
    (a τ : ℝ) :
    Knot.normalRot !₂[0, 0, c] (a • canonDir (θa + canonTwist θa θb 0 τ))
        (2 * Real.pi * K * (1 - Real.smoothTransition (4 * τ - 3 / 2))) =
      a • canonDir (θa + canonTwist θa θb K τ) := by
  rw [normalRot_canonDir_of_neg hc, canonTwist_eq_add θa θb K τ]
  have e : θa + canonTwist θa θb 0 τ -
        2 * Real.pi * K * (1 - Real.smoothTransition (4 * τ - 3 / 2)) =
      θa + (canonTwist θa θb 0 τ + 2 * Real.pi * K * Real.smoothTransition (4 * τ - 3 / 2)) +
        ((-K : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, canonDir_add_int_mul_two_pi]

/-! ### The velocity of a core which is the core of a standard band -/

/-- Two differentiable functions which agree on a closed interval with more than one point have
the same derivative at every point of it, the end points included. -/
theorem deriv_eq_of_eqOn_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f h : ℝ → V}
    {a b : ℝ} (hab : a < b) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (heq : EqOn f h (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) : deriv f s = deriv h s := by
  have hu : UniqueDiffWithinAt ℝ (Icc a b) s := uniqueDiffOn_Icc hab s hs
  rw [← (hf s).derivWithin hu, ← (hh s).derivWithin hu]
  exact derivWithin_congr heq (heq hs)

/-- The core of the standard band does not depend on the twist angle. -/
theorem canonBand_core_congr (θa θb w : ℝ) (n g : ℕ) (γ γ' : ℝ → ℝ) (τ : ℝ) :
    canonBand θa θb w n g γ (τ, 0) = canonBand θa θb w n g γ' (τ, 0) := by
  rw [canonBand_core, canonBand_core]

/-- **The velocity of a core which is the core of a standard band.**  If over an interval of
parameters the core of a differentiable map `F` of the plane is the core of the standard band
in a differentiable coordinate `τ`, then at every parameter of the interval, the end points
included, the velocity of the core of `F` is the velocity of the core of the standard band times
the derivative of the coordinate. -/
theorem fderiv_one_zero_eq_of_core_eq {F : ℝ × ℝ → E3} {τ : ℝ → ℝ} {γ' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hF : Differentiable ℝ F) (hτ : Differentiable ℝ τ) (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ s ∈ Icc a b, F (s, 0) = canonBand θa θb w n g γ' (τ s, 0)) {s : ℝ}
    (hs : s ∈ Icc a b) :
    fderiv ℝ F (s, 0) (1, 0) =
      deriv τ s • fderiv ℝ (canonBand θa θb w n g γ) (τ s, 0) (1, 0) := by
  have hC : Differentiable ℝ (canonBand θa θb w n g γ) :=
    (contDiff_canonBand θa θb w n g hγ).differentiable (by simp)
  have hf : ∀ x, HasDerivAt (fun y : ℝ => F (y, 0)) (fderiv ℝ F (x, 0) (1, 0)) x := fun x =>
    (hF (x, 0)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
  have hc : ∀ x, HasDerivAt (fun y : ℝ => canonBand θa θb w n g γ (τ y, 0))
      (fderiv ℝ (canonBand θa θb w n g γ) (τ x, 0) (deriv τ x, 0)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (τ y, (0 : ℝ))) (deriv τ x, (0 : ℝ)) x :=
      (hτ x).hasDerivAt.prodMk (hasDerivAt_const x (0 : ℝ))
    have h2 : HasFDerivAt (canonBand θa θb w n g γ)
        (fderiv ℝ (canonBand θa θb w n g γ) (τ x, 0)) ((fun y : ℝ => (τ y, (0 : ℝ))) x) :=
      (hC (τ x, 0)).hasFDerivAt
    exact h2.comp_hasDerivAt x h1
  have e := deriv_eq_of_eqOn_Icc hab (fun x => (hf x).differentiableAt)
    (fun x => (hc x).differentiableAt)
    (fun x hx => (h x hx).trans (canonBand_core_congr θa θb w n g γ' γ (τ x))) hs
  rw [(hf s).deriv, (hc s).deriv] at e
  have e' : ((deriv τ s, (0 : ℝ)) : ℝ × ℝ) = deriv τ s • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [e, e', map_smul]

/-- The velocity of a core which is the core of a standard band is normal to the field of the
standard band. -/
theorem inner_canonDir_fderiv_one_zero_of_core_eq {F : ℝ × ℝ → E3} {τ : ℝ → ℝ}
    {γ' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hF : Differentiable ℝ F) (hτ : Differentiable ℝ τ)
    (hγ : IsTwistAngle θa θb γ)
    (h : ∀ s ∈ Icc a b, F (s, 0) = canonBand θa θb w n g γ' (τ s, 0)) {s : ℝ}
    (hs : s ∈ Icc a b) (c : ℝ) :
    inner ℝ (c • canonDir (θa + γ (τ s))) (fderiv ℝ F (s, 0) (1, 0)) = 0 := by
  rw [fderiv_one_zero_eq_of_core_eq hab hF hτ hγ.1 h hs, inner_smul_left, inner_smul_right,
    real_inner_comm, fderiv_canonBand_one_zero_inner hγ (τ s)]
  simp

/-- Where the core of the standard band runs along the axis, the velocity of a core which is
the core of the standard band is vertical. -/
theorem fderiv_one_zero_eq_vertical_of_core_eq {F : ℝ × ℝ → E3} {τ : ℝ → ℝ} {γ' : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hF : Differentiable ℝ F) (hτ : Differentiable ℝ τ)
    (h : ∀ s ∈ Icc a b, F (s, 0) = canonBand θa θb w n g γ' (τ s, 0)) {s : ℝ}
    (hs : s ∈ Icc a b) (h0 : 3 / 8 < τ s) (h1 : τ s < 5 / 8) :
    fderiv ℝ F (s, 0) (1, 0) = !₂[0, 0, deriv τ s * slabStep n] := by
  rw [fderiv_one_zero_eq_of_core_eq (γ := fun _ => 0) hab hF hτ contDiff_const h hs,
    fderiv_canonBand_one_zero_of_mem contDiff_const h0 h1]
  ext k
  fin_cases k <;> simp

end Field

end RelKauffmanCylinder

end Skein

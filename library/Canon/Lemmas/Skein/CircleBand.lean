/-
A concrete framed knot: the cylinder over the unit circle in `ℂ × ℝ`.
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The cylinder over the unit circle

In the thickened plane `ℂ × ℝ` the cylinder `S¹ × [-1, 1]` over the unit circle is an embedded
annulus, the unit circle at height `0` with its vertical framing. It is swept out by the band
`(t, s) ↦ (exp (2πit), s)`, which is a band family in the sense of `Skein.IsBandFamily`. This
gives an explicit framed knot for tests.

## Main definitions and results

* `Skein.CircleBand.curve`: the curve `t ↦ exp (2πit)`.
* `Skein.CircleBand.band`: the band `(t, s) ↦ (exp (2πit), s)`.
* `Skein.CircleBand.isBandFamily_band`: it is a band family.
* `Skein.CircleBand.bandSet_band`: it sweeps out the cylinder `{(z, y) | ‖z‖ = 1 ∧ |y| ≤ 1}`.
* `Skein.CircleBand.image_band_prod`: the image of the strip `ℝ × J` is `S¹ × J`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.CircleBand

/-- The curve `t ↦ exp (2πit)`, running once around the unit circle of `ℂ` for `t` in
`[0, 1]`. -/
noncomputable def curve (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

/-- The curve is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  unfold curve
  have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul h).mul contDiff_const).cexp

/-- The curve has period `1`. -/
theorem periodic_curve : Function.Periodic curve 1 := by
  intro t
  unfold curve
  have h : (2 * Real.pi * (t + 1 : ℝ) * Complex.I : ℂ) =
      2 * Real.pi * t * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Two parameters with the same point on the circle differ by an integer. -/
theorem curve_eq_imp {t t' : ℝ} (h : curve t = curve t') : ∃ k : ℤ, t' = t + k := by
  unfold curve at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
  refine ⟨n, ?_⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h2 : (2 * Real.pi * Complex.I : ℂ) * (t' : ℂ) = (2 * Real.pi * Complex.I : ℂ) * (t + n) := by
    rw [mul_add]
    linear_combination hn
  have h3 : (t' : ℂ) = ((t + n : ℝ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ hpi h2
  exact_mod_cast h3

/-- The points of the curve have norm `1`. -/
theorem norm_curve (t : ℝ) : ‖curve t‖ = 1 := by
  unfold curve
  have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The curve runs through all points of the unit circle. -/
theorem range_curve : range curve = {z : ℂ | ‖z‖ = 1} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_curve t
  · intro hz
    have hz' : ‖z‖ = 1 := hz
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    unfold curve
    have h : (2 * Real.pi * (Complex.arg z / (2 * Real.pi) : ℝ) * Complex.I : ℂ) =
        (Complex.arg z : ℂ) * Complex.I := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    rw [h]
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz'] at h1
    simpa using h1

/-- The derivative of the curve. -/
theorem hasDerivAt_curve (t : ℝ) :
    HasDerivAt curve (curve t * (2 * Real.pi * Complex.I)) t := by
  unfold curve
  have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s * Complex.I : ℂ)) (2 * Real.pi * Complex.I)
      t := by
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h3 := (h2.const_mul (2 * (Real.pi : ℂ))).mul_const Complex.I
    simpa using h3
  exact h1.cexp

/-- The curve is an immersion. -/
theorem mfderiv_curve_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) curve t ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  have h1 : deriv curve t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [(hasDerivAt_curve t).deriv] at h1
  have h2 : curve t ≠ 0 := by
    intro h
    have := norm_curve t
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  exact mul_ne_zero h2 h3 h1

/-- The band `(t, s) ↦ (exp (2πit), s)` in `ℂ × ℝ`: the vertical band of half-height `1` over
the unit circle at height `0`. -/
noncomputable def band : ℝ × ℝ → ℂ × ℝ := verticalBand curve (fun _ => 0) 1

/-- The value of the band. -/
theorem band_apply (t s : ℝ) : band (t, s) = (curve t, s) := by
  simp [band, verticalBand]

/-- The band over the unit circle is a family of one band: an embedded annulus in `ℂ × ℝ`. -/
theorem isBandFamily_band :
    IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => band := by
  refine isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => curve) (m := fun _ => 0)
    (r := fun _ => 1) (fun _ => one_pos) (fun _ => contMDiff_iff_contDiff.2 contDiff_curve)
    (fun _ => periodic_curve) (fun _ t => mfderiv_curve_ne_zero t)
    (fun _ t t' h => curve_eq_imp h) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ t => ?_)
  exact BoundarylessManifold.isInteriorPoint

/-- The image of a strip `ℝ × J` under the band is the product of the unit circle with `J`. -/
theorem image_band_prod (J : Set ℝ) :
    band '' (univ ×ˢ J) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ x.2 ∈ J} := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    rw [band_apply]
    exact ⟨norm_curve t, hs⟩
  · rintro ⟨h1, h2⟩
    have h3 : x.1 ∈ range curve := by
      rw [range_curve]
      exact h1
    obtain ⟨t, ht⟩ := h3
    exact ⟨(t, x.2), ⟨mem_univ _, h2⟩, by rw [band_apply, ht]⟩

/-- The band over the unit circle sweeps out the cylinder `S¹ × [-1, 1]`. -/
theorem bandSet_band :
    bandSet (fun _ : Fin 1 => band) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} := by
  have h := image_band_prod {s | |s| ≤ 1}
  simp only [mem_ofPred_eq] at h
  rw [← h]
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨0, s, t, ht, rfl⟩

end Skein.CircleBand

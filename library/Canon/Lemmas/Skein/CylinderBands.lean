/-
Round cylinders over the unit circle of the plane as a family of bands.
-/
import Canon.Lemmas.Skein.VerticalBand
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Round cylinders as bands

The vertical bands over the unit circle of the plane, at constant heights, are round cylinders
in the thickened plane `(ℝ × ℝ) × ℝ`.  This file proves, spelled out and for an arbitrary set of
widths, the conditions which make a family of such cylinders a system of pairwise disjoint
embedded annuli: each map is smooth, has period `1` along the circle, has injective differential,
the maps are injective up to the period, their images are disjoint when their heights are, and
all their points are interior points.  It serves as a concrete family of bands.

## Main definitions and results

* `Skein.unitCircleCurve`: the unit circle of the plane as a closed curve of period `1`.
* `Skein.bandConditions_cylinders`: the band conditions for round cylinders at separated heights.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- The unit circle of the plane as a closed curve of period `1`, traversed counterclockwise
starting from the point `(1, 0)`. -/
noncomputable def unitCircleCurve (s : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))

theorem contDiff_unitCircleCurve : ContDiff ℝ ∞ unitCircleCurve := by
  unfold unitCircleCurve
  fun_prop

theorem unitCircleCurve_add_one (s : ℝ) : unitCircleCurve (s + 1) = unitCircleCurve s := by
  simp [unitCircleCurve, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Two parameters give the same point of the unit circle exactly when they differ by an
integer. -/
theorem unitCircleCurve_eq_iff {s s' : ℝ} :
    unitCircleCurve s = unitCircleCurve s' ↔ ∃ k : ℤ, s' = s + k := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    simp only [unitCircleCurve, Prod.mk.injEq] at h
    have h1 : ((2 * Real.pi * s' : ℝ) : Real.Angle) = (2 * Real.pi * s : ℝ) :=
      Real.Angle.cos_sin_inj h.1.symm h.2.symm
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    refine ⟨k, ?_⟩
    have : 2 * Real.pi * (s' - s) = 2 * Real.pi * k := by linarith
    linarith [mul_left_cancel₀ hpi this]
  · rintro ⟨k, rfl⟩
    simp only [unitCircleCurve, Prod.mk.injEq]
    rw [show 2 * Real.pi * (s + k) = 2 * Real.pi * s + k * (2 * Real.pi) by ring]
    exact ⟨(Real.cos_add_int_mul_two_pi _ k).symm, (Real.sin_add_int_mul_two_pi _ k).symm⟩

/-- The unit circle curve sweeps out the unit circle. -/
theorem range_unitCircleCurve : range unitCircleCurve = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} := by
  ext ⟨x, y⟩
  simp only [mem_range, mem_ofPred_eq, unitCircleCurve, Prod.mk.injEq]
  constructor
  · rintro ⟨s, rfl, rfl⟩
    exact Real.cos_sq_add_sin_sq _
  · intro hxy
    have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hxy, Real.sqrt_one]
    have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    refine ⟨Complex.arg ⟨x, y⟩ / (2 * Real.pi), ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hpi, Complex.cos_arg h0, hn, div_one]
    · rw [mul_div_cancel₀ _ hpi, Complex.sin_arg, hn, div_one]

/-- The velocity of the unit circle curve vanishes nowhere. -/
theorem mfderiv_unitCircleCurve_ne_zero (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) unitCircleCurve s ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  have hd : HasDerivAt unitCircleCurve
      (-Real.sin (2 * Real.pi * s) * (2 * Real.pi), Real.cos (2 * Real.pi * s) * (2 * Real.pi))
      s := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    exact HasDerivAt.prodMk ((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s h1)
      ((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h1)
  have h2 : deriv unitCircleCurve s = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [hd.deriv] at h2
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg Prod.snd h2
  simp only [Prod.fst_zero, Prod.snd_zero] at h3 h4
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hs : Real.sin (2 * Real.pi * s) = 0 := by
    have h5 := (mul_eq_zero.1 h3).resolve_right hpi
    linarith
  have hc : Real.cos (2 * Real.pi * s) = 0 := (mul_eq_zero.1 h4).resolve_right hpi
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [hs, hc] at this
  norm_num at this

/-- The band conditions for a family of round cylinders.  The maps
`(s, t) ↦ (unitCircleCurve s, m i + r * t)` with `r ≠ 0`, restricted to widths `t` in a set `W`,
are smooth, have period `1` in `s`, have injective differentials, take a common value only for
the same index, the same `t` and parameters `s` differing by an integer, and take values in the
interior, provided cylinders with different indices occupy disjoint sets of heights. -/
theorem bandConditions_cylinders {κ : Type*} (m : κ → ℝ) {r : ℝ} (hr : r ≠ 0) {W : Set ℝ}
    (hsep : ∀ i j, ∀ t ∈ W, ∀ t' ∈ W, m i + r * t = m j + r * t' → i = j) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (verticalBand unitCircleCurve (fun _ => m i) r)) ∧
      (∀ i s t, verticalBand unitCircleCurve (fun _ => m i) r (s + 1, t) =
        verticalBand unitCircleCurve (fun _ => m i) r (s, t)) ∧
      (∀ i s t, t ∈ W → Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
          (verticalBand unitCircleCurve (fun _ => m i) r) (s, t))) ∧
      (∀ i j s t s' t', t ∈ W → t' ∈ W →
        verticalBand unitCircleCurve (fun _ => m i) r (s, t) =
          verticalBand unitCircleCurve (fun _ => m j) r (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ W → (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).IsInteriorPoint
        (verticalBand unitCircleCurve (fun _ => m i) r (s, t)) := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ unitCircleCurve :=
    contMDiff_iff_contDiff.2 contDiff_unitCircleCurve
  refine ⟨fun i => contMDiff_verticalBand hsmooth contDiff_const r, fun i s t => ?_,
    fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t _ => ?_⟩
  · exact verticalBand_add_period unitCircleCurve_add_one (fun _ => rfl) r s t
  · exact mfderiv_verticalBand_injective hr (hsmooth.mdifferentiableAt (by simp))
      (differentiableAt_const _) (mfderiv_unitCircleCurve_ne_zero s)
  · obtain ⟨h1, h2⟩ := verticalBand_eq_iff.1 h
    obtain rfl := hsep i j t ht t' ht' h2
    exact ⟨rfl, mul_left_cancel₀ hr (add_left_cancel h2), unitCircleCurve_eq_iff.1 h1⟩
  · exact BoundarylessManifold.isInteriorPoint

end Skein

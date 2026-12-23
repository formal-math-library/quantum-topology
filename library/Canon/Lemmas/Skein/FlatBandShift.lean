/-
The flat annulus around the unit circle, with its width parametrised off centre.
-/
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.CableInvariance

/-!
# The flat annulus with another centre line

The flat annulus `1 / 2 ≤ ‖z‖ ≤ 3 / 2` of the plane is swept out by the band
`Skein.CircleBand.flat`, whose centre line is the unit circle.  Composing with an increasing
bijection of the width `[-1, 1]` that moves `0` gives another band sweeping out the same annulus,
whose centre line is another concentric circle.  So an annulus, as a set, has many centre lines.

## Main definitions and results

* `Skein.CircleBand.widthShift`: the function `(s, t) ↦ t + 2 / 5 * (1 - t ^ 2)`, which maps
  `[-1, 1]` onto itself increasingly and sends `0` to `2 / 5`.
* `Skein.CircleBand.isBandFamily_flat_widthShift`: the band `(s, t) ↦ flat (s, widthShift (s, t))`
  is a band family of the plane.
* `Skein.CircleBand.bandSet_flat_widthShift`: it sweeps out the same annulus as `flat`.
* `Skein.CircleBand.range_flat_widthShift_zero`: its centre line is the circle of radius `6 / 5`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.CircleBand

/-- A reparametrisation of the width `[-1, 1]` of a band: the function
`(s, t) ↦ t + 2 / 5 * (1 - t ^ 2)`, increasing in `t` on `[-1, 1]`, fixing `-1` and `1` and
sending `0` to `2 / 5`. -/
noncomputable def widthShift (p : ℝ × ℝ) : ℝ := p.2 + 2 / 5 * (1 - p.2 ^ 2)

/-- The shift sends the middle `0` of the width to `2 / 5`. -/
theorem widthShift_zero (s : ℝ) : widthShift (s, 0) = 2 / 5 := by
  simp [widthShift]

/-- The shift maps the width `[-1, 1]` into itself. -/
theorem abs_widthShift_le {s t : ℝ} (ht : |t| ≤ 1) : |widthShift (s, t)| ≤ 1 := by
  have h := abs_le.1 ht
  simp only [widthShift]
  exact abs_le.2 ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩

/-- The shift is smooth. -/
theorem contDiff_widthShift : ContDiff ℝ ∞ widthShift := by
  unfold widthShift
  fun_prop

/-- The derivative of the shift in the width variable. -/
theorem fderiv_widthShift (s t : ℝ) : fderiv ℝ widthShift (s, t) (0, 1) = 1 - 4 / 5 * t := by
  have h : HasFDerivAt widthShift
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (2 / 5 : ℝ) • (-((2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (s, t) := by
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_snd
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2) ((2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, t) := by
      have := h2.pow 2
      simpa using this
    have h4 : HasFDerivAt (fun p : ℝ × ℝ => 2 / 5 * (1 - p.2 ^ 2))
        ((2 / 5 : ℝ) • (-((2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, t) :=
      (h3.const_sub 1).const_mul (2 / 5)
    exact h2.add h4
  rw [h.fderiv]
  simp
  ring

/-- The flat annulus with its width reparametrised by the shift is a band family of the plane. -/
theorem isBandFamily_flat_widthShift :
    IsBandFamily 𝓘(ℝ, ℂ) (fun (_ : Fin 1) (p : ℝ × ℝ) => flat (p.1, widthShift p)) :=
  isBandFamily_flat.comp_fibre (ψ := fun _ => widthShift) (fun _ => contDiff_widthShift)
    (fun _ s t => rfl) (fun _ s t ht => abs_widthShift_le ht) fun _ s t ht => by
      rw [fderiv_widthShift]
      linarith [(abs_le.1 ht).2]

/-- The reparametrised band sweeps out the same annulus as the flat band. -/
theorem bandSet_flat_widthShift :
    bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => flat (p.1, widthShift p)) =
      bandSet (fun _ : Fin 1 => flat) := by
  ext z
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, widthShift (s, t), abs_widthShift_le ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    have hcont : ContinuousOn (fun x : ℝ => widthShift (s, x)) (Icc (-1) 1) := by
      unfold widthShift
      fun_prop
    have hmem : t ∈ Icc (widthShift (s, -1)) (widthShift (s, 1)) := by
      simp only [widthShift]
      constructor <;> norm_num <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hmem
    exact ⟨i, s, x, abs_le.2 hx, by simp only [hxt]⟩

/-- The centre line of the reparametrised band is the circle of radius `6 / 5`. -/
theorem range_flat_widthShift_zero :
    (range fun s : ℝ => flat (s, widthShift (s, 0))) = {z : ℂ | ‖z‖ = 6 / 5} := by
  ext z
  simp only [mem_range, mem_ofPred_eq, widthShift_zero]
  constructor
  · rintro ⟨s, rfl⟩
    rw [norm_flat (by rw [abs_of_nonneg] <;> norm_num)]
    norm_num
  · intro hz
    have hmem : (((6 / 5 : ℝ)⁻¹ : ℝ) : ℂ) * z ∈ range curve := by
      rw [range_curve, mem_ofPred_eq, norm_mul, Complex.norm_real, hz]
      norm_num
    obtain ⟨s, hs⟩ := hmem
    refine ⟨s, ?_⟩
    rw [flat, hs]
    push_cast
    rw [← mul_assoc]
    norm_num

end Skein.CircleBand

/-
The two detours around a point of the plane are different arcs.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCrossing
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarDetours

/-!
# The detours as arcs

In the plane with the marked points `0`, `1/2` and `1` the sheared segments from `0` to `1` are
arcs, and the one above `1/2` and the one below it are different arcs.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedSurface.PlanarCurves

/-- The detours from `0` to `1` on either side of `1/2` are arcs. -/
theorem isSimpleArcCurve_detour (c : ℝ) (hc : c ≠ 0) : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour c) := by
  have hp : ∀ t : unitInterval, (shear c (segmentPath 0 1 t)).re = t ∧
      (shear c (segmentPath 0 1 t)).im = c * Real.sin (Real.pi * t) := fun t => by
    constructor <;> simp [shear, segmentPath]
  refine ⟨⟨shear c ∘ segmentPath 0 1, (shear c).continuous.comp (continuous_segmentPath 0 1),
    range_comp _ _, ?_, ?_, fun s t h => Or.inl ?_, fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩, ?_⟩
  · have h : shear c (segmentPath 0 1 0) = 0 := by apply Complex.ext <;> simp [hp]
    rw [Function.comp_apply, h]
    simp [detourMarks]
  · have h : shear c (segmentPath 0 1 1) = 1 := by apply Complex.ext <;> simp [hp]
    rw [Function.comp_apply, h]
    simp [detourMarks]
  · exact Subtype.ext ((hp s).1.symm.trans ((congrArg Complex.re h).trans (hp t).1))
  · have ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := ⟨lt_of_le_of_ne t.2.1 fun e => n0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => n1 (Subtype.ext e)⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by nlinarith [Real.pi_pos, ht.2])
    have him : (shear c (segmentPath 0 1 t)).im ≠ 0 := (hp t).2 ▸ mul_ne_zero hc hs.ne'
    simp [detourMarks] at hm
    rcases hm with hm | hm | hm <;> simp [hm] at him
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact notMem_empty _
  rintro ⟨e, hec, hei, -, hsup, -⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty] at hsup
  refine PlanarCrossing.not_circle_subset_realSegment zero_lt_one
    ((shear c).symm.continuous.comp hec) (fun u hu v _ huv => ?_) ?_
  · rcases hei u v ((shear c).symm.injective huv) with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h
    · simp [h] at hu
    · simp [h] at hu
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hsup ⟨z, hz, rfl⟩
    simpa [← hxe] using hx

/-- The detour above `1/2` and the detour below it are different arcs. -/
theorem mk_detour_ne (h : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour 1))
    (h' : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour (-1))) : Arc.mk _ h ≠ Arc.mk _ h' := fun e =>
  let inv : Arc 𝓘(ℝ, ℂ) detourMarks → Prop :=
    Quot.lift (fun C => PassesAbove C.1) fun C C' hiso => by
      obtain ⟨φ, hφ, hφ0, hfix, hCC⟩ := hiso
      rw [← hCC]
      exact propext (passesAbove_image_iff φ hφ hφ0 hfix _).symm
  not_passesAbove_detour ((congrArg inv e).mp passesAbove_detour)

end MarkedSurface.PlanarCurves

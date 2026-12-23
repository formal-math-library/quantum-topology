import Canon.NumberTheory.BinaryQuadraticForm.Basic

namespace BinaryQuadraticFormWidening

open BinaryQuadraticForm QuadraticMap

/-- `[2, 2, 2]` has `A = 2 > 0` and discriminant `4 − 16 = −12 < 0`.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-the-point-zq-in-h-attached-to-a-quadratic-form. -/
theorem coeffs_mk_two_two_two :
    (mk (2 : ℤ) 2 2).coeffA = 2 ∧ (mk (2 : ℤ) 2 2).coeffB = 2 ∧ (mk (2 : ℤ) 2 2).coeffC = 2 ∧
      (mk (2 : ℤ) 2 2).discr = -12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [discr, coeffA, coeffB, coeffC, discrim, mk_apply, polar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply] <;> norm_num

/-- `z_{[2,2,2]} = (−2 + i√12)/4 = ρ = (−1 + i√3)/2`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-the-point-zq-in-h-attached-to-a-quadratic-form. -/
theorem upperHalfPlanePoint_mk_two_two_two (hA : 0 < (mk (2 : ℤ) 2 2).coeffA)
    (hD : (mk (2 : ℤ) 2 2).discr < 0) :
    upperHalfPlanePoint (mk 2 2 2) hA hD = UpperHalfPlane.ρ := by
  obtain ⟨ha, hb, -, hd⟩ := coeffs_mk_two_two_two
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  apply UpperHalfPlane.ext
  change (((-(mk (2 : ℤ) 2 2).coeffB / (2 * (mk (2 : ℤ) 2 2).coeffA) : ℝ) : ℂ) +
    ((Real.sqrt (-(mk (2 : ℤ) 2 2).discr) / (2 * (mk (2 : ℤ) 2 2).coeffA) : ℝ) : ℂ) *
      Complex.I) = _
  rw [ha, hb, hd]
  norm_num [Complex.ext_iff, UpperHalfPlane.ρ, h12]
  ring

/-- The assumption `Q ∈ Q_D` fails for `[2, 2, 2]`, for every `D`: it is not primitive.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-the-point-zq-in-h-attached-to-a-quadratic-form. -/
theorem mk_two_two_two_not_mem (D : ℤ) :
    ¬ (mk (2 : ℤ) 2 2).IsPrimitive ∧ mk (2 : ℤ) 2 2 ∉ primitivePosDefForms D := by
  obtain ⟨ha, hb, hc, -⟩ := coeffs_mk_two_two_two
  have hp : ¬ (mk (2 : ℤ) 2 2).IsPrimitive := by
    rw [IsPrimitive, ha, hb, hc]; decide
  exact ⟨hp, fun h => hp h.2.2⟩

end BinaryQuadraticFormWidening

import Canon.NumberTheory.BinaryQuadraticForm.Basic

namespace BinaryQuadraticFormWidening

open BinaryQuadraticForm QuadraticMap

/-- Over `ℤᵒᵈ`, `[−1, 0, −2]` is reduced: in the reversed order `−A = 1 < 0 = B`, `B = 0 ≤ −1 = A`
and `A = −1 < −2 = C`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
equation (5).
Catalogue: nt-def-reduced-binary-quadratic-form. -/
theorem isReduced_mk_neg_one_zero_neg_two_orderDual :
    (mk (-1 : ℤᵒᵈ) 0 (-2)).IsReduced := by
  have ha : (mk (-1 : ℤᵒᵈ) 0 (-2)).coeffA = -1 := by
    simp only [coeffA, mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hb : (mk (-1 : ℤᵒᵈ) 0 (-2)).coeffB = 0 := by
    simp only [coeffB, polar, mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply]
    norm_num
  have hc : (mk (-1 : ℤᵒᵈ) 0 (-2)).coeffC = -2 := by
    simp only [coeffC, mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [BinaryQuadraticForm.IsReduced, ha, hb, hc]
  left
  exact ⟨(by decide : (0 : ℤ) < 1), (by decide : (-1 : ℤ) ≤ 0), (by decide : (-2 : ℤ) < -1)⟩

/-- The print's regime fails for `[−1, 0, −2]` over `ℤᵒᵈ`: its discriminant `−8` is not negative
in the reversed order (so the form is not definite in Milne's sense there), and `ℤᵒᵈ` is not a
strictly ordered ring, as `ℤ` and `ℝ` are.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Bartel, Binary quadratic forms (LMS Undergraduate Summer School 2022), Definition 3.2.
Catalogue: nt-def-reduced-binary-quadratic-form. -/
theorem not_discr_neg_orderDual :
    ¬ (mk (-1 : ℤᵒᵈ) 0 (-2)).discr < 0 ∧ ¬ IsStrictOrderedRing ℤᵒᵈ := by
  have hD : (mk (-1 : ℤᵒᵈ) 0 (-2)).discr = -8 := by
    simp only [discr, coeffA, coeffB, coeffC, discrim, mk_apply, polar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hD]
    exact (by decide : ¬ (0 : ℤ) < -8)
  · intro h
    have h01 : (0 : ℤᵒᵈ) ≤ 1 := h.toZeroLEOneClass.zero_le_one
    exact absurd (show (1 : ℤ) ≤ 0 from h01) (by decide)

/-- Degenerate: over `ℤ` the zero form `[0, 0, 0]` is reduced (`0 ≤ B ≤ A = C`), is not definite
(`Δ = 0`) and lies in no `Q_D` (it is not positive definite).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
equation (5).
Catalogue: nt-def-reduced-binary-quadratic-form. -/
theorem isReduced_mk_zero (D : ℤ) :
    (mk (0 : ℤ) 0 0).IsReduced ∧ ¬ (mk (0 : ℤ) 0 0).IsDefinite ∧
      mk (0 : ℤ) 0 0 ∉ primitivePosDefForms D := by
  have ha : (mk (0 : ℤ) 0 0).coeffA = 0 := by simp [coeffA]
  have hb : (mk (0 : ℤ) 0 0).coeffB = 0 := by simp [coeffB, polar]
  have hc : (mk (0 : ℤ) 0 0).coeffC = 0 := by simp [coeffC]
  refine ⟨?_, ?_, ?_⟩
  · rw [BinaryQuadraticForm.IsReduced, ha, hb, hc]
    right
    exact ⟨le_rfl, le_rfl, rfl⟩
  · rw [IsDefinite, discr, ha, hb, hc, discrim]
    norm_num
  · rintro ⟨-, hpos, -⟩
    have h := hpos ![1, 0] fun h0 => by simpa using congrFun h0 0
    simp at h

end BinaryQuadraticFormWidening

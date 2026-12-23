import Canon.NumberTheory.GaloisRepresentation.FiniteFlat

noncomputable section

namespace FiniteFlatWidening.MatrixModule

open Matrix.GeneralLinearGroup

/-- `M_ρ = ℚ³` for the scalar `ρ : ℚˣ → GL_3(ℚ)`: the unit `2` sends `(1, 0, 5)` to `(2, 0, 10)`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63 (condition (2.4.1)).
Catalogue: nt-def-good-ordinary-or-semistable-representation-of-g. -/
theorem toRepresentation_scalar_three :
    toRepresentation ℚ (scalar (Fin 3) : ℚˣ →* GL (Fin 3) ℚ) (Units.mk0 2 two_ne_zero) ![1, 0, 5] =
      ![2, 0, 10] := by
  ext i
  have h : ∀ j, toRepresentation ℚ (scalar (Fin 3) : ℚˣ →* GL (Fin 3) ℚ)
      (Units.mk0 2 two_ne_zero) ![1, 0, 5] j = 2 * ![(1 : ℚ), 0, 5] j := fun j => by
    simp [toRepresentation, scalar, Matrix.mulVec_diagonal]
  rw [h]
  fin_cases i <;> norm_num

/-- The witness fails the source's standing assumption: its `ρ` takes values in `GL_n` with
`n = 3`, and the source's `M_ρ` is built for `GL_2` alone.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63 (condition (2.4.1)).
Catalogue: nt-def-good-ordinary-or-semistable-representation-of-g. -/
theorem card_fin_three_ne_two : Fintype.card (Fin 3) ≠ 2 := by
  decide

/-- The printed size given back: `M_ρ = ℚ²` for the scalar `ρ : ℚˣ → GL_2(ℚ)`; the unit `2`
sends `(1, 5)` to `(2, 10)`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63 (condition (2.4.1)).
Catalogue: nt-def-good-ordinary-or-semistable-representation-of-g. -/
theorem toRepresentation_scalar_two :
    toRepresentation ℚ (scalar (Fin 2) : ℚˣ →* GL (Fin 2) ℚ) (Units.mk0 2 two_ne_zero) ![1, 5] =
      ![2, 10] := by
  ext i
  have h : ∀ j, toRepresentation ℚ (scalar (Fin 2) : ℚˣ →* GL (Fin 2) ℚ)
      (Units.mk0 2 two_ne_zero) ![1, 5] j = 2 * ![(1 : ℚ), 5] j := fun j => by
    simp [toRepresentation, scalar, Matrix.mulVec_diagonal]
  rw [h]
  fin_cases i <;> norm_num

end FiniteFlatWidening.MatrixModule

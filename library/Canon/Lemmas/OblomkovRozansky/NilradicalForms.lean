import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Exterior algebra model of the Chevalley–Eilenberg forms of upper triangular nilpotent matrices

The exterior algebra on the coordinates dual to the matrix units above the diagonal, in `ι` copies,
with the differential that the brackets of the matrix units induce.  It is the coordinate-free form
of the forms of `Canon/MatrixFactorization/Equivariant`, used for the slice complexes of the
word minor opens.
-/

namespace OblomkovRozansky

open CliffordAlgebra

variable (n : ℕ) (ι : Type)

/-- The positive roots of `GL_n`: the positions above the diagonal. -/
abbrev PosRoot : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The forms on the Lie algebra of `U^ι`: the exterior algebra on its dual, with a coordinate
for each matrix unit. -/
abbrev Forms : Type := ExteriorAlgebra ℂ (ι × PosRoot n → ℂ)

variable {n ι}

/-- The form dual to a matrix unit. -/
noncomputable def xi [DecidableEq ι] (a : ι × PosRoot n) : Forms n ι :=
  ExteriorAlgebra.ι ℂ (Pi.single a 1)

/-- The contraction of forms with a matrix unit. -/
noncomputable def contraction (a : ι × PosRoot n) : Module.End ℂ (Forms n ι) :=
  contractLeft (LinearMap.proj a)

/-- The Chevalley–Eilenberg differential on the forms: the odd derivation that sends the form dual
to `E_ik` to `-∑ ξ_ij ξ_jk` over `i < j < k`, in each copy. -/
noncomputable def formsDifferential [Fintype ι] [DecidableEq ι] : Module.End ℂ (Forms n ι) :=
  -∑ c : ι, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if h : i < j ∧ j < k then
      (LinearMap.mulLeft ℂ (xi (c, ⟨(i, j), h.1⟩) * xi (c, ⟨(j, k), h.2⟩))) ∘ₗ
        contraction (c, ⟨(i, k), h.1.trans h.2⟩)
    else 0

/-- The forms dual to matrix units anticommute. -/
theorem xi_mul_xi [DecidableEq ι] (a b : ι × PosRoot n) : xi a * xi b = -(xi b * xi a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- The differential kills scalars. -/
@[simp]
theorem formsDifferential_one [Fintype ι] [DecidableEq ι] :
    formsDifferential (1 : Forms n ι) = 0 := by
  simp only [formsDifferential, LinearMap.neg_apply, LinearMap.sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  split <;> simp [contraction]

end OblomkovRozansky

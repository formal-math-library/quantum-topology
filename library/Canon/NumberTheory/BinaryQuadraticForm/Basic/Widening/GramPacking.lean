import Canon.NumberTheory.BinaryQuadraticForm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace BinaryQuadraticFormWidening

open BinaryQuadraticForm QuadraticMap

/-- Degenerate: on the real line the pair `f₁ = 1`, `f₂ = 2` has the form `[1, 4, 4]`, that is
`(x + 2y)²`, of discriminant `0`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-con-quadratic-form-and-packing-density-of-a-planar-lattice. -/
theorem gramForm_one_two :
    gramForm (![1, 2] : Fin 2 → ℝ) = mk 1 4 4 ∧ (gramForm (![1, 2] : Fin 2 → ℝ)).discr = 0 := by
  have hg : gramForm (![1, 2] : Fin 2 → ℝ) = mk 1 4 4 := by
    rw [gramForm]
    norm_num [RCLike.inner_apply]
  refine ⟨hg, ?_⟩
  rw [hg]
  simp only [discr, coeffA, coeffB, coeffC, discrim, mk_apply, polar, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.add_apply]
  norm_num

/-- The linear independence assumption fails for `1, 2` on the real line: the pair is
linearly dependent over `ℝ`, as `2 · 1 − 1 · 2 = 0`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-con-quadratic-form-and-packing-density-of-a-planar-lattice. -/
theorem not_linearIndependent_one_two : ¬ LinearIndependent ℝ (![1, 2] : Fin 2 → ℝ) := by
  rw [LinearIndependent.pair_iff]
  intro h
  have := (h 2 (-1) (by norm_num)).1
  norm_num at this

/-- Junk value: the indefinite `x² − y²` (`Δ = 4`) has packing invariant `0`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-con-quadratic-form-and-packing-density-of-a-planar-lattice. -/
theorem packingInvariant_mk_one_zero_neg_one_eq_zero :
    packingInvariant (mk (1 : ℝ) 0 (-1)) = 0 := by
  have h : (mk (1 : ℝ) 0 (-1)).discr = 4 := by
    simp only [discr, coeffA, coeffB, coeffC, discrim, mk_apply, polar]
    norm_num
  rw [packingInvariant, h, Real.sqrt_eq_zero'.2 (by norm_num), div_zero]

/-- The assumption ⸤`q` definite⸥ fails for `x² − y²`: its discriminant `4` is not negative.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847.
Catalogue: nt-con-quadratic-form-and-packing-density-of-a-planar-lattice. -/
theorem not_isDefinite_mk_one_zero_neg_one : ¬ (mk (1 : ℝ) 0 (-1)).IsDefinite := by
  simp only [IsDefinite, discr, coeffA, coeffB, coeffC, discrim, mk_apply, polar]
  norm_num

end BinaryQuadraticFormWidening

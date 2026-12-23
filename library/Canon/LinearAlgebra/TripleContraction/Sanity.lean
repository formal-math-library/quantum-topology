import Canon.LinearAlgebra.TripleContraction
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for the contraction of the third exterior power

The value on a product of three vectors, the factor two for an alternating form, the vanishing for
a symmetric form, naturality under the maps that preserve the form, and the values on the vectors
of a symplectic basis, and Morita's formula `C(ω ∧ x) = 2(g - 1) x` in every genus.
-/

noncomputable section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem tripleContraction_apply_ιMulti (Q : LinearMap.BilinForm R M) (v : Fin 3 → M) :
    tripleContraction Q (ιMulti R 3 v) =
      (Q (v 0) (v 1) - Q (v 1) (v 0)) • v 2 + (Q (v 1) (v 2) - Q (v 2) (v 1)) • v 0 +
        (Q (v 2) (v 0) - Q (v 0) (v 2)) • v 1 := by
  simp [tripleContraction, tripleContractionMap]

/-- For an alternating form the map is twice the cyclic sum of the contractions. -/
theorem tripleContraction_apply_of_isAlt {Q : LinearMap.BilinForm R M} (hQ : Q.IsAlt)
    (a b c : M) :
    tripleContraction Q (ιMulti R 3 ![a, b, c]) =
      (2 : R) • (Q a b • c + Q b c • a + Q c a • b) := by
  have h := fun x y : M => (LinearMap.BilinForm.IsAlt.neg_eq hQ x y).symm
  rw [tripleContraction_apply_ιMulti]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [h a b, h b c, h c a]
  module

/-- For an alternating form, where two is invertible, half the map is the cyclic sum of the
contractions. -/
theorem invOf_two_smul_tripleContraction [Invertible (2 : R)] {Q : LinearMap.BilinForm R M}
    (hQ : Q.IsAlt) (a b c : M) :
    ⅟(2 : R) • tripleContraction Q (ιMulti R 3 ![a, b, c]) =
      Q a b • c + Q b c • a + Q c a • b := by
  rw [tripleContraction_apply_of_isAlt hQ, smul_smul, invOf_mul_self, one_smul]

/-- A symmetric form contracts to zero. -/
theorem tripleContraction_of_isSymm {Q : LinearMap.BilinForm R M} (hQ : Q.IsSymm) :
    tripleContraction Q = 0 := by
  refine linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp [tripleContraction_apply_ιMulti, hQ.eq]

/-- The contraction commutes with the linear maps that preserve the form. -/
theorem tripleContraction_map {Q : LinearMap.BilinForm R M} {f : M →ₗ[R] M}
    (hf : ∀ x y, Q (f x) (f y) = Q x y) (v : Fin 3 → M) :
    tripleContraction Q (ιMulti R 3 (f ∘ v)) = f (tripleContraction Q (ιMulti R 3 v)) := by
  simp [tripleContraction_apply_ιMulti, hf]

/-- In a symplectic plane plus a third vector `a ∧ b ∧ c` goes to `2 c`, and not to `c`. -/
theorem tripleContraction_example :
    tripleContraction
        (Matrix.toBilin' !![(0 : ℤ), 1, 0; -1, 0, 0; 0, 0, 0])
        (ιMulti ℤ 3 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]) = ![0, 0, 2] := by
  rw [tripleContraction_apply_ιMulti]
  ext i
  fin_cases i <;> simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_three]

/-- The third basis vector in the middle gives the opposite sign. -/
theorem tripleContraction_example_swap :
    tripleContraction
        (Matrix.toBilin' !![(0 : ℤ), 1, 0; -1, 0, 0; 0, 0, 0])
        (ιMulti ℤ 3 ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]) = ![0, 0, -2] := by
  rw [tripleContraction_apply_ιMulti]
  ext i
  fin_cases i <;> simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_three]

/-- The values on a symplectic basis `a₁, b₁, a₂, b₂` of genus two: `a₁ ∧ b₁ ∧ a₂` goes to
`2 a₂`, `a₁ ∧ b₁ ∧ b₂` to `2 b₂` and `a₁ ∧ a₂ ∧ b₂` to `2 a₁`. -/
theorem tripleContraction_symplectic_basis :
    let Q := Matrix.toBilin' !![(0 : ℤ), 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
    let e := fun i : Fin 4 => (Pi.single i 1 : Fin 4 → ℤ)
    tripleContraction Q (ιMulti ℤ 3 ![e 0, e 1, e 2]) = (2 : ℤ) • e 2 ∧
      tripleContraction Q (ιMulti ℤ 3 ![e 0, e 1, e 3]) = (2 : ℤ) • e 3 ∧
      tripleContraction Q (ιMulti ℤ 3 ![e 0, e 2, e 3]) = (2 : ℤ) • e 0 := by
  intro Q e
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [tripleContraction_apply_ιMulti]
      ext i
      fin_cases i <;> simp [Q, e, Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_four]

/-- Morita's formula `C(ω ∧ x) = 2(g - 1) x`: if `a i`, `b i` are `g` symplectic pairs spanning
the module, so that every vector is the sum of its components along them, the element
`ω = ∑ i, a i ∧ b i`, wedged with `x`, goes to `2(g - 1) x`. -/
theorem sum_tripleContraction_symplectic {ι : Type*} [Fintype ι] {Q : LinearMap.BilinForm R M}
    (hQ : Q.IsAlt) (a b : ι → M) (hab : ∀ i, Q (a i) (b i) = 1)
    (hsum : ∀ x, ∑ i, (Q x (b i) • a i - Q x (a i) • b i) = x) (x : M) :
    ∑ i, tripleContraction Q (ιMulti R 3 ![a i, b i, x]) =
      ((2 : R) * ((Fintype.card ι : R) - 1)) • x := by
  have h : ∀ i, tripleContraction Q (ιMulti R 3 ![a i, b i, x]) =
      (2 : R) • (x - (Q x (b i) • a i - Q x (a i) • b i)) := fun i => by
    rw [tripleContraction_apply_of_isAlt hQ, hab, ← LinearMap.BilinForm.IsAlt.neg_eq hQ x (b i)]
    module
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.smul_sum, Finset.sum_sub_distrib, hsum,
    Finset.sum_const, Finset.card_univ, mul_smul, sub_smul, one_smul, Nat.cast_smul_eq_nsmul]

/-- The standard symplectic form of genus `g` on `R ^ g × R ^ g`. -/
def standardForm (g : ℕ) : LinearMap.BilinForm R ((Fin g → R) × (Fin g → R)) :=
  LinearMap.mk₂ R (fun p q => ∑ i, (p.1 i * q.2 i - p.2 i * q.1 i))
    (fun p p' q => by simp [add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring)
    (fun c p q => by simp [Finset.mul_sum, mul_sub, mul_assoc])
    (fun p q q' => by simp [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring)
    (fun c p q => by simp [Finset.mul_sum, mul_sub, mul_left_comm])

/-- On the homology of a surface of genus `g`, `C(ω ∧ x) = 2(g - 1) x`. -/
theorem sum_tripleContraction_standardForm (g : ℕ) (x : (Fin g → R) × (Fin g → R)) :
    ∑ i, tripleContraction (standardForm g)
        (ιMulti R 3 ![(Pi.single i 1, 0), (0, Pi.single i 1), x]) =
      ((2 : R) * ((g : R) - 1)) • x := by
  have h := sum_tripleContraction_symplectic (Q := standardForm g)
    (fun p => by simp [standardForm, mul_comm])
    (fun i : Fin g => ((Pi.single i 1 : Fin g → R), (0 : Fin g → R)))
    (fun i : Fin g => ((0 : Fin g → R), (Pi.single i 1 : Fin g → R)))
    (fun i => by simp [standardForm, Pi.single_apply])
    (fun p => by
      ext j <;>
        simp [standardForm, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]) x
  simpa using h

end exteriorPower

end

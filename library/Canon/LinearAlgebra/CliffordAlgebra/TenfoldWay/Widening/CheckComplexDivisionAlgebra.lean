import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

noncomputable section

namespace TenfoldWay.CheckComplexDivisionAlgebra

open CliffordAlgebra

/-- The complex Clifford algebra on `s` generators of square `−1`: the form `−∑ xᵢ²` on
`ℂ^{s}`, the algebra beneath `ComplexDivisionAlgebra s`. -/
abbrev ComplexCliffSquareMinus (s : ZMod 2) : Type :=
  CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ fun _ : Fin s.val => (-1 : ℂ))

/-- The superalgebra `ComplexDivisionAlgebra s` is the complex Clifford algebra on `s` generators
of square `−1` with its grading into even and odd parts. -/
theorem complexDivisionAlgebra_eq (s : ZMod 2) :
    ComplexDivisionAlgebra s =
      { carrier := ComplexCliffSquareMinus s, grading := evenOdd _ } :=
  rfl

/-- The complex Clifford algebra on `s` generators of square `+1`: the form `+∑ xᵢ²` on
`ℂ^{s}`. At `s = 1` its generator squares to `+1`, not to `−1`. -/
abbrev ComplexCliffSquarePlus (s : ZMod 2) : Type :=
  CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ fun _ : Fin s.val => (1 : ℂ))

/-- In a complex algebra that is not trivial, `1 ≠ −1`. -/
theorem one_ne_neg_one_of_nontrivial {A : Type*} [Ring A] [Algebra ℂ A] [Nontrivial A] :
    (1 : A) ≠ -1 := by
  intro h
  have h2 : (2 : ℂ) • (1 : A) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel 1
  have h3 := congrArg (fun y : A => (2 : ℂ)⁻¹ • y) h2
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
    smul_zero] at h3
  exact one_ne_zero h3

/-- Every generator `e_i` of the algebra of `ComplexDivisionAlgebra s` squares to
`−1`.
Catalogue: qt-def-the-type-s-and-the-associated-super-division-algebra-d-s-of. -/
theorem complexDivisionAlgebra_ι_sq (s : ZMod 2) (i : Fin s.val) :
    (ι _ (Pi.single i 1) * ι _ (Pi.single i 1) : ComplexCliffSquareMinus s) = -1 := by
  rw [ι_sq_scalar]
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_neg, map_one]

/-- At `s = 1`, the algebra of `ComplexDivisionAlgebra 1` has an odd element of square
`−1`
(the proof takes the generator as witness).
Catalogue: qt-def-the-type-s-and-the-associated-super-division-algebra-d-s-of. -/
theorem complexDivisionAlgebra_one_odd_sq_neg_one :
    ∃ x ∈ evenOdd (QuadraticMap.weightedSumSquares ℂ fun _ : Fin (1 : ZMod 2).val => (-1 : ℂ)) 1,
      x * x = (-1 : ComplexCliffSquareMinus 1) :=
  ⟨ι _ (Pi.single ⟨0, by decide⟩ 1), ι_mem_evenOdd_one _ _,
    complexDivisionAlgebra_ι_sq 1 ⟨0, by decide⟩⟩

/-- Example: an algebra surjection from the algebra of `ComplexDivisionAlgebra 1` to `ℂ × ℂ`
with `e ↦ (i, −i)`.
Catalogue: qt-def-the-type-s-and-the-associated-super-division-algebra-d-s-of. -/
theorem complexDivisionAlgebra_one_onto_prod :
    ∃ f : ComplexCliffSquareMinus 1 →ₐ[ℂ] ℂ × ℂ, Function.Surjective f ∧
      f (ι _ (Pi.single ⟨0, by decide⟩ 1)) = (Complex.I, -Complex.I) := by
  let L : (Fin (1 : ZMod 2).val → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    LinearMap.smulRight (LinearMap.proj ⟨0, by decide⟩) ((Complex.I, -Complex.I) : ℂ × ℂ)
  have hL : ∀ v, L v * L v = algebraMap ℂ (ℂ × ℂ)
      (QuadraticMap.weightedSumSquares ℂ (fun _ : Fin (1 : ZMod 2).val => (-1 : ℂ)) v) := by
    intro v
    have h1 : (1 : ZMod 2).val = 1 := rfl
    have hs : ∑ x : Fin (1 : ZMod 2).val, v x * v x =
        v ⟨0, by decide⟩ * v ⟨0, by decide⟩ :=
      Finset.sum_eq_single _ (fun j _ hj => absurd (Fin.ext (by have := j.isLt; omega)) hj)
        (fun h => absurd (Finset.mem_univ _) h)
    rw [QuadraticMap.weightedSumSquares_apply]
    ext <;> simp only [LinearMap.coe_smulRight, LinearMap.coe_proj, Function.eval,
      Prod.smul_mk, smul_eq_mul, mul_neg, Prod.mk_mul_mk, neg_mul, neg_neg, one_mul,
      Finset.sum_neg_distrib, Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      L] <;> rw [hs] <;>
      linear_combination (v ⟨0, by decide⟩ * v ⟨0, by decide⟩) * Complex.I_mul_I
  have he : CliffordAlgebra.lift _ ⟨L, hL⟩ (ι _ (Pi.single ⟨0, by decide⟩ 1)) =
      (Complex.I, -Complex.I) := by
    rw [CliffordAlgebra.lift_ι_apply]
    ext <;> simp only [LinearMap.coe_smulRight, LinearMap.coe_proj, Function.eval,
      Pi.single_eq_same, one_smul, L]
  refine ⟨CliffordAlgebra.lift _ ⟨L, hL⟩, fun p => ⟨algebraMap ℂ _ ((p.1 + p.2) / 2) +
    ((p.2 - p.1) * Complex.I / 2) • ι _ (Pi.single ⟨0, by decide⟩ 1), ?_⟩, he⟩
  rw [map_add, map_smul, AlgHom.commutes, he]
  ext
  · simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, map_div₀, RingHom.id_apply,
      Prod.smul_mk, smul_eq_mul, mul_neg, Prod.mk_add_mk]
    linear_combination ((p.2 - p.1) / 2) * Complex.I_mul_I
  · simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, map_div₀, RingHom.id_apply,
      Prod.smul_mk, smul_eq_mul, mul_neg, Prod.mk_add_mk]
    linear_combination ((p.1 - p.2) / 2) * Complex.I_mul_I

/-- In the other sign the generator squares to `+1`, not to `−1`.
Catalogue: qt-def-the-type-s-and-the-associated-super-division-algebra-d-s-of. -/
theorem complexCliffSquarePlus_ι_sq :
    (ι _ (Pi.single ⟨0, by decide⟩ 1) * ι _ (Pi.single ⟨0, by decide⟩ 1) :
      ComplexCliffSquarePlus 1) = 1 ∧
    (ι _ (Pi.single ⟨0, by decide⟩ 1) * ι _ (Pi.single ⟨0, by decide⟩ 1) :
      ComplexCliffSquarePlus 1) ≠ -1 := by
  have h : (ι _ (Pi.single ⟨0, by decide⟩ 1) * ι _ (Pi.single ⟨0, by decide⟩ 1) :
      ComplexCliffSquarePlus 1) = 1 := by
    rw [ι_sq_scalar]
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_one]
  refine ⟨h, ?_⟩
  rw [h]
  exact one_ne_neg_one_of_nontrivial

/-- Separating example: the generator `e` of the algebra of `ComplexDivisionAlgebra 1` squares to
`−1`, and the
generator of the Clifford algebra of `+x²` on `ℂ`, written out here, does not.
Catalogue: qt-def-the-type-s-and-the-associated-super-division-algebra-d-s-of. -/
theorem complexDivisionAlgebra_one_sign_separates :
    (ι _ (Pi.single ⟨0, by decide⟩ 1) * ι _ (Pi.single ⟨0, by decide⟩ 1) :
      ComplexCliffSquareMinus 1) = -1 ∧
    (ι _ (Pi.single ⟨0, by decide⟩ 1) * ι _ (Pi.single ⟨0, by decide⟩ 1) :
      CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ
        fun _ : Fin (1 : ZMod 2).val => (1 : ℂ))) ≠ -1 :=
  ⟨complexDivisionAlgebra_ι_sq 1 ⟨0, by decide⟩, complexCliffSquarePlus_ι_sq.2⟩

end TenfoldWay.CheckComplexDivisionAlgebra

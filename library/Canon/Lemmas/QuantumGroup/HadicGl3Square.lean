/-
The tensor square of the vector representation of the h-adic quantum group of `GL₃`.
-/
import Canon.Lemmas.QuantumGroup.HadicGl3Vector
import Canon.QuantumGroup.HadicWeightRepTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The tensor square of the vector representation of `GL₃`

On the tensor square of `QuantumGroup.HadicWeightRep.gl3Vector` there are vectors on which the
quantum Serre relations have two terms that are not zero and cancel: with `[2] = q + q⁻¹`,
`E_0 v = 0` and `E_0 E_1² v = [2] E_1 E_0 E_1 v ≠ 0` at `v = e_2 ⊗ e_2`, and
`F_1 w = 0` and `F_1 F_0² w = [2] F_0 F_1 F_0 w ≠ 0` at `w = e_0 ⊗ e_0`.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup

namespace HadicWeightRep

/-- The tensor product of two basis vectors of `ℂ⟦X⟧³`. -/
def gl3Pair (a b : Fin 3) : (Fin 3 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 3 → ℂ⟦X⟧) :=
  Pi.single a 1 ⊗ₜ Pi.single b 1

/-- The raising operator moves the basis vector `i + 1` to `i` and kills the others. -/
theorem gl3E_single (i : Fin 2) (a : Fin 3) :
    gl3E i (Pi.single a 1) = if a = i.succ then Pi.single i.castSucc 1 else 0 := by
  rw [gl3E_apply]
  fin_cases i <;> fin_cases a <;> ext b <;> fin_cases b <;> simp

/-- The lowering operator moves the basis vector `i` to `i + 1` and kills the others. -/
theorem gl3F_single (i : Fin 2) (a : Fin 3) :
    gl3F i (Pi.single a 1) = if a = i.castSucc then Pi.single i.succ 1 else 0 := by
  rw [gl3F_apply]
  fin_cases i <;> fin_cases a <;> ext b <;> fin_cases b <;> simp

/-- A Cartan element scales each basis vector by the power at its weight. -/
theorem gl3K_single (μ : Module.Dual ℂ (Fin 3 → ℂ)) (a : Fin 3) :
    gl3K μ (Pi.single a 1) = (hadicPow (μ (Pi.single a 1)) : ℂ⟦X⟧) • Pi.single a 1 := by
  ext b
  by_cases h : b = a
  · subst h
    simp [gl3K_apply]
  · simp [gl3K_apply, h]

/-- The operator `E_i` of the tensor square of the vector representation. -/
def gl3SquareE (i : Fin 2) : Module.End ℂ⟦X⟧ ((Fin 3 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 3 → ℂ⟦X⟧)) :=
  TensorProduct.map (gl3E i) (gl3K (gl3Root i)) + TensorProduct.map 1 (gl3E i)

/-- The operator `F_i` of the tensor square of the vector representation. -/
def gl3SquareF (i : Fin 2) : Module.End ℂ⟦X⟧ ((Fin 3 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 3 → ℂ⟦X⟧)) :=
  TensorProduct.map (gl3F i) 1 + TensorProduct.map (gl3K (-gl3Root i)) (gl3F i)

/-- The operator `E_i` of the tensor square on a product of basis vectors. -/
theorem gl3SquareE_pair (i : Fin 2) (a b : Fin 3) :
    gl3SquareE i (gl3Pair a b) =
      (if a = i.succ then (hadicPow (gl3Root i (Pi.single b 1)) : ℂ⟦X⟧) • gl3Pair i.castSucc b
        else 0) + if b = i.succ then gl3Pair a i.castSucc else 0 := by
  show (gl3E i (Pi.single a 1)) ⊗ₜ[ℂ⟦X⟧] (gl3K (gl3Root i) (Pi.single b 1)) +
    (Pi.single a 1 : Fin 3 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (gl3E i (Pi.single b 1)) = _
  rw [gl3E_single, gl3E_single, gl3K_single, TensorProduct.tmul_smul]
  congr 1 <;> split_ifs <;> simp [gl3Pair]

/-- The operator `F_i` of the tensor square on a product of basis vectors. -/
theorem gl3SquareF_pair (i : Fin 2) (a b : Fin 3) :
    gl3SquareF i (gl3Pair a b) =
      (if a = i.castSucc then gl3Pair i.succ b else 0) + if b = i.castSucc then
        (hadicPow (-gl3Root i (Pi.single a 1)) : ℂ⟦X⟧) • gl3Pair a i.succ else 0 := by
  show (gl3F i (Pi.single a 1)) ⊗ₜ[ℂ⟦X⟧] (Pi.single b 1 : Fin 3 → ℂ⟦X⟧) +
    (gl3K (-gl3Root i) (Pi.single a 1)) ⊗ₜ[ℂ⟦X⟧] (gl3F i (Pi.single b 1)) = _
  rw [gl3F_single, gl3F_single, gl3K_single, ← TensorProduct.smul_tmul', LinearMap.neg_apply]
  congr 1 <;> split_ifs <;> simp [gl3Pair]

/-- A multiple of a basis pair plus another basis pair is not zero. -/
theorem gl3Pair_add_smul_ne_zero (c : ℂ⟦X⟧) {a b a' b' : Fin 3} (h : (a, b) ≠ (a', b')) :
    c • gl3Pair a b + gl3Pair a' b' ≠ 0 := by
  intro h0
  have := congrArg (fun x => ((Pi.basisFun ℂ⟦X⟧ (Fin 3)).tensorProduct
    (Pi.basisFun ℂ⟦X⟧ (Fin 3))).repr x (a', b')) h0
  simp only [gl3Pair, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, smul_eq_mul,
    Pi.single_eq_same, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  have hne : a' ≠ a ∨ b' ≠ b := by
    by_contra hh
    push Not at hh
    exact h (Prod.ext hh.1.symm hh.2.symm)
  rcases hne with hne | hne <;> simp [Pi.single_eq_of_ne hne] at this

/-- A vector of an object of the datum of `GL₃` on which the two sides of the relation of `E_1`
and `E_0` are not zero: `E_0 v = 0` and `E_0 E_1² v = [2] E_1 E_0 E_1 v ≠ 0`. -/
theorem exists_gl3_E_serre_ne_zero :
    ∃ (M : HadicWeightRep gl3Lattice gl3Form gl3Root) (v : M.M), M.E 0 v = 0 ∧
      M.E 0 (M.E 1 (M.E 1 v)) = ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        M.E 1 (M.E 0 (M.E 1 v)) ∧
      M.E 1 (M.E 0 (M.E 1 v)) ≠ 0 := by
  have hE0 : gl3SquareE 1 (gl3SquareE 0 (gl3SquareE 1 (gl3Pair 2 2))) =
      (hadicPow (-1) : ℂ⟦X⟧) • gl3Pair 0 1 + gl3Pair 1 0 := by
    simp [gl3SquareE_pair, gl3Root_single, hadicPow_zero]
  have h1 : gl3SquareE 0 (gl3Pair 2 2) = 0 := by simp [gl3SquareE_pair]
  have h2 : gl3SquareE 0 (gl3SquareE 1 (gl3SquareE 1 (gl3Pair 2 2))) =
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        gl3SquareE 1 (gl3SquareE 0 (gl3SquareE 1 (gl3Pair 2 2))) := by
    rw [hE0]
    simp [gl3SquareE_pair, gl3Root_single, add_smul]
    abel
  exact ⟨tensorObj gl3Vector gl3Vector, gl3Pair 2 2, h1, h2,
    fun h => gl3Pair_add_smul_ne_zero _ (by decide) (hE0.symm.trans h)⟩

/-- A vector of an object of the datum of `GL₃` on which the two sides of the relation of `F_0`
and `F_1` are not zero: `F_1 v = 0` and `F_1 F_0² v = [2] F_0 F_1 F_0 v ≠ 0`. -/
theorem exists_gl3_F_serre_ne_zero :
    ∃ (M : HadicWeightRep gl3Lattice gl3Form gl3Root) (v : M.M), M.F 1 v = 0 ∧
      M.F 1 (M.F 0 (M.F 0 v)) = ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        M.F 0 (M.F 1 (M.F 0 v)) ∧
      M.F 0 (M.F 1 (M.F 0 v)) ≠ 0 := by
  have hF0 : gl3SquareF 0 (gl3SquareF 1 (gl3SquareF 0 (gl3Pair 0 0))) =
      (hadicPow (-1) : ℂ⟦X⟧) • gl3Pair 1 2 + gl3Pair 2 1 := by
    simp [gl3SquareF_pair, gl3Root_single, hadicPow_zero]
    abel
  have h1 : gl3SquareF 1 (gl3Pair 0 0) = 0 := by simp [gl3SquareF_pair]
  have h2 : gl3SquareF 1 (gl3SquareF 0 (gl3SquareF 0 (gl3Pair 0 0))) =
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        gl3SquareF 0 (gl3SquareF 1 (gl3SquareF 0 (gl3Pair 0 0))) := by
    rw [hF0]
    simp [gl3SquareF_pair, gl3Root_single, add_smul]
    abel
  exact ⟨tensorObj gl3Vector gl3Vector, gl3Pair 0 0, h1, h2,
    fun h => gl3Pair_add_smul_ne_zero _ (by decide) (hF0.symm.trans h)⟩

end HadicWeightRep

end QuantumGroup

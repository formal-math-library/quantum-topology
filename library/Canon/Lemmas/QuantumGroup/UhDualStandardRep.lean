/-
The duals of the standard representations of the h-adic quantum group of rank one, and the
quantum traces of the first leg of a two-tensor after the antipode.
-/
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Canon.Lemmas.Hadic.Exp

/-!
# The dual of the representation `V_n`

For the representation `ρ_n = stdRep` of rank `n + 1` of the `h`-adic quantum group of rank
one, the map `a ↦ (ρ_n (S a))ᵀ` is again a representation by matrices, the dual `V_n^*`.

* `QuantumGroup.UhB.dualStdRep`: the dual representation, with its values on the generators
  (`dualStdRep_H`, `dualStdRep_K`, `dualStdRep_F_apply`, `dualStdRep_E_apply`).
* `QuantumGroup.UhB.trace_stdRep_antipode_mul`: `tr ρ_n (S(g) S(a)) = tr (ρ_n^*(g) ρ_n^*(a))`.
* `QuantumGroup.UhB.completedTensorForm_trace_antipode`: the value of a tensor product of two
  twisted traces on `(S ⊗̂ id)(w)` is a trace over the tensor product `V_m^* ⊗ V_n`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Dual

variable (k : Type*) [Field k] [CharZero k] {I : Type*} [Subsingleton I] (C : CartanDatum I)
  (t : k⟦X⟧) (n : ℕ)

/-- The dual `V_n^*` of the representation `V_n` of rank `n + 1`, by matrices: `a` acts by the
transpose of the matrix of `S(a)` in `V_n`. -/
noncomputable def dualStdRep (ht : constantCoeff t ≠ 0) :
    UhB k C t →ₐ[k⟦X⟧] Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ :=
  ((Matrix.transposeAlgEquiv (Fin (n + 1)) k⟦X⟧ k⟦X⟧).symm : _ →ₐ[k⟦X⟧] _).comp
    ((AlgHom.op (stdRep k C t n ht)).comp (antipodeHom k C t))

variable {k C t n}

/-- In the dual representation `dualStdRep` an element `a` acts by the transpose of the matrix by
which its antipode acts in the representation `stdRep`. -/
theorem dualStdRep_apply (ht : constantCoeff t ≠ 0) (a : UhB k C t) :
    dualStdRep k C t n ht a = (stdRep k C t n ht (antipode k C t a)).transpose :=
  rfl

/-- In the dual of `V_n` the element `H` is diagonal with entries `-(n - 2 a)`. -/
theorem dualStdRep_H (ht : constantCoeff t ≠ 0) (i : I) :
    dualStdRep k C t n ht (H k C t i) = -stdH k n := by
  rw [dualStdRep_apply, antipode_H, map_neg, stdRep_H, Matrix.transpose_neg, stdH,
    Matrix.diagonal_transpose]

/-- In the dual of `V_n` the element `K` is diagonal with entries `q_i^(-(n - 2 a))`. -/
theorem dualStdRep_K (ht : constantCoeff t ≠ 0) (i : I) :
    dualStdRep k C t n ht (K k C t i : UhB k C t) =
      Matrix.diagonal (fun a : Fin (n + 1) =>
        (((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * (a : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
  rw [dualStdRep_apply, antipode_K, (stdRep_K C ht i).2, Matrix.diagonal_transpose]

/-- In the dual of `V_n` the element `K⁻¹` is diagonal with entries `q_i^(n - 2 a)`. -/
theorem dualStdRep_K_inv (ht : constantCoeff t ≠ 0) (i : I) :
    dualStdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      Matrix.diagonal (fun a : Fin (n + 1) =>
        (((q k t ^ C.d i) ^ ((n : ℤ) - 2 * (a : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
  rw [dualStdRep_apply, antipode_K_inv, (stdRep_K C ht i).1, Matrix.diagonal_transpose]

/-- In the dual of `V_n` the element `F` lowers the index of the basis by one:
`F e_{a + 1} = -[a + 1] q_i^(n - 2 a) e_a` and `F e_0 = 0`. -/
theorem dualStdRep_F_apply (ht : constantCoeff t ≠ 0) (i : I) (a b : Fin (n + 1)) :
    dualStdRep k C t n ht (F k C t i) a b =
      if (b : ℕ) = a + 1 then
        -(qInt (q k t ^ C.d i) ((b : ℕ) : ℤ) *
          (((q k t ^ C.d i) ^ ((n : ℤ) - 2 * (a : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧))
      else 0 := by
  rw [dualStdRep_apply, antipode_F, map_neg, map_mul, stdRep_F, (stdRep_K C ht i).1,
    Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_diagonal, stdF_apply]
  split_ifs <;> simp

/-- In the dual of `V_n` the element `E` raises the index of the basis by one:
`E e_b = -q_i^(-(n - 2 b)) [n - b] e_{b + 1}`. -/
theorem dualStdRep_E_apply (ht : constantCoeff t ≠ 0) (i : I) (a b : Fin (n + 1)) :
    dualStdRep k C t n ht (E k C t i) a b =
      if (b : ℕ) + 1 = a then
        -((((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * (b : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧) *
          qInt (q k t ^ C.d i) ((n : ℤ) - (b : ℕ)))
      else 0 := by
  rw [dualStdRep_apply, antipode_E, map_neg, map_mul, stdRep_E, (stdRep_K C ht i).2,
    Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_mul, stdE_apply]
  split_ifs <;> simp

/-- The trace of `S(g) S(a)` in `V_n` is the trace of `g a` in the dual of `V_n`. -/
theorem trace_stdRep_antipode_mul (ht : constantCoeff t ≠ 0) (g a : UhB k C t) :
    Matrix.trace (stdRep k C t n ht (antipode k C t g * antipode k C t a)) =
      Matrix.trace (dualStdRep k C t n ht g * dualStdRep k C t n ht a) := by
  rw [← antipode_mul, ← Matrix.trace_transpose, ← dualStdRep_apply, map_mul,
    Matrix.trace_mul_comm]

/-- The value of the tensor product of the twisted traces `a ↦ tr ρ_m (S(g₁) a)` and
`b ↦ tr ρ_n (g₂ b)` on `(S ⊗̂ id)(w)` is the trace of `(g₁ ⊗ g₂) w` over the tensor product of
the dual of `V_m` with `V_n`. -/
theorem completedTensorForm_trace_antipode (ht : constantCoeff t ≠ 0) (m : ℕ) (g₁ g₂ : UhB k C t)
    (w : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    Hadic.completedTensorForm k
        (Matrix.traceLinearMap (Fin (m + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t m ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (antipode k C t g₁))
        (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t n ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ g₂)
        (Hadic.completionLinearMap k (TensorProduct.map (antipode k C t) LinearMap.id) w) =
      Matrix.trace ((dualStdRep k C t m ht g₁ ⊗ₖ stdRep k C t n ht g₂) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht) w) := by
  have key : Hadic.completedTensorForm k
        (Matrix.traceLinearMap (Fin (m + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t m ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (antipode k C t g₁))
        (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t n ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ g₂) ∘ₗ
        Hadic.completionLinearMap k (TensorProduct.map (antipode k C t) LinearMap.id) =
      Matrix.traceLinearMap (Fin (m + 1) × Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ
        LinearMap.mulLeft k⟦X⟧ (dualStdRep k C t m ht g₁ ⊗ₖ stdRep k C t n ht g₂) ∘ₗ
          (Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)).toLinearMap := by
    refine Hadic.completedTensor_linearMap_ext k fun a b => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      Matrix.traceLinearMap_apply]
    rw [Hadic.completionLinearMap_map_tmul, Hadic.completedTensorForm_tmul, Hadic.tensorRep_tmul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, LinearMap.id_apply]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      Matrix.traceLinearMap_apply]
    rw [trace_stdRep_antipode_mul, map_mul]
  exact LinearMap.congr_fun key w

end Dual

end UhB

end QuantumGroup

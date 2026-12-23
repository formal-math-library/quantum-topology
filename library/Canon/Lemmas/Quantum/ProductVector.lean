import Canon.Quantum.LocalOperator
import Canon.Quantum.ProductOperator

/-!
# Operators on product vectors

An operator on a register of qubits is determined by its values at the product vectors. So the
product operator `⊗ u_j` is the operator that sends `⊗ v_j` to `⊗ u_j v_j`, and an operator is
`k`-local when, for some set of `k` qubits, it changes only the factor of these qubits in a product
of a vector of them and a vector of the others.

## Main results

* `Quantum.eq_tensorOp_iff`: the product operator on product vectors.
* `Quantum.isLocal_iff_exists_forall_toLp`: local operators on products of two vectors.
-/

open Matrix WithLp

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product operator `⊗ u_j` is the operator that sends every product vector `⊗ v_j` to
`⊗ u_j v_j`. -/
theorem eq_tensorOp_iff {u : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    {T : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)} :
    T = tensorOp u ↔ ∀ v : ι → ZMod 2 → ℂ,
      T (toLp 2 fun x => ∏ j, v j (x j)) = toLp 2 fun x => ∏ j, (u j *ᵥ v j) (x j) := by
  have h (v : ι → ZMod 2 → ℂ) : tensorOp u (toLp 2 fun x => ∏ j, v j (x j)) =
      toLp 2 fun x => ∏ j, (u j *ᵥ v j) (x j) := by
    rw [tensorOp, Matrix.toEuclideanCLM_toLp]
    refine congrArg (toLp 2) (funext fun x => ?_)
    simp only [mulVec, dotProduct, of_apply, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j b => u j (x j) b * v j b).symm
  refine ⟨fun hT => hT ▸ h, fun hT => ?_⟩
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.ext fun y => ?_)
  have hy : (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis y =
      toLp 2 fun x => ∏ j, (Pi.single (y j) 1 : ZMod 2 → ℂ) (x j) := by
    ext x
    simp [Pi.single_apply, Finset.prod_ite_zero, funext_iff]
  rw [hy]
  exact (hT _).trans (h _).symm

/-- An operator is `k`-local exactly when, for some set `S` of `k` qubits and some matrix `A` on the
bit strings on `S`, it sends the product of every vector `v` of the qubits in `S` and every vector
`w` of the others to the product of `A v` and `w`. -/
theorem isLocal_iff_exists_forall_toLp {k : ℕ}
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)} :
    IsLocal k O ↔ ∃ S : Finset ι, S.card = k ∧ ∃ A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ,
      ∀ (v : (S → ZMod 2) → ℂ) (w : ({i // i ∉ S} → ZMod 2) → ℂ),
        O (toLp 2 fun x => v (fun i => x i) * w (fun i => x i)) =
          toLp 2 fun x => (A *ᵥ v) (fun i => x i) * w (fun i => x i) := by
  have h (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) (v : (S → ZMod 2) → ℂ)
      (w : ({i // i ∉ S} → ZMod 2) → ℂ) :
      localOp S A (toLp 2 fun x => v (fun i => x i) * w (fun i => x i)) =
        toLp 2 fun x => (A *ᵥ v) (fun i => x i) * w (fun i => x i) := by
    rw [localOp, Matrix.toEuclideanCLM_toLp]
    refine congrArg (toLp 2) (funext fun x => ?_)
    simp only [mulVec, dotProduct, of_apply]
    rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm.sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single fun i : {i // i ∉ S} => x i]
    · rw [if_pos fun i hi => by simp [hi], ← mul_assoc]
      exact congrArg₂ (· * ·) (congrArg (fun b => A (fun i => x i) b * v b)
        (funext fun i => dif_pos i.2)) (congrArg w (funext fun i => dif_neg i.2))
    · intro b _ hb
      rw [if_neg fun h => hb (funext fun i => by simpa [i.2] using (h i i.2).symm), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine exists_congr fun S => and_congr_right fun _ => exists_congr fun A =>
    ⟨fun hO => hO ▸ h S A, fun hO => ?_⟩
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.ext fun y => ?_)
  have hy : (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis y =
      toLp 2 fun x => (Pi.single (fun i : S => y i) 1 : (S → ZMod 2) → ℂ) (fun i => x i) *
        (Pi.single (fun i : {i // i ∉ S} => y i) 1 : ({i // i ∉ S} → ZMod 2) → ℂ)
          (fun i => x i) := by
    ext x
    by_cases hx : x = y
    · subst hx
      simp
    · have hx' : ¬ (fun i : S => x i) = (fun i : S => y i) ∨
          ¬ (fun i : {i // i ∉ S} => x i) = fun i : {i // i ∉ S} => y i :=
        not_and_or.1 fun ⟨h₁, h₂⟩ =>
        hx (funext fun i => if hi : i ∈ S then congrFun h₁ ⟨i, hi⟩ else congrFun h₂ ⟨i, hi⟩)
      rcases hx' with h' | h' <;> simp [Pi.single_apply, hx, h']
  rw [hy]
  exact (hO _ _).trans (h S A _ _).symm

end Quantum

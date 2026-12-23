/-
The Cartan datum of type `A_n` is of finite type.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RootSystem.Basic

/-!
# Type `A_n` is of finite type

The invariant form of the Cartan datum of type `A_n` is positive definite on the root lattice:
the simple root `α_i` is the difference `ε_i - ε_(i + 1)` of two vectors of the standard basis
of `ℤ ^ (n + 1)`, and the form is the restriction of the standard scalar product, so that
`(β, β) = ∑ a, (∑ i, (δ_(a, i) - δ_(a, i + 1)) β_i) ^ 2`.

## Main results

* `QuantumGroup.CartanDatum.isFiniteType_typeA`: the Cartan datum of type `A_n` is of finite
  type, for every `n`.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The coordinate `a` of the simple root `α_i = ε_i - ε_(i + 1)` of type `A_n` in the standard
basis of `ℤ ^ (n + 1)`. -/
private def stdCoord (n : ℕ) (a : Fin (n + 1)) (i : Fin n) : ℤ :=
  (if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)

/-- The entry `(i, j)` of the Cartan matrix of type `A_n` is the scalar product of the simple roots
`α_i` and `α_j` in the standard coordinates. -/
private theorem cartan_typeA_eq_sum (n : ℕ) (i j : Fin n) :
    (typeA n).cartan i j = ∑ a, stdCoord n a i * stdCoord n a j := by
  show CartanMatrix.A n i j = _
  simp only [stdCoord, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- The norm of an element `β` of the root lattice of type `A_n` is the sum of the squares of its
standard coordinates `∑ i, stdCoord n a i * β i`. -/
private theorem rootNorm_typeA (n : ℕ) (β : Fin n → ℤ) :
    (typeA n).rootNorm β = ∑ a, (∑ i, stdCoord n a i * β i) ^ 2 := by
  have hd : ∀ i, ((typeA n).d i : ℤ) = 1 := fun _ => rfl
  simp only [rootNorm, form, toWeight, simpleRoot, hd, one_mul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, cartan_typeA_eq_sum, pow_two, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Cartan datum of type `A_n` is of finite type: its invariant form is the restriction of
the standard scalar product of `ℤ ^ (n + 1)` to the vectors of coordinate sum zero. -/
theorem isFiniteType_typeA (n : ℕ) : (typeA n).IsFiniteType := by
  intro β hβ
  rw [rootNorm_typeA]
  have hnonneg : ∀ a ∈ Finset.univ, 0 ≤ (∑ i, stdCoord n a i * β i) ^ 2 :=
    fun a _ => sq_nonneg _
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun h0 => hβ ?_
  have hzero : ∀ a, ∑ i, stdCoord n a i * β i = 0 := fun a =>
    pow_eq_zero_iff (two_ne_zero) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h0.symm a (Finset.mem_univ a))
  have key : ∀ m : ℕ, ∀ i : Fin n, i.val = m → β i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have h := hzero i.castSucc
      simp only [stdCoord, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
      have h2 : ∑ j : Fin n, (if i.castSucc = j.succ then β j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj
        · have hv : j.val + 1 = i.val := by
            have := congrArg Fin.val hj
            simpa using this.symm
          exact ih j.val (by omega) j rfl
        · rfl
      rw [h2, sub_zero] at h
      exact h
  funext i
  exact key i.val i rfl

end CartanDatum

end QuantumGroup

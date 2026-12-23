import Canon.Lemmas.Hopf.FRT.TypeA
import Canon.QuantumGroup.OqSL
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Reversing the indices of a quantum matrix

Reversing rows and columns turns a quantum matrix for `q` into one for `q⁻¹` with the same quantum
determinant, and gives an isomorphism of the bialgebras `O_{q⁻¹}(SL_n)` and `O_q(SL_n)`.
-/

open scoped TensorProduct

universe u v

namespace QuantumGroup

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type v} [Ring B] [Algebra R B]

/-- A permutation and its composite with the reversal share out all pairs of positions. -/
theorem inversions_add_inversions_rev (π : Equiv.Perm (Fin n)) :
    inversions π + inversions (fun i => (π i).rev) = inversions (Fin.rev : Fin n → Fin n) := by
  rw [inversions, inversions, inversions, ← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev]
    refine ⟨by rintro (h | h) <;> exact ⟨h.1, h.1⟩, fun h => ?_⟩
    exact (lt_or_gt_of_ne (π.injective.ne h.1.ne)).symm.imp (fun h' => ⟨h.1, h'⟩)
      fun h' => ⟨h.1, h'⟩
  · rw [Finset.disjoint_filter]
    exact fun p _ h h' => lt_asymm h.2 (Fin.rev_lt_rev.1 h'.2)

/-- Reversing rows and columns keeps the quantum determinant, the parameter being inverted. -/
theorem IsQMatrix.qdet_rev {X : Fin n → Fin n → B} (hX : IsQMatrix q X) :
    qdet q⁻¹ (fun i j => X i.rev j.rev) = qdet q X := by
  set L := inversions (Fin.rev : Fin n → Fin n)
  have hq : (-(q : R)) * (-(↑q⁻¹ : R)) = 1 := by simp
  have h := hX.sum_perm_prod_col Fin.rev
  rw [if_pos Fin.rev_injective] at h
  have hre : qdet q⁻¹ (fun i j => X i.rev j.rev) = (-(q : R)) ^ L • ∑ σ : Equiv.Perm (Fin n),
      (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) a.rev).prod := by
    rw [Finset.smul_sum, qdet, inv_inv,
      ← Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply,
      Fin.rev_rev, smul_smul]
    congr 1
    have hπ : inversions ⇑π + inversions (⇑Fin.revPerm ∘ ⇑π) = L :=
      inversions_add_inversions_rev π
    rw [← hπ, pow_add, mul_right_comm, ← mul_pow, hq, one_pow, one_mul]
  rw [hre, h, smul_smul, ← mul_pow, hq, one_pow, one_smul]

namespace OqSL

/-- The bialgebras `O_{q⁻¹}(SL_n)` and `O_q(SL_n)` are isomorphic by reversing the indices of the
generators. -/
theorem exists_revEquiv (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) :
    ∃ e : (OqSL R q⁻¹ n).1 ≃ₐc[R] (OqSL R q n).1,
      ∀ i j, e (x i j) = x i.rev j.rev := by
  have key : ∀ p : Rˣ, ∀ ⦃a b : (OqSL R p n).1⦄,
      Rel p⁻¹ (fun i j : Fin n => (x i.rev j.rev : (OqSL R p n).1)) a b → a = b := fun p =>
    rel_iff.2 ⟨(Bialgebra.FRT.isQMatrix_rev_iff _).2 (by simpa using isQMatrix_x),
      isQMatrix_x.qdet_rev.trans qdet_x⟩
  let f : (OqSL R q⁻¹ n).1 →ₐ[R] (OqSL R q n).1 := lift _ (key q)
  have key' : ∀ ⦃a b : (OqSL R q⁻¹ n).1⦄,
      Rel q (fun i j : Fin n => (x i.rev j.rev : (OqSL R q⁻¹ n).1)) a b → a = b := by
    simpa using key q⁻¹
  let g : (OqSL R q n).1 →ₐ[R] (OqSL R q⁻¹ n).1 := lift _ key'
  let e : (OqSL R q⁻¹ n).1 ≃ₐ[R] (OqSL R q n).1 := AlgEquiv.ofAlgHom f g
    (hom_ext fun i j => by simp [f, g]) (hom_ext fun i j => by simp [f, g])
  have he : ∀ i j, e (x i j) = x i.rev j.rev := fun i j => lift_x _ _ i j
  refine ⟨BialgEquiv.ofAlgEquiv e (hom_ext fun i j => ?_) (hom_ext fun i j => ?_), he⟩
  · simp [he, coalgebra_counit_x, Fin.rev_inj]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply,
      coalgebra_comul_x, map_sum, Algebra.TensorProduct.map_tmul, he]
    exact Equiv.sum_comp Fin.revPerm fun l : Fin n =>
      (x i.rev l : (OqSL R q n).1) ⊗ₜ[R] (x l j.rev : (OqSL R q n).1)

end OqSL

end QuantumGroup

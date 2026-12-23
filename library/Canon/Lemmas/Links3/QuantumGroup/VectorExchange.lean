/-
The exchange operators on words and the quantum determinant.
-/
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Canon.Published3.QuantumGroup.VectorComodule

/-!
# The quantum determinant is antisymmetric

On the basis of words of the tensor power `V^{⊗m}` of the vector comodule of `O_q(SL_n)` the
exchange operator at two neighbouring positions exchanges the two letters there, with a diagonal
term.  The quantum determinant is an eigenvector of all these operators for the eigenvalue `-1`.

* `Published3.VectorComodule.adjacent_word`: the exchange operators on words.
* `Published3.VectorComodule.determinant_exchange`: the quantum determinant is antisymmetric.
-/

namespace Published3.VectorComodule

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory BraidRep QuantumGroup QuantumGroup.OqSL KazhdanWenzl
  VectorRMatrix

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- The exchange operator at the positions `i` and `i + 1` on a word. -/
theorem adjacent_word : ∀ (m : ℕ) (i : Fin (m - 1)) (I : Fin m → Fin n) (u v : Fin m)
    (_ : u.val = i.val) (_ : v.val = i.val + 1),
    FDComod.Hom.toLinearMap (adjacent (exchange q n) m i) (word q m I) =
      (q : k) • (diagCoeff q (I u) (I v) • word q m I +
        flipCoeff k (I u) (I v) • word q m (I ∘ Equiv.swap u v)) := by
  intro m
  induction m with
  | zero => exact fun i => i.elim0
  | succ m ih =>
    obtain _ | m := m
    · exact fun i => i.elim0
    intro i I u v hu hv
    induction i using Fin.cases with
    | zero =>
      obtain rfl : u = 0 := Fin.ext hu
      obtain rfl : v = 1 := Fin.ext hv
      have hI : ∀ a : Fin m, Equiv.swap (0 : Fin (m + 2)) 1 a.succ.succ = a.succ.succ := fun a =>
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h =>
          Fin.succ_ne_zero a (Fin.succ_injective _ h)
      have hw : word q (m + 2) (I ∘ Equiv.swap 0 1) =
          (Pi.single (I 1) 1 : Fin n → k) ⊗ₜ[k] ((Pi.single (I 0) 1 : Fin n → k) ⊗ₜ[k]
            word q m fun a => I a.succ.succ) := by
        simp [word, pureTensor, hI]
        rfl
      rw [hw]
      refine (congrArg (fun T => TensorProduct.assoc k _ _ _ (TensorProduct.map T .id
        ((TensorProduct.assoc k _ _ _).symm ((Pi.single (I 0) 1 : Fin n → k) ⊗ₜ[k]
          ((Pi.single (I 1) 1 : Fin n → k) ⊗ₜ[k] word q m fun a => I a.succ.succ)))))
        (toLinearMap_exchange q n)).trans ?_
      simp [jimboRMatrix_single, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
      rfl
    | succ j =>
      obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.2 fun h : u = 0 => by simp [h] at hu
      obtain ⟨v, rfl⟩ := Fin.exists_succ_eq.2 fun h : v = 0 => by simp [h] at hv
      have h := ih j (fun a => I a.succ) u v (by simpa using hu) (by simpa using hv)
      have hw : word q (m + 2) (I ∘ Equiv.swap u.succ v.succ) =
          (Pi.single (I 0) 1 : Fin n → k) ⊗ₜ[k]
            word q (m + 1) ((fun a => I a.succ) ∘ Equiv.swap u v) := by
        have h₀ : Equiv.swap u.succ v.succ 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
        have h₁ : (fun a => (I ∘ Equiv.swap u.succ v.succ) a.succ) =
            (fun a => I a.succ) ∘ Equiv.swap u v :=
          funext fun a => congrArg I ((Fin.succ_injective _).swap_apply u v a)
        rw [← h₁]
        change (Pi.single (I (Equiv.swap u.succ v.succ 0)) 1 : Fin n → k) ⊗ₜ[k] _ = _
        rw [h₀]
        rfl
      rw [hw]
      change TensorProduct.map .id (FDComod.Hom.toLinearMap (adjacent (exchange q n) (m + 1) j))
        ((Pi.single (I 0) 1 : Fin n → k) ⊗ₜ[k] word q (m + 1) fun a => I a.succ) = _
      rw [TensorProduct.map_tmul, h]
      simp [TensorProduct.tmul_add]
      rfl

/-- The quantum determinant is antisymmetric: every exchange operator at two neighbouring positions
multiplies it by `-1`. -/
theorem determinant_exchange (i : Fin (n - 1)) :
    determinant q n ≫ adjacent (exchange q n) n i = -determinant q n := by
  refine FDComod.hom_ext (LinearMap.ext_ring ?_)
  have hi := i.isLt
  let u : Fin n := ⟨i, by omega⟩
  let v : Fin n := ⟨i + 1, by omega⟩
  change FDComod.Hom.toLinearMap (adjacent (exchange q n) n i)
      (FDComod.Hom.toLinearMap (determinant q n) (1 : k)) =
    -FDComod.Hom.toLinearMap (determinant q n) (1 : k)
  rw [toLinearMap_determinant, map_sum, ← add_eq_zero_iff_eq_neg, ← Finset.sum_add_distrib]
  have hne : u ≠ v := fun h => by simpa [u, v] using congrArg Fin.val h
  have hs : ∀ σ : Equiv.Perm (Fin n), σ * Equiv.swap u v * Equiv.swap u v = σ := fun σ => by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hq : (q : k) * (q : k)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
  have key : ∀ σ : Equiv.Perm (Fin n), σ u < σ v →
      FDComod.Hom.toLinearMap (adjacent (exchange q n) n i)
          ((-((q⁻¹ : kˣ) : k)) ^ inversions σ • word q n σ) +
          (-((q⁻¹ : kˣ) : k)) ^ inversions σ • word q n σ +
        (FDComod.Hom.toLinearMap (adjacent (exchange q n) n i)
            ((-((q⁻¹ : kˣ) : k)) ^ inversions (σ * Equiv.swap u v) •
              word q n (σ * Equiv.swap u v : Equiv.Perm (Fin n))) +
          (-((q⁻¹ : kˣ) : k)) ^ inversions (σ * Equiv.swap u v) •
            word q n (σ * Equiv.swap u v : Equiv.Perm (Fin n))) = 0 := by
    intro σ h
    have h₁ : inversions (σ * Equiv.swap u v : Equiv.Perm (Fin n)) = inversions σ + 1 :=
      inversions_comp_swap_of_lt σ rfl h
    have h₂ : (σ : Fin n → Fin n) ∘ Equiv.swap u v = (σ * Equiv.swap u v : Equiv.Perm (Fin n)) :=
      rfl
    have h₃ : ((σ * Equiv.swap u v : Equiv.Perm (Fin n)) : Fin n → Fin n) ∘ Equiv.swap u v = σ :=
      congrArg (fun τ : Equiv.Perm (Fin n) => (τ : Fin n → Fin n)) (hs σ)
    rw [map_smul, map_smul, adjacent_word q n i _ u v rfl rfl, adjacent_word q n i _ u v rfl rfl,
      h₁, h₂, h₃]
    have h₄ : (σ * Equiv.swap u v) u = σ v := by simp
    have h₅ : (σ * Equiv.swap u v) v = σ u := by simp
    rw [h₄, h₅]
    simp only [diagCoeff, flipCoeff, h.ne, h.ne', not_lt.2 h.le, h, if_true, if_false,
      Units.val_inv_eq_inv_val, pow_succ]
    match_scalars
    · linear_combination -(-(q : k)⁻¹) ^ inversions σ * hq
    · linear_combination (-(q : k)⁻¹) ^ inversions σ * ((q : k)⁻¹ - q) * hq
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap u v) (fun σ _ => ?_) (fun σ _ _ h => ?_)
    (fun _ _ => Finset.mem_univ _) fun σ _ => hs σ
  · rcases lt_or_gt_of_ne (σ.injective.ne hne) with h | h
    · exact key σ h
    · have := key (σ * Equiv.swap u v) (by simpa using h)
      rw [hs] at this
      rw [add_comm]
      exact this
  · exact hne (by simpa using congrArg (fun τ : Equiv.Perm (Fin n) => σ⁻¹ (τ v)) h)

end Published3.VectorComodule

import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChordAction

/-!
# Relations between the exchanges of neighbouring factors

The exchanges of neighbouring factors of a tensor power rename places by transpositions, so they
commute when far apart and satisfy the braid relation.
-/

open scoped TensorProduct
open Function

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- The transposition of two neighbouring places. -/
abbrev placeSwap (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (BraidGroup.left i) (BraidGroup.right i)

/-- The exchange renames the places of a pure tensor. -/
theorem exchange_tprod (i : Fin (n - 1)) (v : Fin n → V) :
    exchange V i (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (v ∘ placeSwap i) := by
  have hlr : BraidGroup.left i ≠ BraidGroup.right i := by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  simp only [exchange, pairMap_tprod, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    insertPair_tmul]
  congr 1
  rw [Equiv.comp_swap_eq_update, update_comm hlr]

/-- Far apart exchanges commute. -/
theorem exchange_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    exchange V i * exchange V j = exchange V j * exchange V i := by
  have hd : ∀ a, placeSwap j (placeSwap i a) = placeSwap i (placeSwap j a) := fun a => by
    simp only [placeSwap, BraidGroup.left, BraidGroup.right, Equiv.swap_apply_def]
    repeat' split_ifs
    all_goals simp only [Fin.ext_iff] at * <;> omega
  exact PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, exchange_tprod]
    congr 1
    funext a
    simp only [comp_apply, hd]

/-- Neighbouring exchanges satisfy the braid relation. -/
theorem exchange_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    exchange V i * exchange V j * exchange V i = exchange V j * exchange V i * exchange V j := by
  have hm : BraidGroup.right i = BraidGroup.left j := Fin.ext h
  have h₁ : BraidGroup.left i ≠ BraidGroup.left j := fun e => by
    simp [BraidGroup.left, Fin.ext_iff] at e; omega
  have h₂ : BraidGroup.left i ≠ BraidGroup.right j := fun e => by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff] at e; omega
  have h₃ : BraidGroup.left j ≠ BraidGroup.right j := fun e => by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff] at e
  have hp : placeSwap i * placeSwap j * placeSwap i = placeSwap j * placeSwap i * placeSwap j := by
    simp only [placeSwap, hm]
    conv_lhs => rw [Equiv.swap_comm (BraidGroup.left i),
      Equiv.swap_comm (BraidGroup.left j) (BraidGroup.right j)]
    rw [Equiv.swap_mul_swap_mul_swap h₃.symm h₂.symm, Equiv.swap_mul_swap_mul_swap h₁ h₂,
      Equiv.swap_comm]
  have hd : ∀ a, placeSwap i (placeSwap j (placeSwap i a)) =
      placeSwap j (placeSwap i (placeSwap j a)) := fun a => Equiv.congr_fun hp a
  exact PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, exchange_tprod]
    congr 1
    funext a
    simp only [comp_apply, hd]

end Canon.FiniteType.KZ

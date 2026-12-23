import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Assoc

/-!
# A cap or a cup beside straight strands

The cap at a place is a cap of two points between straight strands, and so is the cup.

## Main results

* `Canon.PlanarMatching.id_tensor_capAt_tensor_id`,
  `Canon.PlanarMatching.id_tensor_cupAt_tensor_id`
-/

namespace Canon.PlanarMatching

open Function Sum

/-- A cap of two points between straight strands is the cap at their place. -/
theorem id_tensor_capAt_tensor_id (k n : ℕ) :
    (((PlanarMatching.id k).tensor (capAt (n := 0) 0)).tensor (PlanarMatching.id n)).cast
        (show k + (0 + 2) + n = k + n + 2 by omega) (show k + 0 + n = k + n by omega) =
      capAt (n := k + n) ⟨k, by omega⟩ := by
  set i : Fin (k + n + 1) := ⟨k, by omega⟩
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (insertCapEquiv (m := k + n) i).surjective x
  set h₁ := show k + (0 + 2) + n = k + n + 2 by omega
  set h₂ := show k + 0 + n = k + n by omega
  have key : ∀ w, (((PlanarMatching.id k).tensor (capAt (n := 0) 0)).tensor
      (PlanarMatching.id n)).partner (tensorEquiv _ _ _ _ (.inl (tensorEquiv _ _ _ _ w))) =
        tensorEquiv _ _ _ _ (.inl (tensorEquiv _ _ _ _
          (w.map (PlanarMatching.id k).partner (capAt (n := 0) 0).partner))) := fun w => by
    rw [tensor_partner, Sum.map_inl, tensor_partner]
  have key' : ∀ w, (((PlanarMatching.id k).tensor (capAt (n := 0) 0)).tensor
      (PlanarMatching.id n)).partner (tensorEquiv _ _ _ _ (.inr w)) =
        tensorEquiv _ _ _ _ (.inr ((PlanarMatching.id n).partner w)) := fun w => by
    rw [tensor_partner, Sum.map_inr]
  conv_rhs => rw [capAt, insertCap_partner]
  rcases z with s | v
  · have e : ∀ t : Fin 2, insertCapEquiv (m := k + n) i (.inl t) =
        (tensorEquiv _ _ _ _ (.inl (tensorEquiv k k (0 + 2) 0
          (.inr (.inl (skipEquiv (0 : Fin 1) (.inl t))))))).map
            (Fin.cast h₁) (Fin.cast h₂) := fun t => by
      fin_cases t <;> simp [insertCapEquiv, tensorEquiv, i, Fin.ext_iff]
    rw [Sum.map_inl, e, cast_partner, key, Sum.map_inr, capAt, insertCap_partner_inl, ← e]
  · obtain ⟨j | j, rfl⟩ := (Equiv.refl (Fin (k + n) ⊕ Fin (k + n))).surjective v
    all_goals induction j using Fin.addCases with
    | left j =>
      have e₁ : insertCapEquiv (m := k + n) i (.inr (.inl (Fin.castAdd n j))) =
          (tensorEquiv _ _ _ _ (.inl (tensorEquiv k k (0 + 2) 0 (.inl (.inl j))))).map
            (Fin.cast h₁) (Fin.cast h₂) := by
        simp [insertCapEquiv, tensorEquiv, i, Fin.ext_iff]
      have e₂ : insertCapEquiv (m := k + n) i (.inr (.inr (Fin.castAdd n j))) =
          (tensorEquiv _ _ _ _ (.inl (tensorEquiv k k (0 + 2) 0 (.inl (.inr j))))).map
            (Fin.cast h₁) (Fin.cast h₂) := by
        simp [insertCapEquiv, tensorEquiv, i, Fin.ext_iff]
        rfl
      simp only [Equiv.refl_apply, Sum.map_inr, id_partner, Sum.swap_inl, Sum.swap_inr]
      simp only [e₁, e₂, cast_partner, key, Sum.map_inl, id_partner, Sum.swap_inl, Sum.swap_inr]
    | right j =>
      have e₁ : insertCapEquiv (m := k + n) i (.inr (.inl (Fin.natAdd k j))) =
          (tensorEquiv (k + (0 + 2)) (k + 0) n n (.inr (.inl j))).map
            (Fin.cast h₁) (Fin.cast h₂) := by
        simp [insertCapEquiv, tensorEquiv, i, Fin.ext_iff]; omega
      have e₂ : insertCapEquiv (m := k + n) i (.inr (.inr (Fin.natAdd k j))) =
          (tensorEquiv (k + (0 + 2)) (k + 0) n n (.inr (.inr j))).map
            (Fin.cast h₁) (Fin.cast h₂) := by
        simp [insertCapEquiv, tensorEquiv, i]
      simp only [Equiv.refl_apply, Sum.map_inr, id_partner, Sum.swap_inl, Sum.swap_inr]
      simp only [e₁, e₂, cast_partner, key', id_partner, Sum.swap_inl, Sum.swap_inr]

/-- A cup of two points between straight strands is the cup at their place. -/
theorem id_tensor_cupAt_tensor_id (k n : ℕ) :
    (((PlanarMatching.id k).tensor (cupAt (n := 0) 0)).tensor (PlanarMatching.id n)).cast
        (show k + 0 + n = k + n by omega) (show k + (0 + 2) + n = k + n + 2 by omega) =
      cupAt (n := k + n) ⟨k, by omega⟩ := by
  rw [cupAt, cupAt, ← id_tensor_capAt_tensor_id, reflect_cast, reflect_tensor, reflect_tensor,
    reflect_id, reflect_id]

end Canon.PlanarMatching

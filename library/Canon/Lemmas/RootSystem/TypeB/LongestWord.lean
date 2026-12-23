/-
A word of type `B_n` that acts as `-1` on the weights.
-/
import Canon.Lemmas.RootSystem.TypeB.Coordinates
import Canon.Lemmas.RootSystem.LongestWordWeights

/-!
# `-1` is in the Weyl group of type `B_n`

The word `a, a + 1, …, n - 1, …, a + 1, a` changes the sign of the coordinate `a` of a weight in
the basis `ε` and fixes the others; the product over all `a` is `-1`.

* `CartanDatum.FiniteTypes.exists_weightWord_typeB_eq_neg`: some word acts as `-1`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace FiniteTypes

variable {n : ℕ}

/-- A simple reflection in coordinates. -/
theorem weightCoord_simpleReflection (i : Fin n) (x : Fin n → ℤ) (a : Fin n) :
    weightCoord ((typeB n).simpleReflection i x) a =
      weightCoord x a - 2 * (x i * coordB n a i) := by
  have h : (typeB n).simpleReflection i x = x + -(typeB n).toWeight (x i • Pi.single i 1) := by
    rw [toWeight_smul, toWeight_single, simpleReflection, sub_eq_add_neg]
  rw [h, weightCoord_add, weightCoord_neg, weightCoord_toWeight, ← sub_eq_add_neg]
  congr 2
  simp [epsCoord, Pi.single_apply, mul_comm]

/-- For every index there is a word that changes the sign of that coordinate of a weight and
fixes the others. -/
theorem exists_weightWord_flip (a : Fin n) :
    ∃ w : List (Fin n), ∀ x c, weightCoord ((typeB n).weightWord w x) c =
      if c = a then -weightCoord x c else weightCoord x c := by
  obtain ⟨k, hk⟩ : ∃ k, a.val + k + 1 = n := ⟨n - 1 - a.val, by omega⟩
  induction k generalizing a with
  | zero =>
    refine ⟨[a], fun x c => ?_⟩
    rw [weightWord_cons, weightWord_nil, weightCoord_simpleReflection,
      ← weightCoord_last x a (by omega)]
    have := c.2
    by_cases hc : c = a
    · subst hc
      rw [if_pos rfl]
      simp [coordB, stdVec]
      ring
    · have hc' : c.val ≠ a.val := fun e => hc (Fin.ext e)
      rw [if_neg hc]
      simp [coordB, stdVec, hc', show c.val ≠ a.val + 1 by omega]
  | succ k ih =>
    have hb : a.val + 1 < n := by omega
    set b : Fin n := ⟨a.val + 1, hb⟩ with hbdef
    obtain ⟨w, hw⟩ := ih b (by simp only [hbdef]; omega)
    have hswap : ∀ y c, weightCoord ((typeB n).simpleReflection a y) c =
        weightCoord y (Equiv.swap a b c) := by
      intro y c
      have h2 := weightCoord_eq_add y a b rfl
      rw [weightCoord_simpleReflection]
      rcases eq_or_ne c a with rfl | hca
      · rw [Equiv.swap_apply_left]
        simp [coordB, stdVec]
        omega
      rcases eq_or_ne c b with rfl | hcb
      · rw [Equiv.swap_apply_right]
        simp [coordB, stdVec, hbdef] at *
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
        have h3 : c.val ≠ a.val := fun e => hca (Fin.ext e)
        have h4 : c.val ≠ a.val + 1 := fun e => hcb (Fin.ext e)
        simp [coordB, stdVec, h3, h4]
    refine ⟨a :: (w ++ [a]), fun x c => ?_⟩
    rw [weightWord_cons, weightWord_append, weightWord_cons, weightWord_nil, hswap, hw, hswap,
      Equiv.swap_apply_self]
    have : Equiv.swap a b c = b ↔ c = a := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [this]

/-- **`-1` is in the Weyl group of type `B_n`**: some word acts as `-1` on every weight; in
particular it sends every simple root to its opposite. -/
theorem exists_weightWord_typeB_eq_neg :
    ∃ w : List (Fin n), ∀ x, (typeB n).weightWord w x = -x := by
  have key : ∀ S : List (Fin n), S.Nodup → ∃ w : List (Fin n), ∀ x c,
      weightCoord ((typeB n).weightWord w x) c =
        if c ∈ S then -weightCoord x c else weightCoord x c := by
    intro S hS
    induction S with
    | nil => exact ⟨[], fun x c => by simp [weightWord_nil]⟩
    | cons a S ih =>
      obtain ⟨w, hw⟩ := ih hS.of_cons
      obtain ⟨u, hu⟩ := exists_weightWord_flip a
      refine ⟨u ++ w, fun x c => ?_⟩
      rw [weightWord_append, hu, hw]
      by_cases hc : c = a
      · subst hc
        simp [(List.nodup_cons.1 hS).1]
      · simp [hc]
  obtain ⟨w, hw⟩ := key (List.finRange n) (List.nodup_finRange n)
  exact ⟨w, fun x => weightCoord_injective <| funext fun c => by
    rw [hw, if_pos (List.mem_finRange c), weightCoord_neg]⟩

end FiniteTypes

end CartanDatum

end QuantumGroup

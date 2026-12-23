/-
Lemmas on a non-associative word with another word put in the place of one of its leaves: its
letters, and the recovery of the word that was put in.
-/
import Canon.Topology.Knot.Kontsevich.Word
import Canon.Lemmas.NonAssocWord

/-!
# Substitution at a leaf of a non-associative word

`NonAssocWord.substAt u t i` is the tree `t` with the word `u` in the place of its leaf `i`. Its
letters are those of `t` before the leaf, those of `u` and those of `t` after the leaf; and `u` is
determined by the result, since non-empty words can be cancelled on both sides.
-/

namespace NonAssocWord

variable {α : Type*}

/-- A non-empty word has as many letters under it as its tree has leaves. -/
theorem length_toList_toFreeMonoid_coe (t : FreeMagma α) :
    (FreeMonoid.toList (toFreeMonoid ((t : WithOne (FreeMagma α)) : NonAssocWord α))).length =
      t.length := by
  induction t with
  | ih1 a => rfl
  | ih2 x y hx hy =>
    have e : (((x * y : FreeMagma α) : WithOne (FreeMagma α)) : NonAssocWord α) =
        ((x : WithOne (FreeMagma α)) : NonAssocWord α) * ((y : WithOne (FreeMagma α)) :
          NonAssocWord α) := rfl
    rw [e, toList_toFreeMonoid_mul, List.length_append, hx, hy]
    rfl

/-- The letters of a word in which the leaf `i` of the tree `t` is replaced by the word `u`:
the letters of `t` before the leaf, those of `u`, and the letters of `t` after the leaf. -/
theorem toList_toFreeMonoid_substAt (u : NonAssocWord α) (t : FreeMagma α) {i : ℕ}
    (hi : i < t.length) :
    FreeMonoid.toList (toFreeMonoid (substAt u t i)) =
      (FreeMonoid.toList (toFreeMonoid ((t : WithOne (FreeMagma α)) : NonAssocWord α))).take i ++
        FreeMonoid.toList (toFreeMonoid u) ++
        (FreeMonoid.toList (toFreeMonoid ((t : WithOne (FreeMagma α)) : NonAssocWord α))).drop
          (i + 1) := by
  induction t generalizing i with
  | ih1 a =>
    have h0 : i = 0 := by
      have : (FreeMagma.of a).length = 1 := rfl
      omega
    subst h0
    simp [substAt]
    rfl
  | ih2 x y hx hy =>
    have e : (((x * y : FreeMagma α) : WithOne (FreeMagma α)) : NonAssocWord α) =
        ((x : WithOne (FreeMagma α)) : NonAssocWord α) * ((y : WithOne (FreeMagma α)) :
          NonAssocWord α) := rfl
    have hl : (x * y).length = x.length + y.length := rfl
    have hxl := length_toList_toFreeMonoid_coe x
    have hyl := length_toList_toFreeMonoid_coe y
    rw [e, toList_toFreeMonoid_mul]
    by_cases h : i < x.length
    · have e1 : substAt u (x * y) i = substAt u x i * ((y : WithOne (FreeMagma α)) :
          NonAssocWord α) := by
        show (if i < x.length then _ else _) = _
        rw [if_pos h]
      rw [e1, toList_toFreeMonoid_mul, hx h, List.take_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega)]
      simp only [List.append_assoc]
    · have e1 : substAt u (x * y) i = ((x : WithOne (FreeMagma α)) : NonAssocWord α) *
          substAt u y (i - x.length) := by
        show (if i < x.length then _ else _) = _
        rw [if_neg h]
      have hi' : i - x.length < y.length := by omega
      have t1 : List.take i (FreeMonoid.toList (toFreeMonoid ((x : WithOne (FreeMagma α)) :
            NonAssocWord α)) ++ FreeMonoid.toList (toFreeMonoid ((y : WithOne (FreeMagma α)) :
            NonAssocWord α))) =
          FreeMonoid.toList (toFreeMonoid ((x : WithOne (FreeMagma α)) : NonAssocWord α)) ++
            List.take (i - x.length) (FreeMonoid.toList (toFreeMonoid
              ((y : WithOne (FreeMagma α)) : NonAssocWord α))) := by
        rw [List.take_append, List.take_of_length_le (by omega), hxl]
      have d1 : List.drop (i + 1) (FreeMonoid.toList (toFreeMonoid
            ((x : WithOne (FreeMagma α)) : NonAssocWord α)) ++ FreeMonoid.toList (toFreeMonoid
            ((y : WithOne (FreeMagma α)) : NonAssocWord α))) =
          List.drop (i - x.length + 1) (FreeMonoid.toList (toFreeMonoid
            ((y : WithOne (FreeMagma α)) : NonAssocWord α))) := by
        rw [List.drop_append, List.drop_of_length_le (by omega), hxl, List.nil_append]
        congr 1
        omega
      rw [e1, toList_toFreeMonoid_mul, hy hi', t1, d1]
      simp only [List.append_assoc]

/-- A tree has at least one leaf. -/
theorem freeMagma_length_pos (t : FreeMagma α) : 0 < t.length := by
  induction t with
  | ih1 a => exact Nat.one_pos
  | ih2 x y hx hy => exact Nat.add_pos_left hx _

/-- A non-empty word on the right can be cancelled. -/
theorem mul_coe_right_cancel {u v : NonAssocWord α} {y : FreeMagma α}
    (h : u * ((y : WithOne (FreeMagma α)) : NonAssocWord α) = v * (y : WithOne (FreeMagma α))) :
    u = v := by
  revert h
  refine WithOne.cases_on u ?_ fun m => ?_ <;> refine WithOne.cases_on v ?_ fun m' => ?_ <;>
    intro h
  · rfl
  · have h' : y = m' * y := WithOne.coe_injective ((one_mul _).symm.trans h)
    have hl : y.length = m'.length + y.length := congrArg FreeMagma.length h'
    have := freeMagma_length_pos m'
    omega
  · have h' : m * y = y := WithOne.coe_injective (h.trans (one_mul _))
    have hl : m.length + y.length = y.length := congrArg FreeMagma.length h'
    have := freeMagma_length_pos m
    omega
  · have h' : m * y = m' * y := WithOne.coe_injective h
    injection h' with h1 h2
    rw [h1]

/-- A non-empty word on the left can be cancelled. -/
theorem coe_mul_left_cancel {u v : NonAssocWord α} {x : FreeMagma α}
    (h : ((x : WithOne (FreeMagma α)) : NonAssocWord α) * u = (x : WithOne (FreeMagma α)) * v) :
    u = v := by
  revert h
  refine WithOne.cases_on u ?_ fun m => ?_ <;> refine WithOne.cases_on v ?_ fun m' => ?_ <;>
    intro h
  · rfl
  · have h' : x = x * m' := WithOne.coe_injective ((mul_one _).symm.trans h)
    have hl : x.length = x.length + m'.length := congrArg FreeMagma.length h'
    have := freeMagma_length_pos m'
    omega
  · have h' : x * m = x := WithOne.coe_injective (h.trans (mul_one _))
    have hl : x.length + m.length = x.length := congrArg FreeMagma.length h'
    have := freeMagma_length_pos m
    omega
  · have h' : x * m = x * m' := WithOne.coe_injective h
    injection h' with h1 h2
    rw [h2]

/-- The word put in the place of a leaf can be recovered: replacing the leaf `i` of a tree by
two words gives the same word only if the two are equal. -/
theorem substAt_injective (t : FreeMagma α) {i : ℕ} (hi : i < t.length) {u v : NonAssocWord α}
    (h : substAt u t i = substAt v t i) : u = v := by
  induction t generalizing i with
  | ih1 a =>
    have h0 : i = 0 := by
      have : (FreeMagma.of a).length = 1 := rfl
      omega
    subst h0
    simpa [substAt] using h
  | ih2 x y hx hy =>
    have hl : (x * y).length = x.length + y.length := rfl
    by_cases hi' : i < x.length
    · have e : ∀ w : NonAssocWord α, substAt w (x * y) i =
          substAt w x i * ((y : WithOne (FreeMagma α)) : NonAssocWord α) := fun w => by
        show (if i < x.length then _ else _) = _
        rw [if_pos hi']
      rw [e, e] at h
      exact hx hi' (mul_coe_right_cancel h)
    · have e : ∀ w : NonAssocWord α, substAt w (x * y) i =
          ((x : WithOne (FreeMagma α)) : NonAssocWord α) * substAt w y (i - x.length) :=
        fun w => by
          show (if i < x.length then _ else _) = _
          rw [if_neg hi']
      rw [e, e] at h
      exact hy (by omega) (coe_mul_left_cancel h)

end NonAssocWord

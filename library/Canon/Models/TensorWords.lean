import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Star.Free
import Mathlib.Data.Fintype.Vector

namespace TensorWords

/-- Reversal keeps the length of a strand word of the A1 strand set.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (the A1 strand set).
-/
theorem len_star (a : FreeMonoid Unit) : (star a).length = a.length := List.length_reverse

/-- A cast between two function types of words evaluates at the same word.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem cast_apply' {m n : ℕ} (e : (∀ w : List (Fin 2), w.length = m → ℚ) =
    (∀ w : List (Fin 2), w.length = n → ℚ)) (u : ∀ w : List (Fin 2), w.length = m → ℚ)
    (w : List (Fin 2)) (hw : w.length = n) (h : m = n) :
    cast e u w hw = u w (hw.trans h.symm) := by
  subst h; rfl

/-- A word of length `m + n` splits as a word of length `m` followed by one of length `n`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem split_len {w : List (Fin 2)} {m n : ℕ} (h : w.length = m + n) :
    ∃ p q, w = p ++ q ∧ p.length = m ∧ q.length = n :=
  ⟨w.take m, w.drop m, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

/-- Taking past a prefix of known length.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem tk2 {l₁ l₂ : List (Fin 2)} {n m : ℕ} (h : l₁.length = n) :
    (l₁ ++ l₂).take (n + m) = l₁ ++ l₂.take m := by
  subst h; simp [List.take_append, List.take_of_length_le]

/-- Dropping past a prefix of known length.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem dr2 {l₁ l₂ : List (Fin 2)} {n m : ℕ} (h : l₁.length = n) :
    (l₁ ++ l₂).drop (n + m) = l₂.drop m := by
  subst h; simp [List.drop_append, List.drop_of_length_le]

/-- Taking a whole word.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem tk0 {l : List (Fin 2)} {n : ℕ} (h : l.length = n) : l.take n = l :=
  List.take_of_length_le h.le

/-- Dropping a whole word.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem dr0 {l : List (Fin 2)} {n : ℕ} (h : l.length = n) : l.drop n = [] :=
  List.drop_of_length_le h.le

/-- Two concatenations with prefixes of equal length agree exactly when both parts agree.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem app_eq_iff {r s r' s' : List (Fin 2)} (h : r.length = r'.length) :
    r ++ s = r' ++ s' ↔ r = r' ∧ s = s' :=
  ⟨fun e => List.append_inj e h, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

/-- A word is the reverse of another exactly when the other is its reverse.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
theorem eq_rev_comm {p s : List (Fin 2)} : p = s.reverse ↔ s = p.reverse :=
  ⟨fun h => h ▸ (List.reverse_reverse s).symm, fun h => h ▸ (List.reverse_reverse p).symm⟩

/-- Reversal of basis words, between two equal lengths.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
def revEquiv {m n : ℕ} (h : m = n) : List.Vector (Fin 2) m ≃ List.Vector (Fin 2) n where
  toFun x := ⟨x.toList.reverse, by simp [h]⟩
  invFun y := ⟨y.toList.reverse, by simp [h]⟩
  left_inv x := List.Vector.toList_injective (by simp)
  right_inv y := List.Vector.toList_injective (by simp)

/-- A basis word of known length, as a vector.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
def vec (l : List (Fin 2)) {n : ℕ} (h : l.length = n) : List.Vector (Fin 2) n := ⟨l, h⟩

/-- The word of `vec l h` is `l`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
@[simp] theorem vec_toList (l : List (Fin 2)) {n : ℕ} (h : l.length = n) :
    (vec l h).toList = l := rfl

/-- The word of `revEquiv h x` is the reverse of the word of `x`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
@[simp] theorem revEquiv_val {m n : ℕ} (h : m = n) (x : List.Vector (Fin 2) m) :
    (revEquiv h x).toList = x.toList.reverse := rfl

/-- Rational functions on a proposition (a coordinate taken under a length hypothesis) form an
abelian group, pointwise. Mathlib's pointwise instances are indexed by types, not propositions.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
scoped instance propFunAddCommGroup (P : Prop) : AddCommGroup (P → ℚ) :=
  letI : Zero (P → ℚ) := ⟨fun _ => 0⟩
  letI : Add (P → ℚ) := ⟨fun f g h => f h + g h⟩
  letI : Neg (P → ℚ) := ⟨fun f h => -f h⟩
  letI : Sub (P → ℚ) := ⟨fun f g h => f h - g h⟩
  { add_assoc := fun f g k => funext fun h => add_assoc (f h) (g h) (k h)
    zero_add := fun f => funext fun h => zero_add (f h)
    add_zero := fun f => funext fun h => add_zero (f h)
    nsmul := fun n f h => n • f h
    nsmul_zero := fun f => funext fun h => zero_smul ℕ (f h)
    nsmul_succ := fun n f => funext fun h => succ_nsmul (f h) n
    zsmul := fun z f h => z • f h
    zsmul_zero' := fun f => funext fun h => zero_smul ℤ (f h)
    zsmul_succ' := fun n f => funext fun h => by
      change ((n.succ : ℤ) • f h) = (n : ℤ) • f h + f h
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    zsmul_neg' := fun n f => funext fun h => by
      change (Int.negSucc n) • f h = -(((n.succ : ℕ) : ℤ) • f h)
      rw [Int.negSucc_eq, neg_smul, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    sub_eq_add_neg := fun f g => funext fun h => sub_eq_add_neg (f h) (g h)
    neg_add_cancel := fun f => funext fun h => neg_add_cancel (f h)
    add_comm := fun f g => funext fun h => add_comm (f h) (g h) }

/-- Rational functions on a proposition form a `ℚ`-vector space, pointwise.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
scoped instance propFunModule (P : Prop) : Module ℚ (P → ℚ) where
  smul c f h := c * f h
  one_smul f := funext fun h => one_mul (f h)
  mul_smul c d f := funext fun h => mul_assoc c d (f h)
  smul_zero c := funext fun _ => mul_zero c
  smul_add c f g := funext fun h => mul_add c (f h) (g h)
  add_smul c d f := funext fun h => add_mul c d (f h)
  zero_smul f := funext fun h => zero_mul (f h)

end TensorWords

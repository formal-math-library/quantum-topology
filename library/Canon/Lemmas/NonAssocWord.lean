/-
Non-associative words and the sequences of letters under them.
-/
import Canon.Topology.Knot.Kontsevich.Word

/-!
# Erasing the parentheses of a non-associative word

The map `NonAssocWord.toFreeMonoid` erases the parentheses of a non-associative word.  Here are its
values on a letter, on a product and on the left-normed word `NonAssocWord.standard` of a
sequence, and the consequence that every finite sequence of letters is the sequence under some
non-associative word.
-/

namespace NonAssocWord

variable {α : Type*}

/-- Erasing the parentheses of a one-letter word gives the letter. -/
theorem toFreeMonoid_of (x : α) : toFreeMonoid (of x) = FreeMonoid.of x :=
  rfl

/-- The sequence of letters under a one-letter word. -/
theorem toList_toFreeMonoid_of (x : α) : FreeMonoid.toList (toFreeMonoid (of x)) = [x] :=
  rfl

/-- The sequence of letters under a product of two words is the concatenation of the sequences
under the factors. -/
theorem toList_toFreeMonoid_mul (u v : NonAssocWord α) :
    FreeMonoid.toList (toFreeMonoid (u * v)) =
      FreeMonoid.toList (toFreeMonoid u) ++ FreeMonoid.toList (toFreeMonoid v) := by
  rw [map_mul, FreeMonoid.toList_mul]

/-- The empty word has no letters. -/
theorem toList_toFreeMonoid_one : FreeMonoid.toList (toFreeMonoid (1 : NonAssocWord α)) = [] := by
  rw [map_one]
  rfl

/-- A word without letters is the empty word. -/
theorem eq_one_of_toList_toFreeMonoid_eq_nil {w : NonAssocWord α}
    (h : FreeMonoid.toList (toFreeMonoid w) = []) : w = 1 := by
  have key : ∀ m : FreeMagma α,
      FreeMonoid.toList (toFreeMonoid ((m : WithOne (FreeMagma α)) : NonAssocWord α)) ≠ [] := by
    intro m
    induction m with
    | ih1 x => exact List.cons_ne_nil x []
    | ih2 x y hx _ =>
      intro h0
      have e : ((x * y : FreeMagma α) : WithOne (FreeMagma α)) =
          (x : WithOne (FreeMagma α)) * (y : WithOne (FreeMagma α)) := WithOne.coe_mul x y
      rw [e, toList_toFreeMonoid_mul] at h0
      exact hx (List.append_eq_nil_iff.1 h0).1
  revert h
  refine WithOne.cases_on w (fun _ => rfl) fun m h => ?_
  exact absurd h (key m)

/-- Erasing the parentheses of the left-normed word of a sequence gives the sequence back. -/
theorem toFreeMonoid_standard (s : FreeMonoid α) : toFreeMonoid (standard s) = s := by
  have key : ∀ (l : List α) (w : NonAssocWord α),
      toFreeMonoid (l.foldl (fun w x => w * of x) w) = toFreeMonoid w * FreeMonoid.ofList l := by
    intro l
    induction l with
    | nil => intro w; exact (mul_one _).symm
    | cons x l ih =>
      intro w
      rw [List.foldl_cons, ih, map_mul, mul_assoc]
      rfl
  exact (key _ 1).trans (one_mul _)

/-- Every finite sequence of letters is the sequence under some non-associative word. -/
theorem exists_toList_toFreeMonoid_eq (l : List α) :
    ∃ w : NonAssocWord α, FreeMonoid.toList (toFreeMonoid w) = l :=
  ⟨standard (FreeMonoid.ofList l), by rw [toFreeMonoid_standard]; rfl⟩

end NonAssocWord

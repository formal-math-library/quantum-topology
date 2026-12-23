import Mathlib.Algebra.Free

namespace BracketText

/-- The fully bracketed text of a word: the letter is `x`, and a product `a b` is written as the
texts of `a` and `b` inside one pair of parentheses.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
def full : FreeMagma Unit → List Char
  | .of _ => ['x']
  | .mul a b => '(' :: (full a ++ full b ++ [')'])

/-- The printed text of a word: the letter is `x`, and a product `a b` is the fully bracketed
text of `a` followed by that of `b` (the outermost pair of parentheses is not written).
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
def text : FreeMagma Unit → List Char
  | .of _ => ['x']
  | .mul a b => full a ++ full b

/-- The text of a word as a factor: enclosed in an extra pair of parentheses when the word has
length more than one, left as it is otherwise.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
def bracket (w : FreeMagma Unit) : List Char :=
  if 1 < w.length then '(' :: (text w ++ [')']) else text w

/-- The fully bracketed text is the text as a factor.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
theorem full_eq_bracket : ∀ w : FreeMagma Unit, full w = bracket w
  | .of _ => rfl
  | .mul a b => by
    have ha := a.length_pos
    have hb := b.length_pos
    have h : 1 < (FreeMagma.mul a b).length := by
      change 1 < a.length + b.length
      omega
    rw [bracket, if_pos h]
    simp only [full, text, List.append_assoc]

/-- The fully bracketed text of a word is not empty.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
theorem full_ne_nil : ∀ w : FreeMagma Unit, full w ≠ []
  | .of _ => List.cons_ne_nil _ _
  | .mul _ _ => List.cons_ne_nil _ _

/-- Unique reading: when the fully bracketed text of a word followed by some letters equals that
of another word followed by others, the words are equal, and so are the letters that follow.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
theorem full_append_inj : ∀ (a a' : FreeMagma Unit) (r r' : List Char),
    full a ++ r = full a' ++ r' → a = a' ∧ r = r'
  | .of (), .of (), r, r', h => ⟨rfl, by simpa [full] using h⟩
  | .of (), .mul _ _, _, _, h => by simp [full] at h
  | .mul _ _, .of (), _, _, h => by simp [full] at h
  | .mul a b, .mul a' b', r, r', h => by
    simp only [full, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := full_append_inj a a' _ _ h
    obtain ⟨rfl, h2⟩ := full_append_inj b b' _ _ h1
    simp only [List.nil_append, List.cons.injEq, true_and] at h2
    exact ⟨rfl, h2⟩

/-- Two words with the same fully bracketed text are equal.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
theorem full_injective : Function.Injective full := fun a a' h =>
  (full_append_inj a a' [] [] (by simpa using h)).1

/-- The printed text of a word is not empty.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
theorem text_ne_nil : ∀ w : FreeMagma Unit, text w ≠ []
  | .of _ => List.cons_ne_nil _ _
  | .mul a _ => fun h => full_ne_nil a (List.append_eq_nil_iff.1 h).1

/-- Two words with the same printed text are equal: the printed text, outer parentheses dropped,
still determines the word.
See more: none; ours, plumbing for the printed product.
Catalogue: none; auxiliary to qt-con-product-of-two-non-associative-monomials. -/
theorem text_injective : Function.Injective text
  | .of (), .of (), _ => rfl
  | .of (), .mul a b, h => by
    have ha := List.length_pos_iff.2 (full_ne_nil a)
    have hb := List.length_pos_iff.2 (full_ne_nil b)
    have := congrArg List.length h
    simp only [text, List.length_cons, List.length_nil, List.length_append] at this
    omega
  | .mul a b, .of (), h => by
    have ha := List.length_pos_iff.2 (full_ne_nil a)
    have hb := List.length_pos_iff.2 (full_ne_nil b)
    have := congrArg List.length h
    simp only [text, List.length_cons, List.length_nil, List.length_append] at this
    omega
  | .mul a b, .mul a' b', h => by
    obtain ⟨rfl, h1⟩ := full_append_inj a a' _ _ h
    rw [full_injective h1]

end BracketText

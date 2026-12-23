/-
Bracketings with bundles of three strands at given places.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowBrackets

/-!
# Brackets with bundles

Windows at separated places share their brackets: every cut between windows has a bundle of three
strands at the place of each window, bracketed to the right above the window and to the left below
it, and one window changes one bundle.

## Main definitions

* `SkeinStructure.NullType.bundleWord`: the brackets with bundles at the marked places.

## Main results

* `SkeinStructure.NullType.exists_substAt_bundleWord`: one bundle as a word put at a leaf.
-/

open Kontsevich (Level)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion

namespace SkeinStructure.NullType

/-- A bundle bracketed to the right or to the left. -/
def bundle (right : Bool) : FreeMagma Unit :=
  if right then leaf * (leaf * leaf) else leaf * leaf * leaf

/-- The marked places are those of bundles that do not overlap. -/
def Spaced (f : ℕ → Option Bool) : Prop :=
  ∀ a, f a ≠ none → f (a + 1) = none ∧ f (a + 2) = none

/-- The brackets of `n` letters with bundles at the marked places. -/
def bundleWord (f : ℕ → Option Bool) : ℕ → NonAssocWord Unit
  | 0 => 1
  | 1 => NonAssocWord.of ()
  | 2 => NonAssocWord.of () * NonAssocWord.of ()
  | n + 3 =>
    match f n with
    | none => bundleWord f (n + 2) * NonAssocWord.of ()
    | some b => bundleWord f n * (bundle b : FreeMagma Unit)

/-- The brackets have `n` letters. -/
theorem length_bundleWord (f : ℕ → Option Bool) : ∀ n, (bundleWord f n).length = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    rw [bundleWord]
    cases f n with
    | none =>
      rw [NonAssocWord.length_mul, length_bundleWord f (n + 2)]
      rfl
    | some b =>
      rw [NonAssocWord.length_mul, length_bundleWord f n]
      cases b <;> rfl

/-- A word with letters is a bracketing. -/
theorem exists_eq_coe_of_pos {w : NonAssocWord Unit} (h : 0 < w.length) :
    ∃ t : FreeMagma Unit, w = (t : NonAssocWord Unit) := by
  rcases w with _ | t
  · exact absurd h (lt_irrefl 0)
  · exact ⟨t, rfl⟩

/-- The brackets of a cut with letters. -/
theorem exists_bundleWord_eq_coe (f : ℕ → Option Bool) {n : ℕ} (hn : 0 < n) :
    ∃ t : FreeMagma Unit, t.length = n ∧ bundleWord f n = (t : NonAssocWord Unit) := by
  obtain ⟨t, ht⟩ := exists_eq_coe_of_pos (w := bundleWord f n) (by rwa [length_bundleWord])
  exact ⟨t, by rw [← NonAssocWord.length_coe, ← ht, length_bundleWord], ht⟩

/-- Marks beyond the last place of a bundle are not seen. -/
theorem bundleWord_congr {f g : ℕ → Option Bool} :
    ∀ {n}, (∀ a, a + 3 ≤ n → f a = g a) → bundleWord f n = bundleWord g n
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, h => by
    rw [bundleWord, bundleWord, h n le_rfl,
      bundleWord_congr (n := n + 2) fun a ha => h a (by omega),
      bundleWord_congr (n := n) fun a ha => h a (by omega)]

/-- **One bundle among others** is a word put at one leaf of brackets that do not depend on the
way it is bracketed. -/
theorem exists_substAt_bundleWord {f : ℕ → Option Bool} (hf : Spaced f) {a : ℕ} (ha : f a ≠ none) :
    ∀ {n}, a + 3 ≤ n → ∃ t : FreeMagma Unit, t.length + 2 = n ∧ ∀ b,
      bundleWord (Function.update f a (some b)) n =
        NonAssocWord.substAt (bundle b : NonAssocWord Unit) t a
  | n + 3, hn => by
    have hup : ∀ b c, c ≠ a → Function.update f a (some b) c = f c :=
      fun b c hc => Function.update_of_ne hc _ _
    by_cases hna : n = a
    · subst hna
      have hcongr : ∀ b, bundleWord (Function.update f n (some b)) n = bundleWord f n := fun b =>
        bundleWord_congr fun c hc => hup b c (by omega)
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · refine ⟨leaf, rfl, fun b => ?_⟩
        rw [bundleWord, Function.update_self]
        exact one_mul _
      · obtain ⟨u, hu, hu'⟩ := exists_bundleWord_eq_coe f hpos
        refine ⟨u * leaf, by show u.length + 1 + 2 = _; omega, fun b => ?_⟩
        rw [bundleWord, Function.update_self, substAt_mul, if_neg (by omega), hu,
          Nat.sub_self, hcongr, hu']
        rfl
    · have hlt : a + 3 ≤ n + 2 := by omega
      cases hfn : f n with
      | none =>
        obtain ⟨t, ht, ht'⟩ := exists_substAt_bundleWord hf ha hlt
        refine ⟨t * leaf, by show t.length + 1 + 2 = _; omega, fun b => ?_⟩
        rw [bundleWord, hup b n hna, hfn, substAt_mul, if_pos (by omega)]
        simp only [ht' b]
        rfl
      | some c =>
        have hn3 : a + 3 ≤ n := by
          have h1 := hf a ha
          rcases Nat.lt_or_ge n (a + 3) with h | h
          · rcases (show n = a + 1 ∨ n = a + 2 by omega) with rfl | rfl <;> simp_all
          · exact h
        obtain ⟨t, ht, ht'⟩ := exists_substAt_bundleWord hf ha hn3
        refine ⟨t * bundle c, by
          show t.length + (bundle c).length + 2 = _
          cases c <;> simp [bundle, FreeMagma.length] <;> omega, fun b => ?_⟩
        rw [bundleWord, hup b n hna, hfn, substAt_mul, if_pos (by omega)]
        simp only [ht' b]

end SkeinStructure.NullType

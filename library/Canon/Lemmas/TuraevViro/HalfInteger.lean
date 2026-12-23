/-
Admissible triples of half-integer colours in terms of the doubled colours.
-/
import Canon.TuraevViro.HalfIntegerAdmissible
import Canon.TuraevViro.Admissible
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible triples of half-integer colours and doubled colours

The triple of the halves of three natural numbers is an admissible triple of half-integer colours
exactly when the three numbers form an admissible triple of integer colours.  The statement is
decidable on the right, which settles concrete cases.  Admissibility of a triple depends only on
the multiset of its three entries.
-/

namespace TuraevViro.HalfInteger

/-- The triple `(a/2, b/2, c/2)` of halves of natural numbers is an admissible triple of
half-integer colours at the level `r` exactly when `(a, b, c)` is an admissible triple of integer
colours. -/
theorem isAdmissibleTriple_natCast_div_two_iff (r a b c : ℕ) :
    IsAdmissibleTriple r (a / 2) (b / 2) (c / 2) ↔ Admissible r a b c := by
  unfold Admissible
  constructor
  · rintro ⟨⟨a', b', c', ⟨hra, hrb, hrc⟩, ha, hb, hc⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hsum⟩
    have ha' : a = a' := by
      have : (a : ℚ) = a' := by linarith
      exact_mod_cast this
    have hb' : b = b' := by
      have : (b : ℚ) = b' := by linarith
      exact_mod_cast this
    have hc' : c = c' := by
      have : (c : ℚ) = c' := by linarith
      exact_mod_cast this
    subst ha' hb' hc'
    refine ⟨hra, hrb, hrc, ?_, ?_, ?_, ?_, ?_⟩
    · have : (c : ℚ) ≤ a + b := by linarith
      exact_mod_cast this
    · have : (a : ℚ) ≤ b + c := by linarith
      exact_mod_cast this
    · have : (b : ℚ) ≤ c + a := by linarith
      exact_mod_cast this
    · have h : ((a + b + c : ℕ) : ℤ) = 2 * s := by
        have : ((a : ℚ) + b + c) = 2 * s := by linarith
        exact_mod_cast this
      have hs0 : 0 ≤ s := by omega
      exact ⟨s.toNat, by omega⟩
    · have : ((a : ℚ) + b + c + 4) ≤ 2 * r := by linarith
      exact_mod_cast this
  · rintro ⟨hra, hrb, hrc, h1, h2, h3, ⟨s, hs⟩, hsum⟩
    have h1' : (c : ℚ) ≤ a + b := by exact_mod_cast h1
    have h2' : (a : ℚ) ≤ b + c := by exact_mod_cast h2
    have h3' : (b : ℚ) ≤ c + a := by exact_mod_cast h3
    have hs' : ((a : ℚ) + b + c) = s + s := by exact_mod_cast hs
    have hsum' : ((a : ℚ) + b + c + 4) ≤ 2 * r := by exact_mod_cast hsum
    refine ⟨⟨a, b, c, ⟨hra, hrb, hrc⟩, rfl, rfl, rfl⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨s, ?_⟩, by linarith⟩
    push_cast
    linarith

/-- Admissibility of a triple of half-integer colours in terms of the multiset of the three
colours. -/
theorem isAdmissibleTriple_iff_multiset (r : ℕ) (i j k : ℚ) :
    IsAdmissibleTriple r i j k ↔
      (∀ p ∈ ({i, j, k} : Multiset ℚ), (∃ a : ℕ, a + 2 ≤ r ∧ p = a / 2) ∧
          2 * p ≤ ({i, j, k} : Multiset ℚ).sum) ∧
        (∃ s : ℤ, ({i, j, k} : Multiset ℚ).sum = s) ∧ ({i, j, k} : Multiset ℚ).sum ≤ r - 2 := by
  simp only [IsAdmissibleTriple, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.sum_cons, Multiset.sum_singleton, forall_eq_or_imp, forall_eq,
    ← add_assoc]
  constructor
  · rintro ⟨⟨a, b, c, ⟨ha, hb, hc⟩, rfl, rfl, rfl⟩, ⟨h1, h2, h3⟩, hs, hsum⟩
    exact ⟨⟨⟨⟨a, ha, rfl⟩, by linarith⟩, ⟨⟨b, hb, rfl⟩, by linarith⟩, ⟨⟨c, hc, rfl⟩, by linarith⟩⟩,
      hs, hsum⟩
  · rintro ⟨⟨⟨⟨a, ha, rfl⟩, h1⟩, ⟨⟨b, hb, rfl⟩, h2⟩, ⟨⟨c, hc, rfl⟩, h3⟩⟩, hs, hsum⟩
    exact ⟨⟨a, b, c, ⟨ha, hb, hc⟩, rfl, rfl, rfl⟩, ⟨by linarith, by linarith, by linarith⟩, hs,
      hsum⟩

/-- Admissibility of a triple of half-integer colours depends only on the multiset of the three
colours. -/
theorem isAdmissibleTriple_congr {r : ℕ} {i j k i' j' k' : ℚ}
    (h : ({i, j, k} : Multiset ℚ) = {i', j', k'}) :
    IsAdmissibleTriple r i j k ↔ IsAdmissibleTriple r i' j' k' := by
  rw [isAdmissibleTriple_iff_multiset, isAdmissibleTriple_iff_multiset, h]

end TuraevViro.HalfInteger

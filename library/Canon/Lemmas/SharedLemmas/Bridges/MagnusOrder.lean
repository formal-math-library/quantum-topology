import Canon.GroupTheory.MagnusOrder
import Canon.Lemmas.Braid.Combing.LexOrder

/-!
# The two Magnus orders of a free group

`Braid.magnusOrd k` compares Magnus expansions at the first word where they differ, on the free
group on `k` letters. It is the official order `FreeGroup.MagnusLT`, which allows any linearly
ordered set of letters, for the letters `Fin k`.
-/

namespace SharedLemmas

/-- The comparison of Magnus expansions used for pure braid groups is the Magnus ordering of the
free group on `k` letters. -/
theorem magnusOrd_eq_magnusLT (k : ℕ) : Braid.magnusOrd k = FreeGroup.MagnusLT := by
  have h : ∀ w w' : List (Fin k), FreeGroup.WordPrecedes w w' ↔ List.Shortlex (· < ·) w w' :=
    fun w w' => List.shortlex_def.symm
  ext u v
  simp only [Braid.magnusOrd, FreeGroup.SeriesLT, FreeGroup.MagnusLT, h]

end SharedLemmas

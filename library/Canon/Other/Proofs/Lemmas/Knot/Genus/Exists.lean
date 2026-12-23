import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Existence
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Existence

/-!
# Every knot has a genus

By Seifert's algorithm every knot bounds a Seifert surface, and each of them has a genus, so
there is a least one.

## Main results

* `Canon.Knot.exists_hasSeifertGenus`
-/

namespace Canon.Knot

/-- Every knot has a genus. -/
theorem exists_hasSeifertGenus (K : Knot) : ∃ g, K.1.HasSeifertGenus g := by
  classical
  obtain ⟨F⟩ := K.1.nonempty_seifertSurface K.2.ge
  have h : ∃ g, ∃ F : SeifertSurface K.1, F.HasGenus g :=
    ⟨_, F, F.exists_hasGenus.choose_spec⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun g hg => Nat.find_min' h hg⟩

end Canon.Knot

import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldPresentation
import Canon.Lemmas.NormalSurfaces.SeifertClass.Reversal
import Canon.Published3.Seifert.RelatorBlock
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The blocks of the long relator of an orbifold group

The proofs about normal surfaces list the letters of the blocks of the long relator of the group of
a closed orbifold. These lists are the reduced words of the official blocks, with the names of the
generators changed. So are the words of the handles and crosscaps.

## Main results

* `Published3.Links.RelatorBlock.map_mk_blockLetters`,
  `Published3.Links.RelatorBlock.toWord_relatorBlock`
* `Published3.Links.RelatorBlock.map_handleWord`
-/

namespace Published3.Links.RelatorBlock

open NormalSurfaces.SeifertClass Seifert SeifertPresentation

variable {ε : Bool} {g r : ℕ}

/-- **The letters of a block** spell the official block. -/
theorem map_mk_blockLetters (t : Fin r ⊕ Fin g) :
    FreeGroup.map (generatorEquiv g r ε) (.mk (blockLetters ε g r t)) = relatorBlock ε t := by
  cases ε <;> cases t <;> rfl

/-- The letters of a block are the reduced word of the official block. -/
theorem toWord_relatorBlock [DecidableEq (Generator g r ε)] (t : Fin r ⊕ Fin g) :
    (relatorBlock ε t).toWord =
      (blockLetters ε g r t).map fun l => (generatorEquiv g r ε l.1, l.2) := by
  rw [← map_mk_blockLetters, FreeGroup.map.mk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  cases ε <;> cases t <;> simp [blockLetters, FreeGroup.IsReduced, generatorEquiv]

/-- **The word of a handle or of a crosscap** is the official block. -/
theorem map_handleWord (j : Fin g) :
    FreeGroup.map (generatorEquiv g r ε) (handleWord ε g r j) = relatorBlock ε (.inr j) := by
  cases ε <;> rfl

end Published3.Links.RelatorBlock

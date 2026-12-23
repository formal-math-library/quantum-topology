/-
The automorphisms used in genus four.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourOps
import Canon.Lemmas.StableMappingClass.Torelli.GenusChecks

/-!
# The automorphisms of genus four

To the twists of genus four and to the twists and seeds along the four triples of handles we add
one automorphism given by tables, which conjugates the first three handles.  Chains of eight
curves are written with it.

## Main definitions

* `StableMappingClass.WordTable.fourAuts`: the automorphisms.
* `StableMappingClass.WordTable.fourPairs`: their tables.
-/

noncomputable section

namespace StableMappingClass.WordTable

/-- The triples of four handles, the `m`-th leaving out the handle `m`. -/
def fourTriples : List (Fin 3 ↪o Fin 4) := (List.finRange 4).map Fin.succAboveOrderEmb

/-- The automorphism that conjugates the first three handles, by its tables. -/
def outerPair : TablePair 4 where
  images :=
    [[0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 0, 6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3,
    8, 0, 9, 1], [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 2, 6, 15, 7, 12, 4, 13, 5,
    10, 2, 11, 3, 8, 0, 9, 1], [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 4, 6, 15, 7,
    12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1], [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6], [0, 8,
    1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 8, 6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9,
    1], [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 10, 6, 15, 7, 12, 4, 13, 5, 10, 2, 11,
    3, 8, 0, 9, 1], [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 12, 6, 15, 7, 12, 4, 13,
    5, 10, 2, 11, 3, 8, 0, 9, 1], [14]]
  preimages :=
    [[6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6,
    14, 7], [6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1, 2, 0, 8, 1, 9, 2, 10, 3, 11, 4,
    12, 5, 13, 6, 14, 7], [6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1, 4, 0, 8, 1, 9, 2,
    10, 3, 11, 4, 12, 5, 13, 6, 14, 7], [6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1, 6,
    14], [6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1, 8, 0, 8, 1, 9, 2, 10, 3, 11, 4, 12,
    5, 13, 6, 14, 7], [6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1, 10, 0, 8, 1, 9, 2, 10,
    3, 11, 4, 12, 5, 13, 6, 14, 7], [6, 15, 7, 12, 4, 13, 5, 10, 2, 11, 3, 8, 0, 9, 1, 12, 0, 8,
    1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7], [14]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The automorphisms. -/
def fourAuts : List (MulAut (FreeGroup (Fin 4 ⊕ Fin 4))) :=
  genusAuts 4 fourTriples ++ [outerPair.aut]

/-- Their tables. -/
def fourPairs : List (List (List ℕ) × List (List ℕ)) :=
  genusTables 4 fourTriples ++ [(outerPair.images, outerPair.preimages)]

/-- The tables are those of the automorphisms. -/
theorem tabled_fourPairs : Tabled 4 fourPairs fourAuts :=
  (tabled_genusTables fourTriples).append
    (.cons ⟨outerPair.represents, outerPair.represents_inv⟩ .nil)

/-- The list written out is the list of tables. -/
theorem withInverseTables_fourPairs : withInverseTables fourPairs = fourOps := by
  decide +kernel

end StableMappingClass.WordTable

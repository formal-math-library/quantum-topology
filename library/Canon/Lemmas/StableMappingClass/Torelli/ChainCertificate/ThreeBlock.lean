/-
The tables of the twists and the seed of genus three, written out.
-/
import Canon.Lemmas.StableMappingClass.Torelli.GenusChecks

/-!
# The tables of genus three

The tables of the twists of genus three and of the seed, each followed by the inverse.

## Main definitions

* `StableMappingClass.WordTable.threeBlock`: the tables.
-/

namespace StableMappingClass.WordTable

/-- The tables, written out. -/
def threeBlock : List (List (List ℕ)) :=
    [[[0], [2], [4], [6, 1], [8], [10]], [[0], [2], [4], [6, 0], [8], [10]], [[0, 6], [2], [4],
    [6], [8], [10]], [[0, 7], [2], [4], [6], [8], [10]], [[0], [2], [4], [6], [8, 3], [10]],
    [[0], [2], [4], [6], [8, 2], [10]], [[0], [2, 8], [4], [6], [8], [10]], [[0], [2, 9], [4],
    [6], [8], [10]], [[0, 9, 3, 6, 0], [1, 7, 2, 8, 2], [4], [1, 7, 2, 8, 6], [3, 6, 0], [10]],
    [[7, 2, 8], [9, 3, 6, 0, 2], [4], [9, 3, 6, 0, 6], [8, 1, 7, 2, 8], [10]], [[0], [2], [4],
    [6], [8, 3], [10]], [[0], [2], [4], [6], [8, 2], [10]], [[0], [2, 8], [4], [6], [8], [10]],
    [[0], [2, 9], [4], [6], [8], [10]], [[0], [2], [4], [6], [8], [10, 5]], [[0], [2], [4], [6],
    [8], [10, 4]], [[0], [2], [4, 10], [6], [8], [10]], [[0], [2], [4, 11], [6], [8], [10]],
    [[0], [2, 11, 5, 8, 2], [3, 9, 4, 10, 4], [6], [3, 9, 4, 10, 8], [5, 8, 2]], [[0], [9, 4,
    10], [11, 5, 8, 2, 4], [6], [11, 5, 8, 2, 8], [10, 3, 9, 4, 10]], [[0, 6, 1, 7, 2, 8, 3, 0,
    2, 9, 3, 6, 0, 7, 1], [0, 6, 1, 7, 2], [4], [0, 6, 1, 7, 2, 8, 3, 6, 2, 9, 3, 6, 0, 7, 1],
    [8], [10]], [[2, 9, 3, 6, 0, 7, 0, 6, 1, 7, 2, 8, 3], [2, 9, 3, 6, 0, 7, 1, 2, 8], [4], [2,
    9, 3, 6, 0, 7, 1, 6, 0, 6, 1, 7, 2, 8, 3], [8], [10]]]

/-- The list written out is the list of tables. -/
theorem withInverseTables_blockTables : withInverseTables blockTables = threeBlock := by
  decide +kernel

end StableMappingClass.WordTable

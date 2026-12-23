/-
The twists of genus three as products of stages.
-/
import Canon.Lemmas.StableMappingClass.Torelli.WordTable

/-!
# The twists as products of stages in genus three

Letters `2 i` and `2 i + 1` stand for the `i`-th stage and its inverse.

## Main definitions

* `StableMappingClass.WordTable.threeTwists`: the products, in the order of the twists.
-/

namespace StableMappingClass.WordTable

/-- The products of stages that give the ten twists. -/
def threeTwists : List (List ℕ) :=
    [[0], [13, 7, 5, 9, 11, 0, 7, 13, 9, 7, 5, 0, 3, 0, 2, 1, 4, 6, 8, 12, 6, 1, 10, 8, 4, 6,
    12], [4], [3, 7, 5, 9, 7, 11, 0, 9, 2, 4, 6, 12, 7, 5, 3, 8, 1, 10, 6, 8, 4, 6, 2], [2], [4],
    [3, 7, 5, 9, 7, 11, 0, 9, 2, 4, 6, 12, 7, 5, 3, 8, 1, 10, 6, 8, 4, 6, 2], [8], [8, 10, 9],
    [6]]

end StableMappingClass.WordTable

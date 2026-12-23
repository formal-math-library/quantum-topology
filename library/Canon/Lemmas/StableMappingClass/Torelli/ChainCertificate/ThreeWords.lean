/-
The words of the conjugates of the seed in genus three.
-/
import Canon.Lemmas.StableMappingClass.Torelli.WordTable

/-!
# The chain conjugates in genus three

Letters `0, …, 19` are the twists of genus three and their inverses, alternately.  Each list of
words gives the product of the conjugates of the seed by these words; the products correspond to
chains of four and six curves in the chain with the last curve `b`.

## Main definitions

* `StableMappingClass.WordTable.chainFactors`: the lists of words.
* `StableMappingClass.WordTable.chainWords`: all words in them and the empty one.
* `StableMappingClass.WordTable.threeStages`: the programs of the stages.

## Main results

* `StableMappingClass.WordTable.getLast?_chainFactors`: the last word begins with an inverse stage.
-/

namespace StableMappingClass.WordTable

/-- The words of the conjugates that make up each product. -/
def chainFactors : List (List (List ℕ)) :=
    [[[3, 9, 5, 5]], [[18, 3, 9, 5, 5]], [[14, 18, 3, 9, 5, 5]], [[15, 16, 14, 14, 18, 3, 9, 5,
    5]], [[4, 18, 3, 9, 5, 5]], [[14, 4, 18, 3, 9, 5, 5]], [[15, 16, 14, 14, 4, 18, 3, 9, 5, 5]],
    [[18, 14, 4, 18, 3, 9, 5, 5]], [[15, 16, 14, 18, 14, 4, 18, 3, 9, 5, 5]], [[16, 14, 18, 14,
    4, 18, 3, 9, 5, 5]], [[8, 4, 18, 3, 9, 5, 5]], [[14, 8, 4, 18, 3, 9, 5, 5]], [[15, 16, 14,
    14, 8, 4, 18, 3, 9, 5, 5]], [[18, 14, 8, 4, 18, 3, 9, 5, 5]], [[15, 16, 14, 18, 14, 8, 4, 18,
    3, 9, 5, 5]], [[16, 14, 18, 14, 8, 4, 18, 3, 9, 5, 5]], [[4, 18, 14, 8, 4, 18, 3, 9, 5, 5]],
    [[15, 16, 14, 4, 18, 14, 8, 4, 18, 3, 9, 5, 5]], [[16, 14, 4, 18, 14, 8, 4, 18, 3, 9, 5, 5]],
    [[18, 16, 14, 4, 18, 14, 8, 4, 18, 3, 9, 5, 5]], [[0, 8, 4, 18, 3, 9, 5, 5]], [[14, 0, 8, 4,
    18, 3, 9, 5, 5]], [[15, 16, 14, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[18, 14, 0, 8, 4, 18, 3, 9,
    5, 5]], [[15, 16, 14, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[16, 14, 18, 14, 0, 8, 4, 18, 3, 9,
    5, 5]], [[4, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[15, 16, 14, 4, 18, 14, 0, 8, 4, 18, 3, 9,
    5, 5]], [[16, 14, 4, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[18, 16, 14, 4, 18, 14, 0, 8, 4, 18,
    3, 9, 5, 5]], [[8, 4, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[15, 16, 14, 8, 4, 18, 14, 0, 8, 4,
    18, 3, 9, 5, 5]], [[16, 14, 8, 4, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[18, 16, 14, 8, 4, 18,
    14, 0, 8, 4, 18, 3, 9, 5, 5]], [[4, 18, 16, 14, 8, 4, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]], [[3,
    9, 5, 17, 6, 19, 5, 5], [3, 9, 5, 19, 15, 15, 9, 2, 5, 8, 6, 19, 17, 0, 8, 7, 19]], [[15, 16,
    14, 3, 9, 5, 17, 6, 19, 5, 5], [15, 16, 14, 3, 9, 5, 19, 15, 15, 9, 2, 5, 8, 6, 19, 17, 0, 8,
    7, 19]], [[16, 14, 3, 9, 5, 17, 6, 19, 5, 5], [16, 14, 3, 9, 5, 19, 15, 15, 9, 2, 5, 8, 6,
    19, 17, 0, 8, 7, 19]], [[18, 16, 14, 3, 9, 5, 17, 6, 19, 5, 5], [18, 16, 14, 3, 9, 5, 19, 15,
    15, 9, 2, 5, 8, 6, 19, 17, 0, 8, 7, 19]], [[4, 18, 16, 14, 3, 9, 5, 17, 6, 19, 5, 5], [4, 18,
    16, 14, 3, 9, 5, 19, 15, 15, 9, 2, 5, 8, 6, 19, 17, 0, 8, 7, 19]], [[8, 4, 18, 16, 14, 3, 9,
    5, 17, 6, 19, 5, 5], [8, 4, 18, 16, 14, 3, 9, 5, 19, 15, 15, 9, 2, 5, 8, 6, 19, 17, 0, 8, 7,
    19]], [[0, 8, 4, 18, 16, 14, 3, 9, 5, 17, 6, 19, 5, 5], [0, 8, 4, 18, 16, 14, 3, 9, 5, 19,
    15, 15, 9, 2, 5, 8, 6, 19, 17, 0, 8, 7, 19]], [[7, 9, 1, 2, 1, 3, 0, 8, 6, 4, 18, 16, 14, 8,
    4, 18, 14, 0, 8, 4, 18, 3, 9, 5, 5]]]

/-- All the words, and the empty one. -/
def chainWords : List (List ℕ) := [] :: chainFactors.flatten

/-- The chain of six twists and one more twist, as programs. -/
def threeStages : List (List ℕ) :=
    [[0], [8], [4], [18], [14], [15, 16, 14], [7, 9, 1, 2, 0, 3, 0, 8, 6]]

/-- The last product is the conjugate of an earlier one by the inverse of the last stage.  So its
word begins with the program of the inverse, which differs from that of the stage in one letter. -/
theorem getLast?_chainFactors : chainFactors.getLast? =
    some ((chainFactors.getD 34 []).map fun w => invWord (threeStages.getD 6 []) ++ w) := by
  decide +kernel

end StableMappingClass.WordTable

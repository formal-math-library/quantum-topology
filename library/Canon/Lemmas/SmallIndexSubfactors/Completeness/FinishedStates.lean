import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.Families
import Canon.Lemmas.SmallIndexSubfactors.Vines.FamilyLeaf

/-!
# The finished states of the search between four and five

The search for squared modulus in `(4, 5)` leaves these finished states, recorded from the first
depth above the chain, for an even and for an odd number of chain edges. For each a certificate
shows, from the rows of the first graph, that it is one translate of a family. The order of the
units is immaterial, as the test compares states up to relabelling.

## Main definitions

* `SmallIndexSubfactors.finishedEven`, `SmallIndexSubfactors.finishedOdd`: the states with their
  certificates.

## Main results

* `SmallIndexSubfactors.check_of_mem_finished`: the families of the certificates pass their check.
-/

open SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines SmallIndexSubfactors.Translates

namespace SmallIndexSubfactors

/-- The finished states behind an even number of chain edges. -/
def finishedEven : List (List LevelUnits × FamilyCert) :=
  [([.odd [([1], [1]), ([1], [1]), ([1], [1])],
     .even [] []],
    { family := familyOneEven
      y := [[1], [1], [1]]
      σ := [0, 1]
      factor := [1] }),
   ([.odd [([1], [1]), ([1], [1])],
     .even [Sum.inl [1, 1]] [Sum.inl [1, 1]],
     .odd []],
    { family := familyTenEven
      y := [[0, 1], [0, 1], [2]]
      σ := [-2, 0, 1]
      factor := [1] }),
   ([.odd [([1], [1]), ([1], [1])],
     .even [Sum.inl [1, 1]] [Sum.inl [0, 1], Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]],
     .odd []],
    { family := familyTenEven
      y := [[0, 1], [0, 1], [2]]
      σ := [-2, 0, 1]
      factor := [1] }),
   ([.odd [([1], [1]), ([1], [1])],
     .even [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]] [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]],
     .odd [([0, 0, 1], [1, 0, 0]), ([1, 0, 0], [0, 0, 1])],
     .even [Sum.inl [0, 1]] [Sum.inl [1, 0]],
     .odd []],
    { family := familyEightEven
      y := [[0, -1, 0, 1], [0, -2, 0, 1], [-1, 0, 1], [-1, 0, 1], [0, 0, 1], [0, 1], [0, 1], [1]]
      σ := [1, 0, -3, 0, 1]
      factor := [1] })]

/-- The finished states behind an odd number of chain edges. -/
def finishedOdd : List (List LevelUnits × FamilyCert) :=
  [([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
     .odd []],
    { family := familyOneOdd
      y := [[1], [1], [1]]
      σ := [0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
     .odd []],
    { family := familyOneOdd
      y := [[1], [1], [1]]
      σ := [0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
     .odd []],
    { family := familyOneOdd
      y := [[1], [1], [1]]
      σ := [0, 1]
      factor := [1] }),
   ([.even [Sum.inr ([1], [1])] [Sum.inr ([1], [1])],
     .odd [([1, 1], [1, 1])],
     .even [] []],
    { family := familyTenOdd
      y := [[0, 1], [0, 1], [2]]
      σ := [-2, 0, 1]
      factor := [1] }),
   ([.even [Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 1], [1, 1])],
     .even [] []],
    { family := familyTenOdd
      y := [[0, 1], [0, 1], [2]]
      σ := [-2, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 1], [1, 1])],
     .even [] []],
    { family := familyTenOdd
      y := [[0, 1], [0, 1], [2]]
      σ := [-2, 0, 1]
      factor := [1] }),
   ([.even [Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1]],
     .odd [([0, 1], [1, 0]), ([1, 0], [1, 0])],
     .even [Sum.inl [1, 1]] [Sum.inr ([0, 1], [1, 0])],
     .odd []],
    { family := familySeven
      y := [[-2, 0, 1], [-2, 0, 1], [0, 1], [0, 1], [2]]
      σ := [0, -3, 0, 1]
      factor := [1] }),
   ([.even [Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1]],
     .odd [([0, 1], [1, 0]), ([1, 0], [1, 0])],
     .even [Sum.inl [0, 1], Sum.inl [1, 0]] [],
     .odd []],
    { family := familyTwo
      y := [[-1, 0, 1], [-1, 0, 1], [0, 1], [0, 1], [1], [1]]
      σ := [0, -2, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [] [Sum.inr ([0, 1], [1, 0])],
     .odd []],
    { family := familyTwo
      y := [[0, 0, 1], [-2, 0, 1], [0, 1], [0, 1]]
      σ := [0, -2, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inr ([0, 1], [0, 1]), Sum.inl [1, 0]] [Sum.inl [0, 1], Sum.inl [1, 1]],
     .odd []],
    { family := familyFourteen
      y := [[2, 0, -3, 0, 1], [5, 0, -5, 0, 1], [0, -2, 0, 1], [0, -1, 0, 1], [-1, 0, 1],
            [-1, 0, 1], [-2, 0, 1]]
      σ := [0, 5, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [0, 1], Sum.inl [1, 0]] [Sum.inl [1, 1]],
     .odd []],
    { family := familySeven
      y := [[-1, 0, 1], [-3, 0, 1], [0, 1], [0, 1], [1], [1]]
      σ := [0, -3, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [0, 1], Sum.inl [1, 0], Sum.inl [1, 0]] [Sum.inl [1, 0], Sum.inl [1, 1]],
     .odd []],
    { family := familyFourteen
      y := [[2, 0, -3, 0, 1], [5, 0, -5, 0, 1], [0, -1, 0, 1], [0, -2, 0, 1], [-2, 0, 1],
            [-1, 0, 1], [-1, 0, 1]]
      σ := [0, 5, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0]), ([1, 0], [1, 0])],
     .even [] [Sum.inr ([0, 0, 1], [1, 0, 0]), Sum.inr ([0, 1, 0], [1, 0, 0])],
     .odd []],
    { family := familySixteen
      y := [[0, 0, 1], [-3, 0, 1], [0, 1], [0, 1], [0, 1]]
      σ := [0, -3, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [0, 1], Sum.inl [1, 0], Sum.inl [1, 0]] [Sum.inl [1, 0], Sum.inl [1, 1]],
     .odd [([0, 1, 0], [1, 0])],
     .even [] []],
    { family := familyTwentySix
      y := [[-1, 0, 4, 0, -4, 0, 1], [-3, 0, 9, 0, -6, 0, 1], [0, 1, 0, -2, 0, 1],
            [0, 1, 0, -3, 0, 1], [1, 0, -3, 0, 1], [0, 0, -1, 0, 1], [1, 0, -2, 0, 1],
            [0, -1, 0, 1]]
      σ := [0, -3, 0, 9, 0, -6, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([0, 1], [1, 0]), ([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inr ([0, 0, 1], [1, 0, 0])] [Sum.inr ([0, 0, 1], [0, 1, 0])],
     .odd [([0, 1], [0, 1])],
     .even [] []],
    { family := familyEightOdd
      y := [[0, -1, 0, 1], [0, -2, 0, 1], [-1, 0, 1], [-1, 0, 1], [0, 0, 1], [0, 1], [0, 1], [1]]
      σ := [1, 0, -3, 0, 1]
      factor := [1] }),
   ([.even [Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1]],
     .odd [([0, 1], [1, 0]), ([1, 0], [1, 0])],
     .even [Sum.inl [1, 1]] [Sum.inr ([0, 1], [1, 0])],
     .odd [([1], [1, 1])],
     .even [Sum.inl [1]] [],
     .odd []],
    { family := familyTwenty
      y := [[2, 0, -4, 0, 1], [2, 0, -4, 0, 1], [0, -2, 0, 1], [0, -2, 0, 1], [-2, 0, 2], [0, 2],
            [2]]
      σ := [0, 4, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inr ([1, 0], [1, 0])] [Sum.inr ([0, 1], [1, 0]), Sum.inr ([1, 0], [1, 0])],
     .odd [([0, 1], [1, 0, 0, 0]), ([1, 0], [1, 0, 0, 0])],
     .even [] [Sum.inr ([0, 1], [1, 0])],
     .odd []],
    { family := familyTwenty
      y := [[0, 0, -3, 0, 1], [4, 0, -5, 0, 1], [0, -1, 0, 1], [0, -3, 0, 1], [0, 0, 1],
            [0, 0, 1], [0, 1], [0, 1]]
      σ := [0, 4, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inr ([1, 0], [1, 0])] [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0], Sum.inl [1, 0]],
     .odd [([0, 1], [1, 0, 0, 0]), ([1, 0], [1, 0, 0, 0])],
     .even [] [Sum.inr ([0, 1], [1, 0])],
     .odd []],
    { family := familyTwenty
      y := [[0, 0, -3, 0, 1], [4, 0, -5, 0, 1], [0, -1, 0, 1], [0, -3, 0, 1], [0, 0, 1],
            [0, 0, 1], [0, 1], [0, 1]]
      σ := [0, 4, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [1, 0]] [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]],
     .odd [([1], [1, 0, 0])],
     .even [] [Sum.inl [1]],
     .odd []],
    { family := familySix
      y := [[0, 0, -2, 0, 1], [3, 0, -4, 0, 1], [0, -1, 0, 1], [0, -2, 0, 1], [0, 0, 1], [0, 1]]
      σ := [0, 3, 0, -4, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [1, 0]] [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0]],
     .odd [([1], [0, 0, 1]), ([1], [0, 0, 1]), ([1], [1, 0, 0])],
     .even [] [Sum.inl [0, 0, 1], Sum.inr ([0, 0, 1], [0, 1, 0]), Sum.inr ([0, 0, 1], [1, 0, 0])],
     .odd []],
    { family := familyTwentyFive
      y := [[0, 0, -4, 0, 1], [7, 0, -6, 0, 1], [0, -3, 0, 1], [0, -4, 0, 1], [0, 0, 1], [0, 1],
            [0, 1], [0, 1]]
      σ := [0, 7, 0, -6, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [1, 0], Sum.inl [1, 0]] [Sum.inr ([0, 1], [1, 0]), Sum.inr ([1, 0], [1, 0])],
     .odd [([0, 1], [1, 0, 0, 0]), ([1, 0], [1, 0, 0, 0])],
     .even [] [Sum.inl [0, 1], Sum.inl [1, 0]],
     .odd []],
    { family := familyTwenty
      y := [[0, 0, -3, 0, 1], [4, 0, -5, 0, 1], [0, -1, 0, 1], [0, -3, 0, 1], [0, 0, 1],
            [0, 0, 1], [0, 1], [0, 1]]
      σ := [0, 4, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [1, 0], Sum.inl [1, 0]]
      [Sum.inr ([0, 1], [1, 0]), Sum.inl [1, 0], Sum.inl [1, 0]],
     .odd [([0, 1], [1, 0, 0, 0]), ([1, 0], [1, 0, 0, 0])],
     .even [] [Sum.inl [0, 1], Sum.inl [1, 0]],
     .odd []],
    { family := familyTwenty
      y := [[0, 0, -3, 0, 1], [4, 0, -5, 0, 1], [0, -1, 0, 1], [0, -3, 0, 1], [0, 0, 1],
            [0, 0, 1], [0, 1], [0, 1]]
      σ := [0, 4, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inl [0, 1], Sum.inl [1, 0]] [Sum.inl [1, 1]],
     .odd [([1, 1], [1])],
     .even [] [Sum.inl [1]],
     .odd []],
    { family := familyTwenty
      y := [[0, 0, -3, 0, 1], [4, 0, -5, 0, 1], [0, -2, 0, 1], [0, -2, 0, 1], [0, 0, 1],
            [0, 0, 1], [0, 2]]
      σ := [0, 4, 0, -5, 0, 1]
      factor := [1] }),
   ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
     .odd [([0, 1], [1, 0]), ([1, 0], [0, 1]), ([1, 0], [1, 0])],
     .even [Sum.inr ([0, 0, 1], [1, 0, 0]), Sum.inl [1, 0, 0]]
      [Sum.inr ([0, 0, 1], [0, 1, 0]), Sum.inl [1, 0, 0]],
     .odd [([0, 1, 0], [0, 1, 0]), ([1, 0, 0], [0, 0, 1])],
     .even [Sum.inl [0, 1]] [Sum.inr ([0, 1], [1, 0])],
     .odd [([1], [0, 1])],
     .even [] [Sum.inl [1]],
     .odd []],
    { family := familySeptic
      y := [[0, 0, 3, 0, -4, 0, 1], [-2, 0, 7, 0, -5, 0, 1], [0, 2, 0, -3, 0, 1],
            [0, 3, 0, -4, 0, 1], [0, 1, 0, -3, 0, 1], [0, 0, -2, 0, 1], [0, 0, -2, 0, 1],
            [2, 0, -3, 0, 1], [0, -2, 0, 1], [0, -1, 0, 1], [0, 0, 1], [0, 1]]
      σ := [0, -4, 0, 10, 0, -6, 0, 1]
      factor := [1] })]

/-- The families of the certificates pass their check. -/
theorem check_of_mem_finished {p : List LevelUnits × FamilyCert}
    (hp : p ∈ finishedEven ++ finishedOdd) : p.2.family.check = true := by
  simp only [finishedEven, finishedOdd, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  refine families_check _ ?_
  rcases hp with rfl | hp
  all_goals repeat' (rcases hp with rfl | hp)
  all_goals simp

end SmallIndexSubfactors

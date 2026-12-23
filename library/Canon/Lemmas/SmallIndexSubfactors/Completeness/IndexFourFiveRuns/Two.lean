import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate

/-!
# The search from 2 chain edges below index five: states

The representatives, by depth, of the states that the search from 2 chain edges meets with the
filters of associativity and of the norm bound five and that it does not leave as impossible.

## Main definitions

* `SmallIndexSubfactors.fourFiveStatesTwo`: the table of these states.
-/

namespace SmallIndexSubfactors

open Enumeration

/-- The states met by the search from 2 chain edges, up to relabelling, without the chain. -/
def fourFiveBranchesTwo : List (List LevelUnits) := [
  [.odd [([1], [1]), ([1], [1])]],
  [.odd [([1], [1]), ([1], [1]), ([1], [1])]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inl [1,1]] [Sum.inl [1,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inl [1,1]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0], Sum.inl [0,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0], Sum.inl [0,1]] [Sum.inl [1,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0], Sum.inl [0,1]] [Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0], Sum.inl [0,1]]],
  [.odd [([1], [1]), ([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1,0], [1,0,0])] [Sum.inr ([0,1,0], [1,0,0])]],
  [.odd [([1], [1]), ([1], [1]), ([1], [1])],
   .even [Sum.inl [1,0,0], Sum.inl [0,1,0]] [Sum.inl [1,0,0], Sum.inl [0,1,0]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0])]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [1,0,0]), ([1,0,0], [0,0,1]), ([0,1,0], [0,1,0]), ([0,0,1], [1,0,0])]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0]), ([0,0,1], [0,0,1])]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0])],
   .even [Sum.inl [1,0]] [Sum.inl [0,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [1,0,0]), ([1,0,0], [0,0,1]), ([0,1,0], [0,1,0]), ([0,0,1], [1,0,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0]), Sum.inl [0,1,0,0]] [Sum.inr ([0,0,1,0], [0,1,0,0]),
     Sum.inl [0,0,0,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0]), ([0,0,1], [0,0,1])],
   .even [Sum.inr ([0,0,1], [1,0,0]), Sum.inl [1,0,0]] [Sum.inr ([0,0,1], [0,1,0]),
     Sum.inl [0,1,0]]]]

/-- The states met by the search from 2 chain edges. -/
def fourFiveStatesTwo : List (List LevelUnits) :=
  fourFiveBranchesTwo.map fun t => chainState 2 ++ t

end SmallIndexSubfactors

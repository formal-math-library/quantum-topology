import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsClosing
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsThin
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsWalk
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate

/-!
# The pairs of graphs with the numbers of closed walks of the composite with `k = 1`

The table of the search from one edge by associativity, norm and closed walks,
and the closed states where it stops: those with a thin eigenvector, and the others.

## Main definitions

* `FarTopology.Subfactor.compositeFinalOne`: the closed states left.

## Main results

* `FarTopology.Subfactor.closesWith_compositeTableOne`: the search closes.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subfactor

/-- The tests of the search for `k = 1`, beside associativity and the norm. -/
def compositeFiltersOne : StateFilters :=
  walkFilters (compositeDims.getD 0 [])

/-- The states met by the search, without the first edge and without the closed ones. -/
def compositeTableOne : List (List LevelUnits) := [
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([0,1,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([0,1,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([1,0,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([1,0,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,1,1], [0,1,1])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([0,1,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([0,1,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([1,0,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,1,1], [0,1,1])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([0,1,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0]), ([1,0,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0]), ([1,0,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,1,1], [0,1,1])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [0,0,1]), ([0,1,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [1,0,0]), ([0,1,0], [0,1,0]), ([0,1,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [0,0,1]), ([1,0,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [1,0,0]), ([1,0,0], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [1,0,0]), ([0,1,0], [1,0,0]), ([1,0,0], [0,0,1]), ([1,0,0], [0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,1,1], [0,1,1])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [1,0,0])],
   .even [] [Sum.inr ([0,0,0,1], [0,0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [0,1,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0])] []],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inl [0,0,0,1], Sum.inl [0,0,1,0]] [Sum.inl [0,0,0,1], Sum.inl [0,0,1,0]]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0])] [Sum.inr ([0,1,0,0], [1,0,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([0,1,0], [1,0,0])],
   .even [] [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]]],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0])] [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0]), ([1,0,0], [0,1,0])],
   .even [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]] []],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]] [Sum.inr ([0,0,0,1], [0,0,1,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [1,0,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inr ([0,1,0,0], [1,0,0,0])] [Sum.inr ([0,1,0,0], [1,0,0,0])]],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [1,0,0]), ([0,1,0], [1,0,0]), ([1,0,0], [0,0,1]), ([1,0,0], [0,1,0])],
   .even [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]] [Sum.inl [0,0,0,1], Sum.inl [0,0,1,0]]]]

/-- The closed states left, without the first edge. -/
def compositeFinalTailsOne : List (List LevelUnits) := [
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,1,1], [0,1,1])],
   .even [] []],
  [.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,1,1], [0,1,1])],
   .even [] []],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,1,1], [0,1,1])],
   .even [] []],
  [.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,1,1], [0,1,1])],
   .even [] []]]

/-- The closed states left. -/
def compositeFinalOne : List (List LevelUnits) :=
  compositeFinalTailsOne.map fun t => chainState 1 ++ t

/-- The closed states with a thin eigenvector on the first or else the second graph, without the
first edge. -/
def compositeThinTailsOne : List (List LevelUnits × Bool × List (ℤ × ℤ)) := [
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [0,1,0])],
   .even [] []],
   true,
   [(2, 0), (2, 0), (2, 0), (0, 2), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [0,1,0])],
   .even [] []],
   true,
   [(2, 0), (2, 0), (2, 0), (0, 2), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([0,1,0], [1,0,0])],
   .even [] [Sum.inr ([0,0,0,1], [0,0,1,0])],
   .odd []],
   true,
   [(2, 0), (2, 0), (2, 0), (0, 2), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [0,1,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0])] [],
   .odd []],
   true,
   [(2, 0), (2, 0), (1, 1), (1, 1), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inl [0,0,0,1], Sum.inl [0,0,1,0]] [Sum.inl [0,0,0,1], Sum.inl [0,0,1,0]],
   .odd []],
   true,
   [(2, 0), (2, 0), (1, 1), (1, 1), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0])] [Sum.inr ([0,1,0,0], [1,0,0,0])],
   .odd []],
   true,
   [(2, 0), (2, 0), (1, 1), (1, 1), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([0,1,0], [1,0,0])],
   .even [] [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]],
   .odd []],
   true,
   [(2, 0), (2, 0), (2, 0), (0, 2), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,0,1], [0,1,0]), ([0,1,0], [1,0,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inr ([0,0,0,1], [0,0,1,0])] [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]],
   .odd []],
   true,
   [(2, 0), (2, 0), (1, 1), (1, 1), (0, 2), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0]), ([1,0,0], [0,1,0])],
   .even [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]] [],
   .odd []],
   true,
   [(2, 0), (2, 0), (0, 2), (1, 1), (1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inl [1], Sum.inl [1]],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,0,1]), ([1,0,0], [0,1,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]] [Sum.inr ([0,0,0,1], [0,0,1,0])],
   .odd []],
   true,
   [(2, 0), (2, 0), (0, 2), (1, 1), (1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [0,0,1]), ([0,1,0], [0,1,0]), ([1,0,0], [1,0,0]), ([1,0,0], [1,0,0])],
   .even [Sum.inr ([0,1,0,0], [1,0,0,0])] [Sum.inr ([0,1,0,0], [1,0,0,0])],
   .odd []],
   true,
   [(2, 0), (2, 0), (0, 2), (1, 1), (1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]),
  ([.even [Sum.inl [1], Sum.inr ([1], [1])] [Sum.inl [1], Sum.inr ([1], [1])],
   .odd [([0,0,1], [1,0,0]), ([0,1,0], [1,0,0]), ([1,0,0], [0,0,1]), ([1,0,0], [0,1,0])],
   .even [Sum.inl [0,1,0,0], Sum.inl [1,0,0,0]] [Sum.inl [0,0,0,1], Sum.inl [0,0,1,0]],
   .odd []],
   true,
   [(2, 0), (2, 0), (0, 2), (1, 1), (1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)])]

/-- The closed states with a thin eigenvector. -/
def compositeThinOne : List (List LevelUnits × Bool × List (ℤ × ℤ)) :=
  compositeThinTailsOne.map fun t => (chainState 1 ++ t.1, t.2)

/-- The eigenvectors pass the test. -/
theorem all_thinCert_compositeThinOne : (compositeThinOne.all fun t =>
    thinCert (t.1.map (if t.2.1 then LevelUnits.leftRows else LevelUnits.rightRows)) t.2.2) =
      true := by
  decide +kernel

/-- The leaves of the search. -/
noncomputable def compositeLeafOne (s : List LevelUnits) : Bool :=
  (compositeFinalOne ++ compositeThinOne.map Prod.fst).any fun t => sameSizes s t && sameUpTo s t

/-- The table, the first edge first. -/
private def tableOne : List (List LevelUnits) :=
  chainState 1 :: compositeTableOne.map fun t => chainState 1 ++ t

/-- The test on one entry of the table, by the pruned children. -/
private noncomputable def entryClosesOne (i : ℕ) : Bool :=
  closesPruned 5 5237 1000 compositeFiltersOne tableOne
    (compositeFinalOne ++ compositeThinOne.map Prod.fst) i

set_option maxHeartbeats 4000000 in
-- The kernel checks take most of a minute in all.
/-- Every entry of the table closes. -/
private theorem entryClosesOne_all : ∀ i < 40, entryClosesOne i = true := by
  intro i hi
  interval_cases i <;> decide +kernel

/-- **The search closes.** -/
theorem closesWith_compositeTableOne :
    closesWith 5 ((Subf.closedFilters 5237 1000).inter compositeFiltersOne) compositeLeafOne
      (chainState 1 :: compositeTableOne.map fun t => chainState 1 ++ t) = true :=
  closesWith_of_closesPruned fun i hi => entryClosesOne_all i hi

end FarTopology.Subfactor

import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsClosing
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsSeed
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsThin
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsWalk
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate

/-!
# The pairs of graphs with the numbers of closed walks of the composite with `k = 3`

The table of the search from one edge by associativity, norm, closed walks and depth two,
and the closed states where it stops: those with a thin eigenvector, and the others.

## Main definitions

* `FarTopology.Subfactor.compositeFinalThree`: the closed states left.

## Main results

* `FarTopology.Subfactor.closesWith_compositeTableThree`: the search closes.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subfactor

/-- The tests of the search for `k = 3`, beside associativity and the norm. -/
def compositeFiltersThree : StateFilters :=
  (walkFilters (compositeDims.getD 2 [])).inter seedFilter

/-- The states met by the search, without the first edge and without the closed ones. -/
def compositeTableThree : List (List LevelUnits) := [
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [1,1]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inr ([0,1], [0,1]), Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inl [0,1], Sum.inl [1,1]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inr ([0,1], [0,1]), Sum.inr ([0,1], [1,0]), Sum.inl [1,0]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [0,1,0,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [1,0,0,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([1,1], [0,1,0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [0,1,0,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([1,1], [0,1,0,1,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inr ([0,1], [0,1]), Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [1,0,0,0,0])]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [1,0,0,0,0])],
   .even [] [Sum.inr ([0,0,0,1], [0,0,1,0]), Sum.inl [0,0,1,0], Sum.inr ([0,1,0,0], [1,0,0,0]),
     Sum.inl [1,0,0,0]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([1,1], [0,1,0,1,0])],
   .even [] [Sum.inl [1]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([1,1], [0,1,0,1,0])],
   .even [] [Sum.inl [1]]],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inr ([0,1], [0,1]), Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [1,0,0,0,0])],
   .even [] [Sum.inr ([0,0,0,1], [1,0,0,0]), Sum.inr ([0,0,1,0], [0,1,0,0]), Sum.inr ([0,0,1,0],
     [1,0,0,0])]]]

/-- The closed states left, without the first edge. -/
def compositeFinalTailsThree : List (List LevelUnits) := [
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([1,1], [0,1,0,1,0])],
   .even [] [Sum.inl [1]],
   .odd []],
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([1,1], [0,1,0,1,0])],
   .even [] [Sum.inl [1]],
   .odd []]]

/-- The closed states left. -/
def compositeFinalThree : List (List LevelUnits) :=
  compositeFinalTailsThree.map fun t => chainState 1 ++ t

/-- The closed states with a thin eigenvector on the first or else the second graph, without the
first edge. -/
def compositeThinTailsThree : List (List LevelUnits × Bool × List (ℤ × ℤ)) := [
  ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inl [0,1], Sum.inl [0,1]] [Sum.inl [0,1], Sum.inl [0,1], Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [1,0,0,0,0])],
   .even [] [Sum.inr ([0,0,0,1], [0,0,1,0]), Sum.inl [0,0,1,0], Sum.inr ([0,1,0,0], [1,0,0,0]),
     Sum.inl [1,0,0,0]],
   .odd []],
   false,
   [(2, 0), (2, 0), (2, 2), (0, 2), (-2, 2), (0, 2), (2, 4), (0, 2), (0, 2), (2, 0), (2, 2), (2,
     3), (2, 3), (2, 2), (2, 2), (2, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1),
     (0, 1), (0, 1), (0, 1)]),
  ([.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
   .odd [([0,1], [0,1]), ([0,1], [1,0])],
   .even [Sum.inl [0,1]] [Sum.inl [0,1], Sum.inr ([0,1], [1,0])],
   .odd [([1], [0,0,1]), ([1], [1,0,0])],
   .even [Sum.inr ([0,1], [0,1])] [Sum.inr ([0,1], [0,1]), Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0]],
   .odd [([0,1], [0,0,0,1,0]), ([0,1], [0,1,0,0,0]), ([1,0], [0,0,0,1,0]), ([1,0], [1,0,0,0,0])],
   .even [] [Sum.inr ([0,0,0,1], [1,0,0,0]), Sum.inr ([0,0,1,0], [0,1,0,0]), Sum.inr ([0,0,1,0],
     [1,0,0,0])],
   .odd []],
   false,
   [(2, 0), (2, 0), (2, 2), (0, 2), (-2, 2), (0, 2), (2, 4), (0, 2), (0, 2), (2, 0), (2, 2), (2,
     3), (2, 3), (2, 2), (2, 2), (2, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1),
     (0, 1), (0, 1), (0, 1)])]

/-- The closed states with a thin eigenvector. -/
def compositeThinThree : List (List LevelUnits × Bool × List (ℤ × ℤ)) :=
  compositeThinTailsThree.map fun t => (chainState 1 ++ t.1, t.2)

/-- The eigenvectors pass the test. -/
theorem all_thinCert_compositeThinThree : (compositeThinThree.all fun t =>
    thinCert (t.1.map (if t.2.1 then LevelUnits.leftRows else LevelUnits.rightRows)) t.2.2) =
      true := by
  decide +kernel

/-- The leaves of the search. -/
noncomputable def compositeLeafThree (s : List LevelUnits) : Bool :=
  (compositeFinalThree ++ compositeThinThree.map Prod.fst).any fun t =>
    sameSizes s t && sameUpTo s t

/-- The table, the first edge first. -/
private def tableThree : List (List LevelUnits) :=
  chainState 1 :: compositeTableThree.map fun t => chainState 1 ++ t

/-- The test on one entry of the table, by the pruned children. -/
private noncomputable def entryClosesThree (i : ℕ) : Bool :=
  closesPruned 5 5237 1000 compositeFiltersThree tableThree
    (compositeFinalThree ++ compositeThinThree.map Prod.fst) i

set_option maxHeartbeats 4000000 in
-- The kernel checks take most of a minute in all.
/-- Every entry of the table closes. -/
private theorem entryClosesThree_all : ∀ i < 21, entryClosesThree i = true := by
  intro i hi
  interval_cases i <;> decide +kernel

/-- **The search closes.** -/
theorem closesWith_compositeTableThree :
    closesWith 5 ((Subf.closedFilters 5237 1000).inter compositeFiltersThree) compositeLeafThree
      (chainState 1 :: compositeTableThree.map fun t => chainState 1 ++ t) = true :=
  closesWith_of_closesPruned fun i hi => entryClosesThree_all i hi

end FarTopology.Subfactor

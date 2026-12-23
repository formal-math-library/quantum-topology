/-
The children in a cheaper order of work.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.ScaledForms
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.BackMultisets
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.GrownRows
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren

/-!
# The children with pruning by the paths round the square

Rows that fail by themselves are dropped before they are paired. At a new odd depth the numbers
of paths round the square grow with each pair, and an entry to which no remaining pair adds
bounds its partner; at a new even depth the matrices of one side bound those of the other, with
equality where no remaining candidate can add.

## Main definitions

* `FarTopology.Subf.fastChildren`: the children so computed.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- The rows that pass the column bound, and the norm test with all their first parts, by
themselves. -/
noncomputable def soloRows (k p q : ℕ) (T : List (List (List ℕ))) (rows : List (List ℕ)) :
    List (List ℕ) :=
  (grownRows (fun r => primitiveNorm p q T [r]) k rows.length []).filter fun r =>
    columnsWithin k (rowsSquares rows) [r]

/-- The paths between the vertices `a.1` and `a.2` of a depth through new pairs of rows and
through the depth below. -/
noncomputable def pathCount (mid : LevelUnits) (u : List (List ℕ × List ℕ)) (a : ℕ × ℕ) : ℕ :=
  (u.map fun x => x.2.getD a.1 0 * x.1.getD a.2 0).sum +
    dot (mid.rightRows.getD a.1 []) (mid.leftRows.getD a.2 [])

/-- The pairs of entries that the two ways round the square identify. -/
noncomputable def squarePairs (mid : LevelUnits) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let S := twinList mid.rightUnits (List.range mid.rightRows.length)
  let S' := twinList mid.leftUnits (List.range mid.leftRows.length)
  (List.range mid.rightRows.length).flatMap fun j =>
    (List.range mid.leftRows.length).map fun k => ((S.getD j 0, k), (j, S'.getD k 0))

/-- Some pair of the list adds paths at the entry `a`. -/
def addsPaths (rem : List (List ℕ × List ℕ)) (a : ℕ × ℕ) : Bool :=
  rem.any fun x => x.2.getD a.1 0 * x.1.getD a.2 0 != 0

/-- Entries that can no longer grow are not below their partners. -/
noncomputable def mayBalance (mid : LevelUnits) (rem acc : List (List ℕ × List ℕ)) : Bool :=
  (squarePairs mid).all fun e =>
    (addsPaths rem e.1 || Nat.ble (pathCount mid acc e.2) (pathCount mid acc e.1)) &&
      (addsPaths rem e.2 || Nat.ble (pathCount mid acc e.1) (pathCount mid acc e.2))

/-- The children at a new odd depth. -/
noncomputable def fastPaired (k p q : ℕ) (s : List LevelUnits) : List (List LevelUnits) :=
  let test := pairedTest k ((reducedSearchFilters p q).paired s) (topLeft s) (topRight s)
  let cands := ((soloRows k p q (s.map LevelUnits.leftRows) (topLeft s)) ×ˢ
    (soloRows k p q (s.map LevelUnits.rightRows) (topRight s))).filter fun b => test [b]
  ((backMultisets test (mayBalance (levelAt s s.length)) (k * (topLeft s).length)
    cands.reverse []).map fun u => s ++ [LevelUnits.odd u]).filter (searchFilters p q).whole

/-- The matrix of the first graph that a new even depth is joined by. -/
noncomputable def leftKey (s : List LevelUnits) (l : List (List ℕ ⊕ List ℕ × List ℕ)) :
    List (List ℕ) :=
  let P := pathsAround (levelAt s s.length).leftRows (levelAt s (s.length - 1)).leftUnits l
  gram P.2 P.1

/-- The matrix of the second graph that a new even depth is joined by. -/
noncomputable def rightKey (s : List LevelUnits) (r : List (List ℕ ⊕ List ℕ × List ℕ)) :
    List (List ℕ) :=
  let P := pathsAround (levelAt s s.length).rightRows (levelAt s (s.length - 1)).rightUnits r
  gram P.1 P.2

/-- No entry of `m` exceeds that of `z`, and they are equal where `g` is false. -/
noncomputable def reaches (m : List ℕ) : List ℕ → List Bool → Bool :=
  List.rec (motive := fun _ => List ℕ → List Bool → Bool) (fun _ _ => true)
    (fun a _ f z g => Nat.ble a (z.headD 0) &&
      ((g.headD false || Nat.ble (z.headD 0) a) && f z.tail g.tail)) m

/-- The entries of a matrix of a side to which some candidate adds. -/
noncomputable def growable {β : Type*} (key : List β → List (List ℕ)) (rem : List β) : List Bool :=
  rem.foldr (fun x g => List.zipWith or g
    (List.zipWith (fun a c => !Nat.beq a c) (key [x]).flatten (key []).flatten))
    ((key []).flatten.map fun _ => false)

/-- Some matrix of the list can be reached from that of `acc` by the candidates that remain. -/
noncomputable def mayMatch {β : Type*} (key : List β → List (List ℕ)) (K : List (List ℕ))
    (rem acc : List β) : Bool :=
  let m := (key acc).flatten
  let g := growable key rem
  K.any fun z => reaches m z g

/-- The candidates of a side that pass by themselves. -/
noncomputable def soloUnits (k p q : ℕ) (T : List (List (List ℕ))) (rows : List (List ℕ))
    (Q : List (List ℕ ⊕ List ℕ × List ℕ) → Bool) : List (List ℕ ⊕ List ℕ × List ℕ) :=
  (orbitCandidates (soloRows k p q T rows)).filter fun b => orbitTest k Q rows [b]

/-- The children at a new even depth: the side with fewer candidates first, the other grown from
its last candidate as long as one of the matrices of the first can still be reached. -/
noncomputable def fastOrbit (k p q : ℕ) (s : List LevelUnits) : List (List LevelUnits) :=
  let testL := orbitTest k ((reducedSearchFilters p q).orbitLeft s) (topLeft s)
  let testR := orbitTest k ((reducedSearchFilters p q).orbitRight s) (topRight s)
  let CL := soloUnits k p q (s.map LevelUnits.leftRows) (topLeft s)
    ((reducedSearchFilters p q).orbitLeft s)
  let CR := soloUnits k p q (s.map LevelUnits.rightRows) (topRight s)
    ((reducedSearchFilters p q).orbitRight s)
  let join := matchByKey (leftKey s) (rightKey s) fun l r => s ++ [LevelUnits.even l r]
  if Nat.ble CL.length CR.length then
    let L := multisets testL (k * (topLeft s).length) CL []
    let K := L.map fun l => (leftKey s l).flatten
    join L (backMultisets testR (mayMatch (rightKey s) K) (k * (topRight s).length) CR.reverse [])
  else
    let R := multisets testR (k * (topRight s).length) CR []
    let K := R.map fun r => (rightKey s r).flatten
    join (backMultisets testL (mayMatch (leftKey s) K) (k * (topLeft s).length) CL.reverse []) R

/-- The children, pruned. -/
noncomputable def fastChildren (k p q : ℕ) (s : List LevelUnits) : List (List LevelUnits) :=
  if s.length % 2 = 0 then fastPaired k p q s else fastOrbit k p q s

end FarTopology.Subf

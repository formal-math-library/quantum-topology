/-
The tests of collapsed groups and of product parts, on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeCodes

/-!
# The tests of a purge on codes

Plates are tested on the regions at their sides, a chain on its regions and the edges at them. A
part of the product inside the parallelity bundle is summed from the census: only the verticals at
its ports and plates are looked at, where classes of verticals join and new marks appear. So its
Euler characteristic is the sum over its components, with a cell for each plate, less an edge for
each side in a lake, with the classes at ports and plates counted in place of the runs there.

## Main definitions

* `CodeMaps.isChain`, `CodeMaps.isPlating`, `CodeMaps.isClosedOn`: the tests of chains and plates.
* `CompressedPattern.groupEuler`, `CompressedPattern.groupMarks`: the numbers of a part.
* `CompressedPattern.isBundledLeaf`, `CompressedPattern.isDroppableGroup`: its two tests.
* `CompressedPattern.joinedGroup`: the ports joined through the bundle and through plates.
* `CompressedPattern.nodeTable`: the table of a group outside the bundle with its plates.
-/

namespace NormalSurfaces.Knottedness

namespace CodeMaps

variable {α : Type*} [DecidableEq α] (M : CodeMaps α)

/-- Whether the regions make an outer chain, closed or from mark to mark. -/
def isChain (bound : ℕ) (out : List α) (closed : Bool) : Bool :=
  !out.isEmpty && decide (out.flatMap M.quad).Nodup &&
    out.all (fun o => decide (M.kind o = 1) && M.isQuad o && M.mark o &&
      M.mark (M.next (M.next o))) &&
    (out.zip out.tail).all (fun p => !M.mark (M.next p.2) &&
      decide (M.mate bound (M.next (M.next (M.next p.1))) = M.next p.2)) &&
    out.head?.elim true fun a => out.getLast?.elim true fun z =>
      bif closed then !M.mark (M.next a) &&
          decide (M.mate bound (M.next (M.next (M.next z))) = M.next a)
        else M.mark (M.next a) && M.mark (M.next (M.next (M.next z)))

/-- The darts of the regions at the sides of plates. -/
def corners (rows : List (Option α × ℕ × Bool)) : List α :=
  (PlateMaps.cornerList M.next (rows.map Prod.fst)).filterMap id

/-- Whether plates of the given rows may be glued into the kept darts. -/
def isPlating (rows : List (Option α × ℕ × Bool)) (inKept : α → Bool) : Bool :=
  decide (M.corners rows).Nodup &&
    (rows.filterMap Prod.fst).all (fun c => M.isQuad c && decide (M.kind c = 0) && inKept c) &&
    (M.corners rows).all fun c => !M.mark c && !inKept (M.glue c)

/-- Whether listed darts are closed under the maps but at the given corners. -/
def isClosedOn (L : List α) (inKept : α → Bool) (corners : List α) : Bool :=
  L.all fun a => inKept (M.rot a) && inKept (M.flip a) &&
    (inKept (M.glue a) || decide (a ∈ corners))

end CodeMaps

/-- The sides of the plate of a side. -/
def plateSides {α : Type*} (rows : List (Option α × ℕ × Bool)) (i : ℕ) : List ℕ :=
  closeList (fun k => (rows[k]?).elim [] fun r => [r.2.1]) rows.length [i]

/-- The sides of the plates with a glued side at a selected dart. -/
def sidesInto {α : Type*} (rows : List (Option α × ℕ × Bool)) (sel : α → Bool) : List ℕ :=
  (List.range rows.length).filter fun i =>
    (plateSides rows i).any fun k => (rows[k]?).elim false fun r => r.1.elim false sel

/-- The codes of the darts of plates. -/
def plateDartCodes {α : Type*} (sides : List ℕ) : List (PlateCode α) :=
  sides.flatMap fun i => (List.finRange 6).map fun k => (none, i, k)

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The census entries of the ports of a group. -/
def groupEntries (group : List ℕ) : List (ℕ × ℕ × ℕ × ℤ) :=
  m.portEntries.filter fun e => (m.entryPorts e).any fun j => decide (j ∈ group)

/-- Whether a receiving dart belongs to the group. -/
def isInGroup (group : List ℕ) (a : CutCode) : Bool :=
  !m.inCore a && decide (a.1 = 1) && decide (m.portAt a ∈ group)

/-- For each side, the ports at the receivers in the product part of its plate. -/
def platePorts (rows : List (Option CutCode × ℕ × Bool)) : List (List ℕ) :=
  (List.range rows.length).map fun i =>
    (((plateSides rows i).filterMap fun k => (rows[k]?).elim none fun r => r.1).filter
      fun a => !m.inCore a).map m.portAt

/-- The ports joined to one through the bundle and through plates. -/
def joinedGroup (rows : List (Option CutCode × ℕ × Bool)) (j : ℕ) : List ℕ :=
  closeList
    (fun k => ((m.portEntries.map m.entryPorts ++ m.platePorts rows).filter
      fun l => decide (k ∈ l)).flatten)
    (m.portGaps.length + 1) [j]

/-- The verticals at the ports of a group and at the plates glued into it. -/
def groupSeeds (rows : List (Option CutCode × ℕ × Bool)) (group : List ℕ) :
    List (PlateCode CutCode) :=
  (group.filterMap fun j => m.portGaps[j]?).map (fun g => (some ((0 : Fin 3), g), 0, 0)) ++
    (sidesInto rows (m.isInGroup group)).flatMap fun i => [(none, i, 1), (none, i, 3)]

/-- The verticals in the classes of those seeds. -/
def touched (M : CodeMaps (PlateCode CutCode)) (rows : List (Option CutCode × ℕ × Bool))
    (group : List ℕ) : List (PlateCode CutCode) :=
  closeList (fun u => [M.flip u, M.glue u])
    ((m.groupSeeds rows group).length * m.edgeBound rows) (m.groupSeeds rows group)

/-- The run of a gap among parallel gaps at one edge. -/
def runList (g : ℕ × ℕ) : List (ℕ × ℕ) :=
  closeList (fun x => [m.flipPlace x, m.glueInCode m.bundleExclusion x]) (m.table.length + 1) [g]

/-- The Euler characteristic of the base of a group with the plates glued into it. -/
def groupEuler (M : CodeMaps (PlateCode CutCode)) (rows : List (Option CutCode × ℕ × Bool))
    (group : List ℕ) : ℤ :=
  ((m.groupEntries group).map fun e => (e.1 : ℤ) * e.2.2.2).sum +
    (classesCount (plateSides rows) (sidesInto rows (m.isInGroup group)) : ℤ) -
    ((sidesInto rows (m.isInGroup group)).filter fun i =>
      (rows[i]?).elim false fun r => r.1.isNone).length +
    (classesCount (M.edgeList (m.edgeBound rows)) (m.touched M rows group) : ℤ) -
    classesCount m.runList ((m.touched M rows group).filterMap fun u => u.1.map Prod.snd)

/-- The marked verticals at lakes of a group with the plates glued into it. -/
def groupMarks (M : CodeMaps (PlateCode CutCode)) (rows : List (Option CutCode × ℕ × Bool))
    (group : List ℕ) : ℤ :=
  ((m.groupEntries group).map fun e => ((e.1 * e.2.2.1 : ℕ) : ℤ)).sum +
    ((m.touched M rows group).filter fun u => decide (M.kind u = 1) && M.mark u).length -
    ((m.touched M rows group).filter fun u =>
      u.1.elim false fun a => decide (m.kindCode a = 1) && m.markCode a).length

/-- Whether the rims at the ends are marked exactly at lakes. -/
def hasFullGroupEnds (M : CodeMaps (PlateCode CutCode))
    (rows : List (Option CutCode × ℕ × Bool)) (group : List ℕ) : Bool :=
  (m.touched M rows group).all fun u => M.mark (M.next u) == decide (M.kind u = 1)

/-- Whether a group inside the bundle is a leaf product. -/
def isBundledLeaf (r : PurgeRecord) : Bool :=
  let group := m.recordGroup r
  let M := m.nodeMaps [] r.out
  r.out.all (fun o => m.isInGroup group o && decide (m.kindCode o = 0) && m.cutMaps.isQuad o &&
      m.inCore (m.glueCode o) && decide (m.glueCode (m.glueCode o) = o)) &&
    group.all (fun j => (m.portGaps[j]?).elim false fun g => m.inChain r.out (0, g)) &&
    M.isChain (m.edgeBound []) (r.out.map fun o => (some o, 0, 0)) (decide (r.lakes = 0)) &&
    m.hasFullGroupEnds M [] group &&
    decide (m.groupEuler M [] group = 1) &&
    decide (m.groupMarks M [] group = (![0, 4, 6] : Fin 3 → ℤ) r.lakes)

/-- Whether a part of the bundle left after the collapses may be dropped. -/
def isDroppableGroup (M : CodeMaps (PlateCode CutCode))
    (rows : List (Option CutCode × ℕ × Bool)) (group : List ℕ) : Bool :=
  m.hasFullGroupEnds M rows group &&
    (decide (m.groupEuler M rows group ≤ 0) ||
      (decide (m.groupEuler M rows group = 1) && decide (8 ≤ m.groupMarks M rows group)))

/-- The codes of a group outside the bundle with its plates. -/
def nodeCodes (inner : List PurgeRecord) (r : PurgeRecord) : List (PlateCode CutCode) :=
  r.node.map (fun a => (some a, 0, 0)) ++ plateDartCodes (List.range (m.innerRows inner).length)

/-- The table of a group outside the bundle with its plates, its chain unglued. -/
def nodeTable (inner : List PurgeRecord) (r : PurgeRecord) : DartTable :=
  DartTable.ofCodes (m.nodeCodes inner r) (m.nodeMaps inner r.out).rot
    (m.nodeMaps inner r.out).flip (m.nodeMaps inner r.out).glue (m.nodeMaps inner r.out).kind
    (m.nodeMaps inner r.out).mark

/-- The places of a chain in that table. -/
def nodeChain (inner : List PurgeRecord) (r : PurgeRecord) : List ℕ :=
  r.out.map fun o => (m.nodeCodes inner r).idxOf (some o, 0, 0)

/-- Whether a group outside the bundle makes a complex with its plates. -/
def isNode (inner : List PurgeRecord) (r : PurgeRecord) : Bool :=
  let U := m.cutMaps.unglued (m.inChain r.out) (m.table.length + 1)
  let inNode : CutCode → Bool := fun a => decide (a ∈ r.node)
  decide r.node.Nodup && r.node.all m.inCore &&
    r.out.all (fun o => inNode o && decide (m.kindCode o = 0) && m.cutMaps.isQuad o &&
      !inNode (m.glueCode o)) &&
    U.isPlating (m.innerRows inner) inNode &&
    U.isClosedOn r.node inNode (U.corners (m.innerRows inner))

end CompressedPattern

end NormalSurfaces.Knottedness

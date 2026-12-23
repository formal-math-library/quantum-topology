/-
The parts of a purge computed on codes of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePorts
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCore
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateProgram
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.UnglueProgram

/-!
# Purging on codes

A purge of a compressed cut is described by the records of the collapsed groups: the product part
is the parallelity bundle. A group outside the bundle lists its darts; one inside is the union of
the bundle components joined to the ports of its chain. These components are taken from the census
of the bundle, in which each port has one bit, so only darts of the core and of ports are ever
listed. Ports joined by plates that the bundle receives are followed in the tests of a purge.

## Main definitions

* `Knottedness.CodeMaps`: the maps of a complex on codes, with `unglued` and `plated`.
* `CompressedPattern.PurgeRecord`, `CompressedPattern.PurgeData`: the data of a purge.
* `CompressedPattern.inProduct`: the product part.
* `CompressedPattern.portGaps`, `CompressedPattern.portEntries`, `CompressedPattern.portGroup`:
  the ports, the components of the bundle at them, and the ports joined to given ones.
-/

namespace NormalSurfaces.Knottedness

/-- The maps of a complex on codes of its darts. -/
structure CodeMaps (α : Type*) where
  /-- The next dart at a tail. -/
  rot : α → α
  /-- The same edge from the other end. -/
  flip : α → α
  /-- The glued dart. -/
  glue : α → α
  /-- The code of the kind. -/
  kind : α → Fin 3
  /-- The mark. -/
  mark : α → Bool

namespace CodeMaps

variable {α : Type*} (M : CodeMaps α)

/-- The next dart along a rim. -/
def next (u : α) : α := M.rot (M.flip u)

/-- The four edges of a four-sided region. -/
def quad (u : α) : List α := [u, M.next u, M.next (M.next u), M.next (M.next (M.next u))]

/-- Whether a region has four edges. -/
def isQuad [DecidableEq α] (u : α) : Bool :=
  decide (M.next (M.next (M.next (M.next u))) = u)

variable [DecidableEq α]

/-- The maps with some regions unglued, edges followed up to a bound. -/
def unglued (inW : α → Bool) (bound : ℕ) : CodeMaps α where
  rot := M.rot
  flip := M.flip
  glue := UnglueMaps.glueCode inW M.glue
  kind := UnglueMaps.kindCode inW M.kind
  mark := UnglueMaps.markCode inW M.flip M.glue M.kind M.mark bound

/-- The maps with plates of the given rows. -/
def plated (rows : List (Option α × ℕ × Bool)) : CodeMaps (PlateCode α) where
  rot := PlateMaps.rotCode M.next (rows.map fun r => r.2.1) M.flip
  flip := PlateMaps.flipCode (rows.map fun r => r.2.1) M.flip
  glue := PlateMaps.glueCode M.next (rows.map Prod.fst) M.glue
  kind := PlateMaps.kindCode (rows.map Prod.fst) M.kind
  mark := PlateMaps.markCode (rows.map Prod.fst) (rows.map fun r => r.2.1)
    (rows.map fun r => r.2.2) M.mark

/-- The darts of the edge of a dart, for edges no longer than the bound. -/
def edgeList (bound : ℕ) (u : α) : List α :=
  closeList (fun x => [M.flip x, M.glue x]) bound [u]

/-- The dart of the other lake at the edge, for edges no longer than the bound. -/
def mate (bound : ℕ) (u : α) : α :=
  ((M.edgeList bound u).filter fun x => !decide (x = u) && !decide (M.kind x = 0)).headD u

end CodeMaps

/-- The number of classes among the listed members, classes given by their lists. -/
def classesCount {α : Type*} [DecidableEq α] (cls : α → List α) (l : List α) : ℕ :=
  (l.filter fun x => !(l.take (l.idxOf x)).any fun y => decide (y ∈ cls x)).length

namespace CompressedPattern

/-- A collapsed group: its darts, none for a group inside the parallelity bundle, its chain and
the number of sides of its plate that are lakes. -/
abbrev PurgeRecord : Type := List CutCode × List CutCode × Fin 3

namespace PurgeRecord

variable (r : PurgeRecord)

/-- The listed darts. -/
def node : List CutCode := r.1

/-- The chain. -/
def out : List CutCode := r.2.1

/-- The number of sides in lakes. -/
def lakes : Fin 3 := r.2.2

/-- Whether the group lies inside the parallelity bundle. -/
def isBundled : Bool := r.node.isEmpty

end PurgeRecord

/-- The records of the collapsed groups. -/
abbrev PurgeData : Type := List PurgeRecord

variable (m : CompressedPattern)

/-- The maps of the cut. -/
def cutMaps : CodeMaps CutCode where
  rot := m.rotCode
  flip := m.flipCode
  glue := m.glueCode
  kind := m.kindCode
  mark := m.markCode

/-- Whether a code is that of a dart of the core. -/
def inCore (a : CutCode) : Bool :=
  decide (a ∈ m.coreCodes)

/-- The parallel gaps glued to gaps that are not. -/
def portGaps : List (ℕ × ℕ) :=
  ((m.coreCodes.filter fun a => decide (a.1 = 0) && decide (m.kindCode a = 0) &&
    !m.inCore (m.glueCode a)).map fun a => (m.glueCode a).2).dedup

/-- The number of the port at a horizontal dart of a port region seen from the bundle. -/
def portAt (a : CutCode) : ℕ :=
  m.portGaps.idxOf (m.cutMaps.next a).2

/-- The port of a dart of a vertical or of a horizontal of a port region. -/
def portOf (a : CutCode) : ℕ :=
  if a.1 = 0 then m.portGaps.idxOf a.2 else m.portAt a

/-- The components of the parallelity bundle: how often, the bits of their ports, their marked
darts and their Euler characteristic. -/
def portEntries : List (ℕ × ℕ × ℕ × ℤ) :=
  ((m.portCensus m.bundleExclusion m.portGaps).filter fun e => decide (0 < e.1)).map fun e =>
    (e.1, portMask m.portGaps e.2, m.portMarks m.portGaps e.2, m.portEuler m.portGaps e.2)

/-- The ports of a census entry. -/
def entryPorts (e : ℕ × ℕ × ℕ × ℤ) : List ℕ :=
  (List.range m.portGaps.length).filter fun j => e.2.1.testBit j

/-- The ports joined to the given ones through the bundle. -/
def portGroup (seeds : List ℕ) : List ℕ :=
  closeList (fun j => ((m.portEntries.map m.entryPorts).filter fun l => decide (j ∈ l)).flatten)
    (m.portGaps.length + 1) seeds

/-- The ports of a group inside the bundle. -/
def recordGroup (r : PurgeRecord) : List ℕ :=
  m.portGroup (r.out.map m.portAt)

/-- Whether a dart is in the product part, the cells between parallel discs. -/
def inProduct (a : CutCode) : Bool :=
  !m.inCore a

/-- The rows of the plates of groups. -/
def innerRows (inner : List PurgeRecord) : List (Option CutCode × ℕ × Bool) :=
  plateRows 0 (inner.map fun r => (r.out.map m.glueCode, (r.lakes : ℕ)))

/-- The regions of a chain. -/
def chainCodes (out : List CutCode) : List CutCode :=
  out.flatMap m.cutMaps.quad

/-- Whether a dart is in the regions of a chain or glued to them. -/
def inChain (out : List CutCode) (a : CutCode) : Bool :=
  decide (a ∈ m.chainCodes out) || decide (m.glueCode a ∈ m.chainCodes out)

/-- The bound for edges in the cut with the plates of given rows: at most one stretch of the cut
for each dart of a plate, and two more. -/
def edgeBound (rows : List (Option CutCode × ℕ × Bool)) : ℕ :=
  (m.table.length + 1) * (4 * rows.length + 2)

/-- The maps of a group with its plates, its chain unglued. -/
def nodeMaps (inner : List PurgeRecord) (out : List CutCode) : CodeMaps (PlateCode CutCode) :=
  (m.cutMaps.unglued (m.inChain out) (m.table.length + 1)).plated (m.innerRows inner)

end CompressedPattern

end NormalSurfaces.Knottedness

/-
The purge of a compressed cut as a function on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapTable
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTests
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateBoundary

/-!
# The purge as a program

The data of a purge are tested group by group: each is a leaf of the bundle, or a cap of the core
with the plates of the leaves collapsed into its listed cells, which lie inside it. Each group not
inside another is collapsed into cells outside all groups, those of the core or, for a cap, those of
the bundle along horizontals. The plates are set in, each component of the bundle that is left,
joined by these plates, is tested with them and left out, and the table of the rest is written and
its opened bridges are truncated.

## Main definitions

* `CompressedPattern.innerRecords`, `CompressedPattern.outerRecords`: the groups inside another
  and those inside none.
* `CompressedPattern.isCollapseList`: the test of the groups.
* `CompressedPattern.topRows`, `CompressedPattern.topMaps`: the complex after the collapses.
* `CompressedPattern.restCodes`, `CompressedPattern.purgeTable`: the purge.
-/

namespace NormalSurfaces.Knottedness.CompressedPattern

variable (m : CompressedPattern)

/-- Whether a port is outside the groups inside the bundle. -/
def isKeptPort (rs : List PurgeRecord) (j : ℕ) : Bool :=
  rs.all fun s => !s.isBundled || !decide (j ∈ m.recordGroup s)

/-- Whether a dart of the core or of a port is outside all groups. -/
def isKeptDart (rs : List PurgeRecord) (a : CutCode) : Bool :=
  if m.inCore a then rs.all fun s => !decide (a ∈ s.node) else m.isKeptPort rs (m.portOf a)

/-- Whether a group is collapsed into darts outside all groups. -/
def isIntoKept (rs : List PurgeRecord) (r : PurgeRecord) : Bool :=
  (r.out.head?.map m.glueCode).elim false (m.isKeptDart rs)

/-- Whether a group inside the bundle is collapsed into the listed darts of another group. -/
def isInnerRecord (r s : PurgeRecord) : Bool :=
  s.isBundled && s.out.head?.elim false fun o => decide (m.glueCode o ∈ r.node)

/-- The groups inside a group: those inside the bundle collapsed into its listed darts. -/
def innerRecords (rs : List PurgeRecord) (r : PurgeRecord) : List PurgeRecord :=
  rs.filter (m.isInnerRecord r)

/-- The groups that are inside no other. -/
def outerRecords (rs : List PurgeRecord) : List PurgeRecord :=
  rs.filter fun s => rs.all fun r => !m.isInnerRecord r s

/-- Whether a group may be collapsed: a leaf of the bundle, or a cap of the core with the plates
of the groups inside it. -/
def isLeafRecord (rs : List PurgeRecord) (r : PurgeRecord) : Bool :=
  if r.isBundled then m.isBundledLeaf r
  else m.isNode (m.innerRecords rs r) r &&
    (m.nodeTable (m.innerRecords rs r) r).isCap (m.nodeChain (m.innerRecords rs r) r) r.lakes

/-- Whether a group of the core is collapsed into the bundle, along horizontals. -/
def isIntoBundle (r : PurgeRecord) : Bool :=
  !r.isBundled && r.out.all fun o =>
    m.inProduct (m.glueCode o) && decide ((m.glueCode o).1 = 1)

/-- Whether the groups are apart and may be collapsed, each that is inside no other into cells
outside all groups, which are outside the product or, for a group of the core, in it. -/
def isCollapseList (rs : List PurgeRecord) : Bool :=
  decide (rs.flatMap PurgeRecord.node).Nodup &&
    decide ((rs.filter PurgeRecord.isBundled).flatMap m.recordGroup).Nodup &&
    rs.all (m.isLeafRecord rs) &&
    (m.outerRecords rs).all fun r => m.isIntoKept rs r &&
      ((r.out.all fun o => !m.inProduct (m.glueCode o)) || m.isIntoBundle r)

/-- The rows of the plates after all collapses: those of the groups inside no other. -/
def topRows (rs : List PurgeRecord) : List (Option CutCode × ℕ × Bool) :=
  m.innerRows (m.outerRecords rs)

/-- Whether the plates after all collapses may be glued in: the kept darts are closed but at the
receiving regions. -/
def isTopPlating (rs : List PurgeRecord) : Bool :=
  let corners := m.cutMaps.corners (m.topRows rs)
  m.cutMaps.isPlating (m.topRows rs) (m.isKeptDart rs) &&
    m.cutMaps.isClosedOn (m.coreCodes.filter (m.isKeptDart rs)) (m.isKeptDart rs) corners &&
    m.portGaps.all fun g => !m.isKeptDart rs (0, g) || m.isKeptDart rs (m.glueCode (0, g)) ||
      decide (((0 : Fin 3), g) ∈ corners)

/-- Whether a dart of the complex after the collapses is in the product part. -/
def inTopProduct (rs : List PurgeRecord) (u : PlateCode CutCode) : Bool :=
  u.1.elim (decide (u.2.1 ∈ sidesInto (m.topRows rs) m.inProduct)) m.inProduct

/-- Whether a dart is in a region that is to be unglued. -/
def inCutOff (rs : List PurgeRecord) (u : PlateCode CutCode) : Bool :=
  let M := m.cutMaps.plated (m.topRows rs)
  decide (M.kind u = 0) && !(m.inTopProduct rs u == m.inTopProduct rs (M.glue u))

/-- The maps after the collapses and the ungluing. -/
def topMaps (rs : List PurgeRecord) : CodeMaps (PlateCode CutCode) :=
  (m.cutMaps.plated (m.topRows rs)).unglued (m.inCutOff rs) (m.edgeBound (m.topRows rs))

/-- Whether the product part inside the bundle that is left may be dropped. -/
def areBundleRestsDroppable (rs : List PurgeRecord) : Bool :=
  (List.range m.portGaps.length).all (fun j => !m.isKeptPort rs j ||
      m.isDroppableGroup (m.topMaps rs) (m.topRows rs) (m.joinedGroup (m.topRows rs) j)) &&
    m.portEntries.all fun e => !decide (e.2.1 = 0) || decide (e.2.2.2 ≤ 0) ||
      (decide (e.2.2.2 = 1) && decide (8 ≤ e.2.2.1))

/-- The darts that stay. -/
def restCodes (rs : List PurgeRecord) : List (PlateCode CutCode) :=
  ((m.coreCodes.filter fun a => m.isKeptDart rs a && !m.inProduct a).map
      fun a => (some a, 0, 0)) ++
    plateDartCodes ((List.range (m.topRows rs).length).filter fun i =>
      !decide (i ∈ sidesInto (m.topRows rs) m.inProduct))

/-- The table of the darts that stay. -/
def restTable (rs : List PurgeRecord) : DartTable :=
  DartTable.ofCodes (m.restCodes rs) (m.topMaps rs).rot (m.topMaps rs).flip
    (m.topMaps rs).glue (m.topMaps rs).kind (m.topMaps rs).mark

/-- Whether the data describe a purge. -/
def isPurgeData (p : PurgeData) : Bool :=
  m.isCollapseList p && m.isTopPlating p && m.areBundleRestsDroppable p &&
    decide (m.restCodes p).Nodup &&
    (m.restCodes p).all (fun u => decide ((m.topMaps p).glue u ∈ m.restCodes p)) &&
    (m.restTable p).isVertexCapped

/-- The table of the purged cut, if the data pass. -/
def purgeTable (p : PurgeData) : Option DartTable :=
  if m.isPurgeData p then some (m.restTable p).truncateBoundary else none

end NormalSurfaces.Knottedness.CompressedPattern

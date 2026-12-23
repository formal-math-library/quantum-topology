/-
Purging a cut complex of its product parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Truncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Purging

After a cut the cells between parallel discs, the prisms over old lakes and old plates make up a
product part, of a size that is not bounded. It is purged as follows. Some groups of cells, each
meeting the rest in one chain of glued regions and looking like a plate from outside, are
collapsed: plates take their places. The product part that is left is
cut off and thrown away after a test, and the edges that have come into the boundary are truncated.
The groups are apart, each is collapsed into what is kept and is tested alone.

## Main definitions

* `PatternedComplex.CapRecord`: a group of cells with its outer chain.
* `Knottedness.capRows`, `PatternedComplex.PlateData.IsPlateOf`: the plates of listed groups.
* `PatternedComplex.IsCollapsible`: the test of one group.
* `PatternedComplex.IsPurgedBy`, `PatternedComplex.IsPurge`: the complexes obtained by purging.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace PatternedComplex

variable (C : PatternedComplex)

/-- A group of cells to be collapsed: its darts, the darts naming the regions of its outer chain
in their order, and the number of sides of its plate that are lakes. -/
structure CapRecord where
  /-- The darts of the cells. -/
  node : Finset (Fin C.size)
  /-- The regions of the outer chain, each by its edge at the near end. -/
  out : List (Fin C.size)
  /-- The number of sides of the plate that are lakes. -/
  lakes : Fin 3

/-- The dart outside that the first region of the chain is glued to. -/
def CapRecord.receiver {C : PatternedComplex} (r : C.CapRecord) : Option (Fin C.size) :=
  r.out.head?.map C.glue

/-- Whether a group is collapsed into given darts. -/
def CapRecord.isInto {C : PatternedComplex} (r : C.CapRecord) (S : Finset (Fin C.size)) : Bool :=
  r.receiver.elim false fun d => decide (d ∈ S)

/-- The darts of the regions of an outer chain and those glued to them. -/
def chainDarts (out : List (Fin C.size)) : Finset (Fin C.size) :=
  (out.flatMap fun o => [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]).toFinset ∪
    (out.flatMap fun o =>
      [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]).toFinset.image
      C.glue

end PatternedComplex

/-- The rows of the sides of one plate, numbered from `start`: the dart glued to the side, the
number of the next side and whether the edge to it is marked. -/
def capRows {α : Type*} (start : ℕ) (glued : List α) (lakes : ℕ) : List (Option α × ℕ × Bool) :=
  (List.range (glued.length + lakes)).map fun i =>
    (glued[i]?, start + (i + 1) % (glued.length + lakes),
      decide (lakes = 2) && decide (i = glued.length))

/-- The rows of the sides of listed plates, numbered on. -/
def plateRows {α : Type*} : ℕ → List (List α × ℕ) → List (Option α × ℕ × Bool)
  | _, [] => []
  | start, r :: rs => capRows start r.1 r.2 ++ plateRows (start + (r.1.length + r.2)) rs

namespace PatternedComplex

variable {C : PatternedComplex}

/-- The plates are those of the listed groups, glued to the receiving darts. -/
structure PlateData.IsPlateOf (D : C.PlateData) (kept : Finset (Fin C.size))
    (plates : List (List (Fin C.size) × ℕ)) : Prop where
  /-- The kept darts are the given ones. -/
  kept_eq : D.kept = kept
  /-- The sides, their order and the lines are the listed ones. -/
  rows_eq : (List.ofFn fun i => (D.side i, (D.succ i : ℕ), D.line i)) = plateRows 0 plates

/-- A dart of the plated complex by its number. -/
noncomputable def PlateData.dartNumber (D : C.PlateData) :
    D.PlateDart ≃ Fin (C.plated D).size :=
  Fintype.equivFin D.PlateDart

variable (C)

/-- The plates of the listed groups, as seen by the cells that receive them. -/
def receivedPlates (rs : List C.CapRecord) : List (List (Fin C.size) × ℕ) :=
  rs.map fun r => (r.out.map C.glue, (r.lakes : ℕ))

open scoped Classical in
/-- The verticals among the kept darts and those of the plates that are glued into given cells. -/
noncomputable def PlateData.verticals {C : PatternedComplex} (D : C.PlateData)
    (V : Finset (Fin C.size))
    (P : Finset (Fin C.size)) : Finset D.PlateDart :=
  Finset.univ.filter fun u => match u with
    | .old d => d.1 ∈ V
    | .side (i, j) => (j = 1 ∨ j = 3) ∧
        ∃ k, D.succ.SameCycle i k ∧ ∃ d, D.side k = some d ∧ d ∈ P
    | .cover _ _ => False

/-- A group may be collapsed: alone, with its chain unglued, it is a cap, or it is a product over
a disc of the same shape. -/
def IsCollapsible (V : Finset (Fin C.size)) (r : C.CapRecord) : Prop :=
  ∃ (hQ : C.IsUngluable (C.chainDarts r.out)) (D : (C.unglue hQ).PlateData) (out : List _),
    D.IsPlateOf r.node [] ∧
    List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) r.out out ∧
    (((C.unglue hQ).plated D).IsCap out r.lakes ∨
      ∃ h : ((C.unglue hQ).plated D).IsProductSet
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding),
        (∀ u, u ∈ ((C.unglue hQ).plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)) ∧
        ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) ∧
        ((C.unglue hQ).plated D).IsBaseConnected
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ∧
        ((C.unglue hQ).plated D).HasFullEnds
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ∧
        baseEuler h = 1 ∧
        ((C.unglue hQ).plated D).verticalMarks
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) =
            (![0, 4, 6] : Fin 3 → ℕ) r.lakes ∧
        ∀ o ∈ r.out, o ∉ V)

/-- The darts outside all groups. -/
def keptDarts (rs : List C.CapRecord) : Finset (Fin C.size) :=
  Finset.univ.filter fun d => ∀ r ∈ rs, d ∉ r.node

/-- The listed groups can be collapsed, each into the kept darts. -/
structure IsCollapseList (V : Finset (Fin C.size)) (rs : List C.CapRecord) : Prop where
  /-- The groups are apart. -/
  disjoint : rs.Pairwise fun r s => Disjoint r.node s.node
  /-- The chain of a group is its own. -/
  out_mem : ∀ r ∈ rs, ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ r.node
  /-- A group is collapsed into kept darts. -/
  receiver : ∀ r ∈ rs, r.isInto (C.keptDarts rs) = true
  /-- Each group passes its test. -/
  collapsible : ∀ r ∈ rs, C.IsCollapsible V r

variable {C}

open scoped Classical in
/-- The verticals of one component of the base. -/
noncomputable def baseComponent (V : Finset (Fin C.size)) (d : Fin C.size) :
    Finset (Fin C.size) :=
  V.filter fun e => Relation.EqvGen (C.BaseStep V) d e

/-- The base of a component is connected. -/
theorem isBaseConnected_baseComponent (V : Finset (Fin C.size)) (d : Fin C.size) :
    C.IsBaseConnected (C.baseComponent V d) := by
  classical
  intro a ha b hb
  have hd := (Finset.mem_filter.1 ha).2
  have key : ∀ x y, Relation.EqvGen (C.BaseStep V) x y → Relation.EqvGen (C.BaseStep V) d x →
      Relation.EqvGen (C.BaseStep (C.baseComponent V d)) x y := by
    intro x y h
    induction h with
    | rel x y h =>
      exact fun hx => .rel _ _ ⟨Finset.mem_filter.2 ⟨h.1, hx⟩,
        Finset.mem_filter.2 ⟨h.2.1, .trans _ _ _ hx (.rel _ _ h)⟩, h.2.2⟩
    | refl x => exact fun _ => .refl x
    | symm x y h ih => exact fun hy => .symm _ _ (ih (.trans _ _ _ hy (.symm _ _ h)))
    | trans x y z h _ ih ih' => exact fun hx => .trans _ _ _ (ih hx) (ih' (.trans _ _ _ hx h))
  exact key a b (.trans _ _ _ (.symm _ _ hd) (Finset.mem_filter.1 hb).2) hd

open scoped Classical in
/-- The bridges whose edge has come into the boundary. -/
noncomputable def openBridge (C : PatternedComplex) (d : Fin C.size) : Bool :=
  decide (C.kind d = .glued) && decide (C.kind (C.flip d) = .glued) && !C.mark d &&
    decide (∃ e, circleSetoid C.flip C.glue d e ∧ C.kind e ≠ .glued)

/-- **The complex `C'` is obtained from `C` by the purge with the product part of verticals `V`
and the collapsed groups `rs`**: plates replace the groups, what is left of the product part is
unglued, passes the test and is left out, and opened bridges are truncated with marked seams. -/
def IsPurgedBy (C : PatternedComplex) (V : Finset (Fin C.size)) (rs : List C.CapRecord)
    (C' : PatternedComplex) : Prop :=
  C.IsProductSet V ∧ C.IsCollapseList V rs ∧
  ∃ (D : C.PlateData) (W : Finset (Fin (C.plated D).size)) (hW : (C.plated D).IsUngluable W)
    (L : List (Fin ((C.plated D).unglue hW).size))
    (hL : ((C.plated D).unglue hW).IsClosedList L)
    (hE : (((C.plated D).unglue hW).restrict L hL).IsTruncatable
      (openBridge (((C.plated D).unglue hW).restrict L hL))),
    D.IsPlateOf (C.keptDarts rs)
      (C.receivedPlates rs) ∧
    (∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
      ¬ (d ∈ (C.plated D).productDarts
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
          (C.plated D).glue d ∈ (C.plated D).productDarts
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding))) ∧
    (∀ d, d ∈ L ↔ d ∉ (C.plated D).productDarts
      ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)) ∧
    (∀ d ∈ (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding,
      ((C.plated D).unglue hW).glue d ∈
          (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding ∧
        ∃ h : ((C.plated D).unglue hW).IsProductSet (baseComponent
            (C := (C.plated D).unglue hW)
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) d),
          IsUsefulBase _ _ h) ∧
    C'.table = ((((C.plated D).unglue hW).restrict L hL).truncateSeamed hE).table

/-- **`C'` is a purge of `C`.** -/
def IsPurge (C C' : PatternedComplex) : Prop :=
  ∃ V rs, C.IsPurgedBy V rs C'

end PatternedComplex

end NormalSurfaces.Knottedness

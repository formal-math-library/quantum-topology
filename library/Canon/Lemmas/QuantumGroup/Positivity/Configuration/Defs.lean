/-
Flag configurations: combinatorial models of towers of partial flag bundles.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Flag configurations and their fixed points

A configuration describes, by fixed points of a torus, an iterated bundle of hyperplanes of
nodes in a frame with pinned lines, and on it a projective line bundle layer cut out by
staircases of arrows.

* `HodgeRiemann.Configuration`, `HodgeRiemann.Configuration.Arrow`: the data.
* `HodgeRiemann.Configuration.Point`: the fixed points.
* `HodgeRiemann.Configuration.Gen`, `HodgeRiemann.Configuration.value`: the generators and
  their restrictions to the fixed points.
* `HodgeRiemann.Configuration.tangent`, `HodgeRiemann.Configuration.pinned`: numerator and
  denominator of the Euler class at a fixed point.
* `HodgeRiemann.Configuration.localSum`: the localisation sum.
-/

open MvPolynomial

namespace HodgeRiemann

/-- A configuration of nodes and pinned lines in a frame `X` with blocks indexed by `V`. -/
structure Configuration (X V : Type) [Fintype X] [DecidableEq X] [DecidableEq V] where
  /-- The block of a coordinate. -/
  block : X → V
  /-- The number of groups. -/
  numGroups : ℕ
  /-- The span of a group. -/
  span : Fin numGroups → Finset X
  /-- The number of nodes. -/
  numNodes : ℕ
  /-- The block of a node. -/
  nodeBlock : Fin numNodes → V
  /-- The node containing a node, `none` for the whole block. -/
  up : Fin numNodes → Option (Fin numNodes)
  /-- The node contained in a node, `none` for the zero space. -/
  low : Fin numNodes → Option (Fin numNodes)
  /-- Whether a group is a hyperplane of its span, given by the coordinate left out, rather than
  a line, given by its coordinate. -/
  isDual : Fin numGroups → Bool
  /-- The node at which the chosen coordinate of a group is pinned. -/
  pin : Fin numGroups → Option (Fin numNodes)
  /-- The node at which the other coordinates of a group are pinned. -/
  pinRest : Fin numGroups → Option (Fin numNodes)
  /-- The codimension of a node in its block. -/
  codim : Fin numNodes → ℕ
  up_lt : ∀ r s, up r = some s → s < r
  low_lt : ∀ r s, low r = some s → s < r

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)

/-- The block of coordinates of `v`. -/
def blockSet (v : V) : Finset X := Finset.univ.filter fun x => c.block x = v

/-- The kernel sets of the nodes for the choices `pick` of one coordinate at every node. -/
def kernel (pick : Fin c.numNodes → X) (r : Fin c.numNodes) : Finset X :=
    (match _h : c.up r with
      | none => c.blockSet (c.nodeBlock r)
      | some s => kernel pick s).erase (pick r)
termination_by r.val
decreasing_by exact c.up_lt r s _h

/-- The kernel set of an optional node of the block `v`, the whole block for `none`. -/
def upSet (pick : Fin c.numNodes → X) (v : V) : Option (Fin c.numNodes) → Finset X
  | none => c.blockSet v
  | some s => c.kernel pick s

/-- The kernel set of an optional node, empty for `none`. -/
def lowSet (pick : Fin c.numNodes → X) : Option (Fin c.numNodes) → Finset X
  | none => ∅
  | some s => c.kernel pick s

/-- The choices of coordinates at the nodes that satisfy the containments between nodes. -/
def IsPick (pick : Fin c.numNodes → X) : Prop :=
  ∀ r, pick r ∈ c.upSet pick (c.nodeBlock r) (c.up r) \ c.lowSet pick (c.low r)

/-- Choices of lines of the groups and of coordinates at the nodes that satisfy every
containment. -/
abbrev FlagPoint : Type :=
  {p : (Fin c.numGroups → X) × (Fin c.numNodes → X) //
    (∀ g, p.1 g ∈ c.span g) ∧
    (∀ r, p.2 r ∈ c.upSet p.2 (c.nodeBlock r) (c.up r) \ c.lowSet p.2 (c.low r)) ∧
    (∀ g r, c.pin g = some r → p.1 g ∈ c.kernel p.2 r) ∧
    ∀ g r, c.pinRest g = some r → (c.span g).erase (p.1 g) ⊆ c.kernel p.2 r}

/-- The conditions that make a configuration an iterated bundle: groups are disjoint, lie in a
block and are pinned inside their block, `low` is contained in `up` with codimension `2` when it
is not zero, the nodes with zero `low` form one chain in each block, and the codimensions are
those of the kernel sets. -/
structure IsValid : Prop where
  span_nonempty : ∀ g, (c.span g).Nonempty
  span_disjoint : ∀ g g', g ≠ g' → Disjoint (c.span g) (c.span g')
  span_block : ∀ g r, c.pin g = some r ∨ c.pinRest g = some r →
    c.span g ⊆ c.blockSet (c.nodeBlock r)
  pinRest_eq_none : ∀ g, c.isDual g = false → c.pinRest g = none
  codim_low : ∀ r s, c.low r = some s → c.codim s = c.codim r + 1
  up_block : ∀ r s, c.up r = some s → c.nodeBlock s = c.nodeBlock r
  low_block : ∀ r s, c.low r = some s → c.nodeBlock s = c.nodeBlock r
  codim_up : ∀ r, c.codim r = ((c.up r).map c.codim).getD 0 + 1
  low_eq_none : ∀ r s, c.up r = some s → c.low r = none → c.low s = none
  eq_of_low_eq_none : ∀ r s, c.low r = none → c.low s = none →
    c.nodeBlock r = c.nodeBlock s → c.up r = c.up s → r = s
  low_subset_up : ∀ (pick : Fin c.numNodes → X) r, c.IsPick pick →
    c.lowSet pick (c.low r) ⊆ c.upSet pick (c.nodeBlock r) (c.up r)
  card_kernel : ∀ (pick : Fin c.numNodes → X) r, c.IsPick pick →
    (c.kernel pick r).card + c.codim r = (c.blockSet (c.nodeBlock r)).card

/-- An arrow with a staircase: two chains of nodes (`none` for the whole block) and, for each
level of the source, the number of levels of the target it may hit. -/
structure Arrow where
  /-- The block of the source. -/
  srcBlock : V
  /-- The block of the target. -/
  tgtBlock : V
  /-- The length of the source chain. -/
  srcLen : ℕ
  /-- The length of the target chain. -/
  tgtLen : ℕ
  /-- The source chain. -/
  src : Fin (srcLen + 1) → Option (Fin c.numNodes)
  /-- The target chain. -/
  tgt : Fin (tgtLen + 1) → Option (Fin c.numNodes)
  /-- The staircase. -/
  stair : Fin (srcLen + 1) → Fin (tgtLen + 1)

variable {c} in
/-- The conditions on an arrow: both chains are full flags above their level `0` and the
staircase is monotone and starts at `0`. -/
structure Arrow.IsValid (a : c.Arrow) : Prop where
  ne : a.srcBlock ≠ a.tgtBlock
  stair_zero : a.stair 0 = 0
  stair_mono : Monotone a.stair
  src_last : a.src (Fin.last _) = none
  tgt_last : a.tgt (Fin.last _) = none
  src_block : ∀ r s, a.src r = some s → c.nodeBlock s = a.srcBlock
  tgt_block : ∀ r s, a.tgt r = some s → c.nodeBlock s = a.tgtBlock
  src_step : ∀ (pick : Fin c.numNodes → X), c.IsPick pick → ∀ r : Fin a.srcLen,
    c.upSet pick a.srcBlock (a.src r.castSucc) ⊆ c.upSet pick a.srcBlock (a.src r.succ) ∧
      (c.upSet pick a.srcBlock (a.src r.castSucc)).card + 1 =
        (c.upSet pick a.srcBlock (a.src r.succ)).card
  tgt_step : ∀ (pick : Fin c.numNodes → X), c.IsPick pick → ∀ r : Fin a.tgtLen,
    c.upSet pick a.tgtBlock (a.tgt r.castSucc) ⊆ c.upSet pick a.tgtBlock (a.tgt r.succ) ∧
      (c.upSet pick a.tgtBlock (a.tgt r.castSucc)).card + 1 =
        (c.upSet pick a.tgtBlock (a.tgt r.succ)).card

variable {k : ℕ} (arr : Fin k → c.Arrow)

/-- The parameters: the coordinates of the frame and one scalar for each arrow. -/
abbrev Param (_ : Configuration X V) (k : ℕ) : Type := X ⊕ Fin k

/-- An entry of a staircase: an arrow, a level of the source and a level of the target below
the staircase, both counted from `1`. -/
abbrev Entry : Type :=
  Σ a : Fin k, {rs : Fin (arr a).srcLen × Fin (arr a).tgtLen //
    (rs.2 : ℕ) < (arr a).stair rs.1.succ}

/-- A fixed point: a point of the flags and either the zero root or an entry. -/
abbrev Point : Type := c.FlagPoint × Option (c.Entry arr)

/-- The sum of the parameters outside a kernel set of the block `v`. -/
noncomputable def chern (pick : Fin c.numNodes → X) (v : V) (o : Option (Fin c.numNodes)) :
    MvPolynomial (c.Param k) ℝ :=
  ∑ x ∈ c.blockSet v \ c.upSet pick v o, MvPolynomial.X (Sum.inl x)

/-- The root of the line layer at an entry: `x_r - x'_s - τ`, and `0` at the zero root. -/
noncomputable def root (p : c.FlagPoint) :
    Option (c.Entry arr) → MvPolynomial (c.Param k) ℝ
  | none => 0
  | some ⟨a, ⟨(r, s), _⟩⟩ =>
    (c.chern p.1.2 (arr a).srcBlock ((arr a).src r.castSucc) -
        c.chern p.1.2 (arr a).srcBlock ((arr a).src r.succ)) -
      (c.chern p.1.2 (arr a).tgtBlock ((arr a).tgt s.castSucc) -
        c.chern p.1.2 (arr a).tgtBlock ((arr a).tgt s.succ)) -
      MvPolynomial.X (Sum.inr a)

/-- The generators: a class for every node, every group, and the class of the line layer. -/
abbrev Gen : Type := Fin c.numNodes ⊕ Fin c.numGroups ⊕ Unit

/-- The restriction of a polynomial in the generators to a fixed point. -/
noncomputable def value (p : c.Point arr) :
    MvPolynomial c.Gen ℝ →ₐ[ℝ] MvPolynomial (c.Param k) ℝ :=
  MvPolynomial.aeval (Sum.elim (fun r => c.chern p.1.1.2 (c.nodeBlock r) (some r))
    (Sum.elim (fun g => if c.isDual g then MvPolynomial.X (Sum.inl (p.1.1.1 g))
      else -MvPolynomial.X (Sum.inl (p.1.1.1 g))) fun _ => c.root arr p.1 p.2))

/-- The product of the weights of the tower at a fixed point. -/
noncomputable def tangent (p : c.Point arr) : MvPolynomial (c.Param k) ℝ :=
  (∏ g, ∏ s ∈ (c.span g).erase (p.1.1.1 g),
      if c.isDual g then MvPolynomial.X (Sum.inl (p.1.1.1 g)) - MvPolynomial.X (Sum.inl s)
      else MvPolynomial.X (Sum.inl s) - MvPolynomial.X (Sum.inl (p.1.1.1 g))) *
    (∏ r, ∏ a ∈ c.kernel p.1.1.2 r \ c.lowSet p.1.1.2 (c.low r),
          (MvPolynomial.X (Sum.inl (p.1.1.2 r)) - MvPolynomial.X (Sum.inl a))) *
    ∏ e ∈ Finset.univ.erase p.2, (c.root arr p.1 p.2 - c.root arr p.1 e)

/-- The product of the weights of the conditions imposed by the pins at a fixed point. -/
noncomputable def pinned (p : c.Point arr) : MvPolynomial (c.Param k) ℝ :=
  ∏ g, (match c.pin g with
    | none => 1
    | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel p.1.1.2 r,
        (MvPolynomial.X (Sum.inl b) - MvPolynomial.X (Sum.inl (p.1.1.1 g)))) *
    match c.pinRest g with
    | none => 1
    | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel p.1.1.2 r,
        ∏ s ∈ (c.span g).erase (p.1.1.1 g),
          (MvPolynomial.X (Sum.inl b) - MvPolynomial.X (Sum.inl s))

/-- The localisation sum of a polynomial in the generators. -/
noncomputable def localSum (f : MvPolynomial c.Gen ℝ) :
    FractionRing (MvPolynomial (c.Param k) ℝ) :=
  ∑ p : c.Point arr, algebraMap _ _ (c.value arr p f * c.pinned arr p) /
    algebraMap _ _ (c.tangent arr p)

/-- The dimension of the iterated bundle described by the configuration. -/
def dimension : ℤ :=
  ((∑ g, (((c.span g).card : ℤ) - 1)) +
      ∑ r, ((((c.low r).map c.codim).getD (c.blockSet (c.nodeBlock r)).card : ℤ) -
        ((c.up r).map c.codim).getD 0 - 1)) -
    (∑ g, ((((c.pin g).map c.codim).getD 0 : ℤ) +
      (((c.span g).card : ℤ) - 1) * ((c.pinRest g).map c.codim).getD 0)) +
        (Fintype.card (c.Entry arr) : ℤ)

end Configuration

end HodgeRiemann

/-
Surfaces of finite type with one boundary circle marked as a closed chain of arcs.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.ArcChain
import Canon.Lemmas.Surface.TypeCompact

/-!
# Marked pieces

A *marked piece* is a subset `A` of a space which, with the subspace topology, is a compact
orientable surface of genus `g` with `n + 1` boundary circles, one of which is given as a closed
chain of arcs (`Surface.IsClosedChain`).  A *marked disc* is the case `g = 0`, `n = 0`.  Marked
pieces are the unit of the cut-and-paste calculus of discs and bands: the order of the chain is a
direction of the boundary circle, and two pieces are glued along a side of the one and the
reversed side of the other.

* `Surface.IsMarked A l g n`: `A` has type `(g, n + 1, 0)` and the closed chain `l` consists of
  non-planar points of `A`;
* `Surface.discArc`: the arcs of the boundary circle of an embedded disc;
* `Surface.Band`, `Surface.Band.IsOn`: a band attached to two sides of a family of chains.
-/

open Set Function Metric

noncomputable section

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The subset `A` is a **marked piece**: with the subspace topology it is a compact orientable
surface of genus `g` with `n + 1` boundary circles, and the closed chain `l` lies in `A` and
consists of points at which `A` is not planar, so that it is one of the boundary circles. -/
structure IsMarked (A : Set X) (l : List C(unitInterval, X)) (g n : ℕ) : Prop where
  isOfType : IsOfType ↥A g (n + 1) 0
  isClosedChain : IsClosedChain l
  subset : ∀ c ∈ l, range c ⊆ A
  not_isPlanarAt : ∀ a : ↥A, (a : X) ∈ ⋃ c ∈ l, range c → ¬ IsPlanarAt a

/-- The arc of the boundary circle of an embedded closed disc between the angles `θ₀` and
`θ₁`. -/
def discArc (e : C(closedBall (0 : ℂ) 1, X)) (θ₀ θ₁ : ℝ) : C(unitInterval, X) :=
  e.comp ⟨fun s => ⟨(angleArc θ₀ θ₁ s : ℂ), by
    rw [mem_closedBall, dist_zero_right, Circle.norm_coe]⟩, by fun_prop⟩

/-- A band: a disc, two arcs `fst`, `snd` along which it is attached, and its two free sides.
The boundary circle of the band is the closed chain `reverse fst`, `left`, `reverse snd`,
`right`. -/
structure Band (X : Type*) [TopologicalSpace X] where
  /-- The band as a set. -/
  carrier : Set X
  /-- The first side of the chain the band is attached to. -/
  fst : C(unitInterval, X)
  /-- The second side of the chain the band is attached to. -/
  snd : C(unitInterval, X)
  /-- The free side from the beginning of `fst` to the end of `snd`. -/
  left : C(unitInterval, X)
  /-- The free side from the beginning of `snd` to the end of `fst`. -/
  right : C(unitInterval, X)

/-- The band `b` is attached to the set `U` along two arcs of the list `L`: its two attaching
arcs belong to `L`, the band is a marked disc whose boundary chain runs through the reversed
attaching arcs and the two free sides, and it meets `U` exactly in the two attaching arcs. -/
def Band.IsOn (b : Band X) (U : Set X) (L : List C(unitInterval, X)) : Prop :=
  b.fst ∈ L ∧ b.snd ∈ L ∧
    IsMarked b.carrier [reverseArc b.fst, b.left, reverseArc b.snd, b.right] 0 0 ∧
      U ∩ b.carrier = range b.fst ∪ range b.snd

/-- The same band with the roles of its two attaching arcs exchanged. -/
def Band.swap (b : Band X) : Band X where
  carrier := b.carrier
  fst := b.snd
  snd := b.fst
  left := b.right
  right := b.left

/-! ### Basic facts on marked pieces -/

/-- A marked piece is compact. -/
theorem IsMarked.isCompact {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (h : IsMarked A l g n) : IsCompact A :=
  isCompact_iff_compactSpace.2 h.isOfType.compactSpace

/-- Rotating the chain of a marked piece. -/
theorem IsMarked.rotate {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (h : IsMarked A l g n) (k : ℕ) : IsMarked A (l.rotate k) g n where
  isOfType := h.isOfType
  isClosedChain := h.isClosedChain.rotate k
  subset c hc := h.subset c (List.mem_rotate.1 hc)
  not_isPlanarAt a ha := h.not_isPlanarAt a (by simpa only [List.mem_rotate] using ha)

/-- Cutting one arc of the chain of a marked piece into `m ≥ 1` arcs, or merging them back. -/
theorem isMarked_subdivideArc_iff {A : Set X} {l₁ l₂ : List C(unitInterval, X)}
    {c : C(unitInterval, X)} {m : ℕ} (hm : 0 < m) (hne : l₁ ++ l₂ ≠ []) {g n : ℕ} :
    IsMarked A (l₁ ++ subdivideArc m c ++ l₂) g n ↔ IsMarked A (l₁ ++ c :: l₂) g n := by
  have hU : ⋃ d ∈ l₁ ++ subdivideArc m c ++ l₂, range d = ⋃ d ∈ l₁ ++ c :: l₂, range d := by
    ext x
    have hx := Set.ext_iff.1 (iUnion_range_subdivideArc (c := c) hm) x
    simp only [mem_iUnion, exists_prop] at hx
    simp only [mem_iUnion, exists_prop, List.mem_append, List.mem_cons, or_and_right, exists_or,
      exists_eq_left, hx, or_assoc]
  have hS : (∀ d ∈ l₁ ++ subdivideArc m c ++ l₂, range d ⊆ A) ↔
      ∀ d ∈ l₁ ++ c :: l₂, range d ⊆ A := by
    rw [← iUnion₂_subset_iff, ← iUnion₂_subset_iff, hU]
  constructor
  · intro h
    exact ⟨h.isOfType, (isClosedChain_subdivideArc_iff hm hne).1 h.isClosedChain,
      hS.1 h.subset, fun a ha => h.not_isPlanarAt a (hU ▸ ha)⟩
  · intro h
    exact ⟨h.isOfType, (isClosedChain_subdivideArc_iff hm hne).2 h.isClosedChain,
      hS.2 h.subset, fun a ha => h.not_isPlanarAt a (hU ▸ ha)⟩

/-- A band attached with its roles exchanged is attached. -/
theorem Band.IsOn.swap {b : Band X} {U : Set X} {L : List C(unitInterval, X)} (h : b.IsOn U L) :
    b.swap.IsOn U L := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨h₂, h₁, h₃.rotate 2, h₄.trans (union_comm _ _)⟩

end Surface

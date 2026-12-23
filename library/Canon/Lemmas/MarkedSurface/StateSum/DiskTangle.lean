/-
Tangles in a disc of a marked surface: the vocabulary of the local moves of a state sum.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Basic
import Canon.Lemmas.Jordan.Theta

/-!
# Tangles in a disc

The local moves of a state sum (a strand swept across a disc, a loop or a monogon crossed by the
rest of the diagram) take place in a closed disc `B` of the surface through which the rest `K₀`
of the diagram passes.  This file fixes the vocabulary.

## Main definitions

* `MarkedSurface.CrossesAt K A x`: the sets `K` and `A` cross at `x`, as the two axes of a planar
  chart.
* `MarkedSurface.IsDiskTangle M B Γ K₀ F`: the closed set `K₀` is a tangle in the disc `B` with
  boundary circle `Γ`, with corners `F`.
* `MarkedSurface.IsRoom M D C B Γ F`: the disc `D` with boundary circle `C` is room around the
  disc `B`.
* `MarkedSurface.tangleCrossings`, `MarkedSurface.tangleLoops`: the crossings and the loops of a
  tangle inside the disc.
* `MarkedSurface.IsSweep M B K₀ α β a b`: the arcs `α`, `β` bound the lens `B`, across which the
  arc `α` of the diagram `K₀ ∪ α` is swept to `β`.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The sets `K` and `A` cross at `x`: in a planar chart at `x` the set `K` is the real axis and
`A` is the imaginary axis. -/
def CrossesAt (K A : Set S) (x : S) : Prop :=
  ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∧ e x = 0 ∧
    e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
    e '' (A ∩ e.source) = {z | z.re = 0} ∩ e.target

/-- The closed set `K₀` is a *tangle in the disc* `B` with boundary circle `Γ` and corners `F`:
the interior of the disc is open in `S`; off the finite set `F` of corners, `K₀` meets `Γ` only
in crossings, finitely many; and inside the disc `K₀` agrees with a curve diagram. -/
structure IsDiskTangle (M B Γ K₀ F : Set S) : Prop where
  /-- The disc. -/
  disk : IsDisk B Γ
  /-- The interior of the disc is open in `S`. -/
  isOpen : IsOpen (B \ Γ)
  /-- The rest of the diagram is closed. -/
  closed : IsClosed K₀
  /-- There are finitely many corners. -/
  finite_corners : F.Finite
  /-- The rest of the diagram meets the boundary of the disc in finitely many points. -/
  finite_inter : (K₀ ∩ Γ).Finite
  /-- Off the corners the rest of the diagram crosses the boundary of the disc. -/
  crosses : ∀ x ∈ K₀ ∩ Γ, x ∉ F → CrossesAt K₀ Γ x
  /-- Inside the disc the rest of the diagram is a curve diagram. -/
  diagram : ∃ K, IsCurveDiagram M K ∧ K ∩ (B \ Γ) = K₀ ∩ (B \ Γ)

/-- The disc `D` with boundary circle `C` is *room* around the disc `B` with boundary circle `Γ`
and corners `F`: its interior is open in `S` and contains `Γ` except the corners, which lie on
`C`, and its marked points lie inside `B` or are corners. -/
structure IsRoom (M D C B Γ F : Set S) : Prop where
  /-- The ambient disc. -/
  disk : IsDisk D C
  /-- The interior of the ambient disc is open in `S`. -/
  isOpen : IsOpen (D \ C)
  /-- The disc lies in the ambient disc. -/
  subset : B ⊆ D
  /-- The two boundary circles meet exactly in the corners. -/
  boundary : Γ ∩ C = F
  /-- The marked points of the ambient disc are inside the disc or are corners. -/
  marked : D ∩ M ⊆ (B \ Γ) ∪ F

/-- The crossings of `K₀` inside the disc `B` with boundary circle `Γ`. -/
def tangleCrossings (M B Γ K₀ : Set S) : Set S :=
  {x | x ∈ B \ Γ ∧ x ∉ M ∧ PlanarAt K₀ x cross}

/-- The loops of `K₀` inside the disc `B` with boundary circle `Γ` that pass through no marked
point. -/
def tangleLoops (M B Γ K₀ : Set S) : Set (Set S) :=
  {J | Jordan.IsJordanCurve J ∧ J ⊆ K₀ ∩ (B \ Γ) ∧ J ∩ M = ∅}

/-- A *sweep*: the arcs `α`, `β` from `a` to `b` bound the closed disc `B` (the lens), whose
interior is open in `S` and which contains no marked point except possibly its corners `a`, `b`;
the closed set `K₀` crosses `α ∪ β` at every common point other than the corners; and `K₀ ∪ α`,
`K₀ ∪ β` are curve diagrams.  The sweep replaces the diagram `K₀ ∪ α` by `K₀ ∪ β`. -/
structure IsSweep (M B K₀ α β : Set S) (a b : S) : Prop where
  /-- The lens is a disc bounded by the two arcs. -/
  disk : IsDisk B (α ∪ β)
  /-- The interior of the lens is open in `S`. -/
  isOpen : IsOpen (B \ (α ∪ β))
  /-- The only marked points of the lens are corners. -/
  marked : B ∩ M ⊆ {a, b}
  /-- The first arc. -/
  left : Jordan.IsArc α a b
  /-- The second arc. -/
  right : Jordan.IsArc β a b
  /-- The arcs meet in the corners only. -/
  inter : α ∩ β = {a, b}
  /-- The rest of the diagram is closed. -/
  closed : IsClosed K₀
  /-- Off the corners, the rest of the diagram meets the boundary of the lens only in
  crossings. -/
  crosses : ∀ x ∈ K₀ ∩ (α ∪ β), x ≠ a → x ≠ b → CrossesAt K₀ (α ∪ β) x
  /-- The diagram before the sweep. -/
  diagram_left : IsCurveDiagram M (K₀ ∪ α)
  /-- The diagram after the sweep. -/
  diagram_right : IsCurveDiagram M (K₀ ∪ β)

end MarkedSurface

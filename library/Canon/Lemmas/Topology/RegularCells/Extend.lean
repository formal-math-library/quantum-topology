/-
Regular cells of a space from cells of a part and cells of the rest.
-/
import Canon.Lemmas.Topology.RegularCells.Partition

/-!
# Adding cells to cells of a part

Cells which partition a part of a space and cells whose open parts partition the rest, with
boundaries in open cells of smaller dimension of either kind, are together regular cells.

* `Topology.IsCellPartition.extend`: the regular cells.
-/

open Metric Set

noncomputable section

namespace Topology

variable {X : Type*} [TopologicalSpace X] {C D : Type*} {S : Set X} {dim : C → ℕ}
  {cell : ∀ c, (Fin (dim c) → ℝ) → X} {dim' : D → ℕ} {cell' : ∀ d, (Fin (dim' d) → ℝ) → X}

/-- The maps of the cells of both kinds. -/
def extendCell (cell : ∀ c, (Fin (dim c) → ℝ) → X) (cell' : ∀ d, (Fin (dim' d) → ℝ) → X) :
    ∀ x : C ⊕ D, (Fin (Sum.elim dim dim' x) → ℝ) → X
  | .inl c => cell c
  | .inr d => cell' d

/-- Cells of a part and cells of the rest as regular cells. -/
def IsCellPartition.extend (h : IsCellPartition S dim cell)
    (hcont : ∀ d, ContinuousOn (cell' d) (closedBall 0 1))
    (hinj : ∀ d, InjOn (cell' d) (closedBall 0 1))
    (hrest : ∀ d, MapsTo (cell' d) (ball 0 1) Sᶜ)
    (hcover : ∀ x ∉ S, ∃! d, x ∈ cell' d '' ball 0 1)
    (hsphere : ∀ d, ∀ v ∈ sphere (0 : Fin (dim' d) → ℝ) 1,
      ∃ f : C ⊕ D, Sum.elim dim dim' f < dim' d ∧
        cell' d v ∈ extendCell cell cell' f '' ball 0 1 ∧
        extendCell cell cell' f '' ball 0 1 ⊆ cell' d '' sphere 0 1) :
    RegularCells X (C ⊕ D) where
  dim := Sum.elim dim dim'
  cell := extendCell cell cell'
  continuousOn_cell := Sum.rec h.continuousOn hcont
  injOn_cell := Sum.rec h.injOn hinj
  existsUnique_open x := by
    have hnot : ∀ d, x ∈ S → x ∉ cell' d '' ball 0 1 := by
      rintro d hx ⟨v, hv, rfl⟩
      exact hrest d hv hx
    by_cases hx : x ∈ S
    · obtain ⟨c, hc, hu⟩ := h.existsUnique_open x hx
      refine ⟨.inl c, hc, ?_⟩
      rintro (c' | d) h'
      · exact congrArg Sum.inl (hu c' h')
      · exact absurd h' (hnot d hx)
    · obtain ⟨d, hd, hu⟩ := hcover x hx
      refine ⟨.inr d, hd, ?_⟩
      rintro (c | d') h'
      · obtain ⟨v, hv, rfl⟩ := h'
        exact absurd (h.mapsTo c (ball_subset_closedBall hv)) hx
      · exact congrArg Sum.inr (hu d' h')
  exists_of_mem_sphere := by
    rintro (c | d) v hv
    · obtain ⟨f, h1, h2, h3⟩ := h.exists_of_mem_sphere c v hv
      exact ⟨.inl f, h1, h2, h3⟩
    · exact hsphere d v hv

end Topology

/-
The diagram cut along the tails near the square of a cut and its two corners.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordClear

/-!
# The cut diagram near the square of a cut

For small splicing widths, the diagram cut along the tails meets the square of the mark of a
cut, and the neighbourhoods of the two points at which the arc of the cut enters and leaves the
square, only by the ribbon of the cut, at parameters near the arc.

* `RibbonGraphB.Diagram.Cut.exists_forall_strand_cut_loc`: the statement.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut) (τ : x.diagram.TailSystem)

/-- **The cut diagram near the square of the mark and its two corners**: for small widths, a
point of the cut diagram that lies in the square of the mark, or near the point at which the
arc of the cut enters or leaves the square, is a point of the ribbon of the cut at a parameter
near the arc. -/
theorem exists_forall_strand_cut_loc (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (E : Diagram A' B)
      (hE : E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ)) (r : Fin x.reparam.diagram.graph.cut.ribbons),
      ∀ s ∈ Icc (0 : ℝ) 1, (E.strand (hE.ribbon r) s ∈ x.square '' unitSquare ∨
          dist (E.strand (hE.ribbon r) s) (D.strand x.r x.lo) < ε ∨
          dist (E.strand (hE.ribbon r) s) (D.strand x.r x.hi) < ε) →
        r = x.r ∧ x.cutArcParam τ s ∈ Icc (x.lo - η) (x.hi + η) := by
  have hlh := x.lo_lt_hi
  obtain ⟨δ₁, hδ₁, h1⟩ := x.exists_forall_strand_cut_mem_square τ hτ hoff
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, h2⟩ := x.exists_forall_strand_cut_near τ hτ hoff
    (t₀ := x.lo) ⟨le_rfl, hlh.le⟩ hη
  obtain ⟨ε₃, hε₃, δ₃, hδ₃, h3⟩ := x.exists_forall_strand_cut_near τ hτ hoff
    (t₀ := x.hi) ⟨hlh.le, le_rfl⟩ hη
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro δ hδ A' E hE r s hs hmem
  have hd1 : δ ∈ Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hd2 : δ ∈ Ioo 0 δ₂ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hd3 : δ ∈ Ioo 0 δ₃ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  rcases hmem with hm | hm | hm
  · obtain ⟨hr, hθ⟩ := h1 δ hd1 E hE r s hs hm
    exact ⟨hr, by linarith [hθ.1], by linarith [hθ.2]⟩
  · obtain ⟨hr, hθ⟩ := h2 δ hd2 E hE r s hs (hm.trans_le (min_le_left _ _))
    rw [abs_le] at hθ
    exact ⟨hr, by linarith [hθ.1], by linarith [hθ.2]⟩
  · obtain ⟨hr, hθ⟩ := h3 δ hd3 E hE r s hs (hm.trans_le (min_le_right _ _))
    rw [abs_le] at hθ
    exact ⟨hr, by linarith [hθ.1], by linarith [hθ.2]⟩

end Cut

end Diagram

end RibbonGraphB

end

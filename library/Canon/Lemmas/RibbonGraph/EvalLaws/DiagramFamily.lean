/-
Smooth families of ribbon diagrams on one ribbon graph.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFamily
import Canon.RibbonGraph.Family

/-!
# Smooth families of ribbon diagrams

The stages of an isotopy of ribbon diagrams form a smooth family of diagrams
(`RibbonGraphB.Diagram.Family`).

## Main definitions

* `RibbonGraphB.Diagram.IsIsotopy.family`: the stages of an isotopy form a family.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace IsIsotopy

variable {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' : Diagram A B}

/-- **The stages of an isotopy form a smooth family** of diagrams over all times, on the graph
of the diagram that is moved. -/
def family (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) : Family A B univ where
  graph := D.graph
  colouring := D.colouring
  strand r p := (hH.stage hA hB p.1).strand r p.2
  framing r p := (hH.stage hA hB p.1).framing r p.2
  plaque c p := (hH.stage hA hB p.1).plaque c p.2
  strand_contDiffOn r := (hH.contDiff_stage_strand hA hB r).contDiffOn
  framing_contDiffOn r := (hH.contDiff_stage_framing hA hB r).contDiffOn
  plaque_contDiffOn c := (hH.contDiff_stage_plaque hA hB c).contDiffOn
  exists_diagram t _ := ⟨hH.stage hA hB t, rfl⟩

/-- The diagram at the time `t` of the family of the stages of an isotopy is the stage of the
isotopy at the time `t`. -/
theorem family_diagram (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ) :
    (hH.family hA hB).diagram t (mem_univ t) = hH.stage hA hB t :=
  ((hH.family hA hB).eq_diagram (mem_univ t) rfl).symm

end IsIsotopy

end Diagram

end RibbonGraphB

end

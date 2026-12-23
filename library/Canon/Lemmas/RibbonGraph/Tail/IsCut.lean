/-
A diagram can be cut along every separated system of tails.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.Tail.FineWidth

/-!
# Existence of the cut diagram

For a separated system of tails of a ribbon diagram, and every boundary whose points are the
points of the bottom of the diagram and the feet of the tails, there is a diagram that is the
diagram cut along the tails (`RibbonGraphB.Diagram.TailSystem.exists_isCut`).
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology

universe v u

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram can be cut along a separated system of tails: for every boundary whose points are
the points of the bottom of the diagram and the feet of the tails there is a diagram without
coupons, with that bottom, that is the diagram cut along the tails. -/
theorem exists_isCut (hτ : τ.IsSeparated) {A' : Boundary V} (hA' : A'.pts = A.pts ∪ τ.feet) :
    ∃ E : Diagram A' B, τ.IsCut E := by
  obtain ⟨η, -, h⟩ := exists_isFine hτ
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hδ₁' : (0 : ℝ) < δ₁ := hδ₁
  have hmem : δ₁ / 2 ∈ Ioo (0 : ℝ) δ₁ := ⟨by positivity, by linarith⟩
  exact ⟨τ.cutDiagram hτ (hsub hmem) A' hA', hA', δ₁,
    fun δ hδ => ⟨τ.cutDiagram hτ (hsub hδ) A' hA', hasStrands_cutDiagram hτ (hsub hδ) A' hA'⟩,
    δ₁ / 2, hmem, hasStrands_cutDiagram hτ (hsub hmem) A' hA'⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The diagram cut along a separated system of tails, over the bottom formed by the bottom of
the diagram and the feet. -/
theorem exists_isCut_bottom (hτ : τ.IsSeparated) : ∃ E : Diagram (τ.bottom hτ) B, τ.IsCut E :=
  exists_isCut hτ rfl

end TailSystem

end Diagram

end RibbonGraphB

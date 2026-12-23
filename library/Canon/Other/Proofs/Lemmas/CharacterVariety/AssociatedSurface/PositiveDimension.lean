import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.CurveExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.Action
import Canon.Other.Proofs.Lemmas.CharacterVariety.SmoothModelPoint

/-!
# Actions on trees from a positive-dimensional character variety

For a finitely generated group with a component of positive dimension in its character variety
some curve of representations gives, at an ideal point, a fixed-point-free action on the tree.
-/

noncomputable section

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G] [Group.FG G]

/-- A finitely generated group with a positive-dimensional component of its character variety has
a curve of representations with an ideal point whose tree the group moves nontrivially. -/
theorem exists_idealPoint_isNontrivialAction
    (h : ∃ P ∈ componentIdeals G, 1 ≤ subvarietyDim G P) :
    ∃ (Q : Ideal (representationRing G)) (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField),
      IsIdealPoint Q y ∧ BassSerreTree.IsNontrivialAction y (tautologicalRepresentation Q) := by
  obtain ⟨Q, hQ, y, hy, g, hg⟩ := exists_idealPoint_trace_pole h
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible y
  exact ⟨Q, hQ, y, hy, fun v => ⟨g, fun hv => hg (BassSerreTree.trace_mem_of_fixes hπ hv)⟩⟩

end Canon.CharacterVariety

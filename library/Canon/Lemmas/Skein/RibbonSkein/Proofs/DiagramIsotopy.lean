/-
Deformations of the piece of a ribbon graph in a cube extend to isotopies of the graph.
-/
import Canon.Lemmas.Skein.RibbonSkein.Proofs.CubeIsotopy
import Canon.Lemmas.Skein.RibbonSkein.Proofs.GraphCubeChart

/-!
# Isotopies of a ribbon graph in a cube

When the piece of a ribbon graph in an oriented coordinate cube of a 3-manifold is a diagram, a
deformation of the diagram gives an isotopy of the graph to one with the new piece in the cube and
the same part outside.

## Main results

* `RibbonSkein.exists_isotopic_of_isDeformableTo`: the isotopic graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-- **Isotopies in a cube.** When the piece of the graph `T` in the cube `β` is the diagram `P`
and `P` is deformable to `P'`, the graph is isotopic to a graph with the piece `P'` in the cube and
the same part outside. -/
theorem exists_isotopic_of_isDeformableTo (hβ : IsOrientedCube o β) {A B : Boundary C}
    {P P' : Diagram A B} (h : P.IsDeformableTo P') {T : InManifold C o}
    (hT : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image I β P.figure) :
    ∃ T' : InManifold C o, EmbeddedRibbonGraph.Isotopic T T' ∧
      ManifoldFigure.part T'.figure (β '' Icc 0 1) = Figure.image I β P'.figure ∧
      ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ =
        ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [IsOrientedCube.finrank_eq hβ]
    norm_num)
  have := FiniteDimensional.complete ℝ E
  obtain ⟨ψ, N, hψ, hN⟩ := exists_isSpaceChart_cube T hβ fun w hw => by
    refine or_iff_not_imp_right.2 fun hd => ?_
    obtain ⟨w₀, hw₀, -, hs⟩ := (Set.ext_iff.1 (congrArg Prod.snd hT) w).1
      ⟨hw, not_disjoint_iff_nonempty_inter.1 hd⟩
    rw [hs.range_eq]
    rintro _ ⟨q, rfl⟩
    exact ⟨_, interior_subset (openCube_subset_interior_cube
      (P.figure_subset_cube.2 w₀ hw₀ q)), rfl⟩
  exact exists_isotopic_of_isSpaceChart hψ hβ (subset_union_right.trans hN)
    (subset_union_left.trans hN) h hT

end RibbonSkein

end

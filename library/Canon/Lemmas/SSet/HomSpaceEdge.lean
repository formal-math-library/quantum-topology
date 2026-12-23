import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The edge of a vertex of a mapping space

A vertex of the mapping space `Map(x, y)` of a simplicial set `X` gives an edge of `X` from `x`
to `y`, and an edge of `Map(x, y)` gives a square whose two triangles compare the edges at its
ends.

## Main results

* `SSet.homSpaceEdge`: the edge of a vertex of a mapping space.
* `SSet.homSpaceEdge_eq_of_homSpaceCylinder`: the edge of the vertex given by an edge `E` is `E`.
* `SSet.exists_compStruct_homSpaceEdge`: the square of an edge of a mapping space.
-/

universe u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

section HomSpaceEdge

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- The edge of `X` from `x` to `y` given by a vertex of the mapping space `Map(x, y)`: the image
of the nondegenerate edge of `Δ¹` under the cylinder of the vertex. -/
noncomputable def homSpaceEdge (a : (homSpace X x y) _⦋0⦌) : Edge x y :=
  Edge.mk ((homSpaceCylinder (yonedaEquiv.symm a)).app (op ⦋1⦌)
      (stdSimplex.objMk₁ 1, (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0)))
    (by
      rw [SimplicialObject.δ_def, ← show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl]
      exact homSpaceCylinder_app_objMk₁_one_vertex _ _ 0)
    (by
      rw [SimplicialObject.δ_def, ← show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl]
      exact homSpaceCylinder_app_objMk₁_one_vertex _ _ 1)

/-- The edge of the vertex of `Map(x, y)` whose cylinder is the projection to `Δ¹` followed by the
map of an edge `E` is `E`. -/
theorem homSpaceEdge_eq_of_homSpaceCylinder (k : (Δ[0] : SSet.{u}) ⟶ homSpace X x y) (E : Edge x y)
    (hk : homSpaceCylinder k = fst _ _ ≫ yonedaEquiv.symm E.edge) :
    homSpaceEdge (yonedaEquiv k) = E := by
  apply Edge.ext
  change (homSpaceCylinder (yonedaEquiv.symm (yonedaEquiv k))).app (op ⦋1⦌) _ = E.edge
  rw [Equiv.symm_apply_apply, hk]
  have hI : (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = yonedaEquiv (𝟙 _) :=
    stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
  change (yonedaEquiv.symm E.edge).app _ (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = E.edge
  rw [hI]
  exact yonedaEquiv_symm_app_id _

/-- An edge of `Map(x, y)` from `a` to `b` is a square in `X` with degenerate sides at `x` and at
`y`: the edges of `a` and of `b` have the same composite with these, the diagonal of the
square. -/
theorem exists_compStruct_homSpaceEdge {a b : (homSpace X x y) _⦋0⦌} (e : Edge a b) :
    ∃ Dg : Edge x y, Nonempty (Edge.CompStruct (Edge.id x) (homSpaceEdge b) Dg) ∧
      Nonempty (Edge.CompStruct (homSpaceEdge a) (Edge.id y) Dg) := by
  have hd : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (c : (homSpace X x y) _⦋0⦌),
      (yonedaEquiv.symm e.edge).app _ v = c →
      (homSpaceCylinder (yonedaEquiv.symm c)).app (op ⦋1⦌)
        (stdSimplex.objMk₁ 1, (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0)) =
      (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
        (stdSimplex.objMk₁ 1, (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) := by
    intro v c hc
    have hk : const v ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm c := by
      rw [const_comp, hc]
      exact (yonedaEquiv_symm_zero _).symm
    rw [← hk, homSpaceCylinder_comp]
    rfl
  refine exists_compStruct_of_homSpace_edge (yonedaEquiv.symm e.edge) (homSpaceEdge a)
    (homSpaceEdge b) ?_ ?_
  · exact (hd _ a (Edge.yonedaEquiv_symm_app_zero e)).trans
      (congrArg (fun t ↦ (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
        (stdSimplex.objMk₁ 1, t)) (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
  · exact (hd _ b (Edge.yonedaEquiv_symm_app_one e)).trans
      (congrArg (fun t ↦ (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
        (stdSimplex.objMk₁ 1, t)) (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))

end HomSpaceEdge

end SSet

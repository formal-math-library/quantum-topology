/-
The open unit disc, its centre as a framed point, and the diagram of vertical ribbons over a
boundary with one point.
-/
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# The unit disc and vertical ribbons over one point

The open unit disc of the plane is an open subset of an oriented surface, and its centre,
framed along the first axis, is a boundary with one point. Over a boundary of a surface with
one point the diagram of vertical ribbons has one ribbon: the vertical segment over the point,
directed as the point.

## Main definitions

* `RibbonGraphB.unitDiscOpens`: the open unit disc of the plane.
* `RibbonGraphB.SurfaceBoundary.unitDiscOne`: the centre of the open unit disc, framed along the
  first axis, with the sign `+`.

## Main results

* `RibbonGraphB.SurfaceDiagram.verticals_of_pts_eq_singleton`: the ribbons of the diagram of
  vertical ribbons over a boundary with one point.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

namespace RibbonGraphB

/-- The open unit disc of the plane. -/
def unitDiscOpens : Opens (ℝ × ℝ) :=
  ⟨{p | p.1 ^ 2 + p.2 ^ 2 < 1}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The centre of the plane lies in the open unit disc. -/
theorem zero_mem_unitDiscOpens : (0 : ℝ × ℝ) ∈ unitDiscOpens := by
  change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1
  norm_num

/-- The first coordinate vector of the plane is not zero. -/
theorem plane_one_zero_ne_zero : ((1 : ℝ), (0 : ℝ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0)

/-- The object `1` over the open unit disc: its centre, framed along the first axis, with the
sign `+` and the colour `X`. -/
def SurfaceBoundary.unitDiscOne {C : Type u} (X : C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) unitDiscOpens C :=
  SurfaceBoundary.single unitDiscOpens
    (⟨0, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    zero_mem_unitDiscOpens plane_one_zero_ne_zero X true

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M}

/-- The vertical ribbons over a boundary with one point: there is one ribbon, the vertical
segment over the point, with the direction of the point. -/
theorem SurfaceDiagram.verticals_of_pts_eq_singleton {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} {c : C} {ε : Bool} (h : X.pts = {(ξ, c, ε)}) :
    (SurfaceDiagram.verticals X).graph.ribbons = 1 ∧
      ∀ (r : Fin (SurfaceDiagram.verticals X).graph.ribbons) (s : ℝ),
        (SurfaceDiagram.verticals X).strand r s = (ξ.proj, s) ∧
          (SurfaceDiagram.verticals X).graph.dir r = ε := by
  refine ⟨?_, fun r s => ?_⟩
  · change Nat.card X.pts = 1
    rw [h, Nat.card_coe_set_eq, ncard_singleton]
  · have hr : (X.enum r).1 = (ξ, c, ε) := h.subset (X.enum r).2
    refine ⟨?_, ?_⟩
    · change (((X.enum r).1).1.proj, s) = _
      rw [hr]
    · change ((X.enum r).1).2.2 = _
      rw [hr]

end RibbonGraphB

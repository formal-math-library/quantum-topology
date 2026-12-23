/-
Edges on the circles of two surfaces along a collared isomorphism.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CircleSimplices

/-!
# Edges on the circles keep their points

An isomorphism of surfaces which keeps the collars carries the points of an edge on the circles of
a triangulation to the points with the same coordinates on the edge with the same ends in a
triangulation which cuts the circles alike.

## Main results

* `circleEdge_map`: the points.
-/

open Set Function BordismB TuraevViro AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S₂ : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}
  {T₂ : SurfaceTriangulation reversed S₂ p}
  {φ : Fin T.triangulation.numVertices → Fin T₂.triangulation.numVertices}

/-- **The points of an edge on the circles.**  They are carried to those of its image, which are
points of the circles. -/
theorem circleEdge_map (q : CollarDiffeo S S₂) (hφ : SurfaceTriangulation.IsCircleMap T T₂ φ)
    {i j : Fin T.triangulation.numVertices} (hij : T.OnCircles {i, j}) (z : stdSimplex ℝ (Fin 2))
    (hz : (stdSimplex.map ![i, j] z : Fin T.triangulation.numVertices → ℝ) ∈
      T.triangulation.complex.stdRealization)
    (hz' : (stdSimplex.map ![φ i, φ j] z : Fin T₂.triangulation.numVertices → ℝ) ∈
      T₂.triangulation.complex.stdRealization) :
    ∃ y, q (T.triangulation.toHomeomorph ⟨_, hz⟩) = T₂.triangulation.toHomeomorph ⟨_, hz'⟩ ∧
      T₂.triangulation.toHomeomorph ⟨_, hz'⟩ = S₂.outCollar (⟨0, le_rfl⟩, y) := by
  classical
  obtain ⟨y, hy⟩ := exists_isCirclePoint_of_onCircles hij
    (stdSimplex.map ![i, j] z) fun v hv => by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun l hl => absurd ?_ hv
      obtain rfl := (Finset.mem_filter.1 hl).2
      fin_cases l <;> simp
  obtain ⟨hx, he⟩ := hy
  obtain ⟨hx', he'⟩ := hφ.2 _ _ ⟨hx, he⟩
  have hmap : stdSimplex.map φ (stdSimplex.map ![i, j] z) = stdSimplex.map ![φ i, φ j] z := by
    rw [stdSimplex.map_comp_apply]
    exact congrArg (stdSimplex.map · z) (funext fun l => by fin_cases l <;> rfl)
  have hT₂ : T₂.triangulation.toHomeomorph ⟨_, hz'⟩ = S₂.outCollar (⟨0, le_rfl⟩, y) :=
    (congrArg T₂.triangulation.toHomeomorph (Subtype.ext (congrArg DFunLike.coe hmap.symm))).trans
      he'
  refine ⟨y, ?_, hT₂⟩
  rw [hT₂, he]
  obtain ⟨ε, hε, hout⟩ := q.outCollar
  exact hout _ (by simpa using hε)

end ShortProofs.TuraevViroExtended

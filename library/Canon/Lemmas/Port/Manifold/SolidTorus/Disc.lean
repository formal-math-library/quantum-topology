import Canon.Lemmas.Port.Manifold.Bicollar
import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Manifold.ConvexBody
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.Port.Manifold.ProductLine
import Canon.Lemmas.Port.Manifold.ProjectivePlane
import Canon.Lemmas.Port.Topology.SphereDegree
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Complex.Isometry

/-!
# The meridian disc of the solid torus

In any space homeomorphic to the solid torus the meridian disc is an essential surface. In the solid
torus itself, a 3-manifold, it is two-sided and incompressible.
-/

noncomputable section

open Set Metric Topology

namespace Port

/-- The solid torus is a 3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_solidTorus :
    IsTopologicalManifoldWithBoundary 3 SolidTorus := by
  have h := isTopologicalManifoldWithBoundary_closedDisc.prod_real
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Submonoid.unitSphere ℂ))
  refine ⟨inferInstance, inferInstance, fun ⟨z, w⟩ => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨e, he, heq⟩ := isLocalHomeomorph_circleExp t
  obtain ⟨c, hc⟩ := h.exists_chart (w, t)
  refine ⟨((e.prod (OpenPartialHomeomorph.refl ClosedDisc)).symm.trans
    (Homeomorph.prodComm ℝ ClosedDisc).toOpenPartialHomeomorph).trans c, ?_⟩
  have hm : Circle.exp t ∈ e.target := heq ▸ e.map_source he
  have hi : e.symm (Circle.exp t) = t := by rw [heq]; exact e.left_inv he
  simp [hm, hi, hc]

end Port

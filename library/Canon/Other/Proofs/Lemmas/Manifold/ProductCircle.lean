import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product of a manifold with a circle

The product of a manifold with boundary and the circle is a manifold with boundary, its boundary
lying over the boundary of the factor.
-/

noncomputable section

namespace Canon

open Set Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The product with the line wraps locally homeomorphically round the product with the circle. -/
theorem exists_openPartialHomeomorph_prod_real (x : M × Circle) :
    ∃ (e : OpenPartialHomeomorph (M × ℝ) (M × Circle)) (t : ℝ),
      (x.1, t) ∈ e.source ∧ e (x.1, t) = x := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.2
  obtain ⟨c, hc, hcexp⟩ := isLocalHomeomorph_circleExp t
  exact ⟨(OpenPartialHomeomorph.refl M).prod c, t, ⟨trivial, hc⟩,
    Prod.ext rfl ((congrFun hcexp t).symm.trans ht)⟩

/-- The product of a manifold with boundary and the circle is a manifold with boundary. -/
theorem IsTopologicalManifoldWithBoundary.prod_circle
    (h : IsTopologicalManifoldWithBoundary n M) :
    IsTopologicalManifoldWithBoundary (n + 1) (M × Circle) := by
  have := h.t2Space
  have := h.secondCountable
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Submonoid.unitSphere ℂ))
  refine ⟨inferInstance, inferInstance, fun x ↦ ?_⟩
  obtain ⟨e, t, he, hex⟩ := exists_openPartialHomeomorph_prod_real x
  obtain ⟨c, hc⟩ := h.prod_real.exists_chart (x.1, t)
  refine ⟨e.symm.trans c, ?_, ?_⟩
  · exact hex ▸ e.map_source he
  · show e.symm x ∈ c.source
    rwa [← hex, e.left_inv he]

/-- The boundary of the product with the circle lies over the boundary of the factor. -/
theorem IsTopologicalManifoldWithBoundary.mem_manifoldBoundary_prod_circle_iff
    (h : IsTopologicalManifoldWithBoundary n M) {x : M × Circle} :
    x ∈ manifoldBoundary (n + 1) (M × Circle) ↔ x.1 ∈ manifoldBoundary n M := by
  obtain ⟨e, t, he, hex⟩ := exists_openPartialHomeomorph_prod_real x
  rw [← hex, ← OpenPartialHomeomorph.mem_manifoldBoundary_iff e he,
    h.mem_manifoldBoundary_prod_real_iff, hex]

end Canon

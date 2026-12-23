/-
The boundary of a manifold of full dimension in Euclidean space is its frontier.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Manifolds of full dimension in space

An `n`-manifold with boundary inside `ℝⁿ` has its frontier as boundary: a point with a chart in
`ℝⁿ` is interior by invariance of domain, and an interior point has no chart at the boundary.

## Main results

* `LowDimensionalTopology.Tower.boundary_eq_preimage_frontier`.
* `LowDimensionalTopology.Tower.isTopologicalManifold_image`: images under homeomorphisms of space.
-/

open Set Topology TopManifold

namespace LowDimensionalTopology.Tower

variable {n : ℕ} [NeZero n] {M : Set (EuclideanSpace ℝ (Fin n))}

/-- **The boundary is the frontier.** -/
theorem boundary_eq_preimage_frontier (hM : IsTopologicalManifold n M) :
    boundary n M = Subtype.val ⁻¹' frontier M := by
  ext x
  refine ⟨fun hx => ⟨subset_closure x.2, fun hint => ?_⟩, fun hx => ?_⟩
  · -- an interior point has a chart in `ℝⁿ`
    let U : Set M := Subtype.val ⁻¹' interior M
    have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
    have hemb : IsOpenEmbedding fun u : U => (u.1.1 : EuclideanSpace ℝ (Fin n)) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      convert isOpen_interior (s := M) using 1
      ext y
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hy => ⟨⟨⟨y, interior_subset hy⟩, hy⟩, rfl⟩⟩
    have : Nonempty U := ⟨⟨x, hint⟩⟩
    have hxU : (⟨x, hint⟩ : U) ∈ boundary n U :=
      (mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal _).1 hx
    exact notMem_boundary_of_mem_source hemb.toOpenPartialHomeomorph (by simp) hxU
  · rcases hM.2.2 x with ⟨Φ, hxΦ⟩ | ⟨_, Φ, hxΦ, h0⟩
    · -- a chart in `ℝⁿ` makes the point interior
      have hopen : IsOpen ((fun v => (Φ.symm v).1) '' Φ.target) :=
        Brouwer.isOpen_image_of_injOn Φ.open_target
          (continuous_subtype_val.comp_continuousOn Φ.continuousOn_symm)
          fun a ha b hb h => Φ.symm.injOn ha hb (Subtype.ext h)
      refine absurd (interior_maximal ?_ hopen ⟨Φ x, Φ.map_source hxΦ, ?_⟩) hx.2
      · rintro _ ⟨v, -, rfl⟩
        exact (Φ.symm v).2
      · exact congrArg Subtype.val (Φ.left_inv hxΦ)
    · exact ⟨Φ, hxΦ, h0⟩

omit [NeZero n] in
/-- A homeomorphism of space carries manifolds to manifolds. -/
theorem isTopologicalManifold_image (hM : IsTopologicalManifold n M)
    (H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) :
    IsTopologicalManifold n (H '' M) :=
  hM.of_homeomorph (H.image M)

end LowDimensionalTopology.Tower

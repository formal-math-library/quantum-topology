import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Manifold.Irreducible
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.Port.Topology.SphereDegree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.LocalAtTarget

/-!
# The 3-torus without a ball

Removing an open ball from the 3-torus leaves a compact connected orientable 3-manifold with one
boundary sphere. It is not irreducible, and it still contains an incompressible torus.
-/

noncomputable section

open Set Metric Topology

namespace Port

/-- An open part of a manifold with boundary that contains its whole interior, and lies in an
orientable manifold, makes it orientable. -/
theorem isOrientableManifold_of_partialHomeomorph {n : ℕ} [NeZero n] {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (hM : IsTopologicalManifoldWithBoundary n M)
    (hN : IsOrientableManifold n N) (ι : OpenPartialHomeomorph M N)
    (h : manifoldInterior n M ⊆ ι.source) : IsOrientableManifold n M := by
  obtain ⟨-, A, hcov, hA⟩ := hN
  refine ⟨hM, (ι.trans ·) '' A, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he, hxe⟩ :=
      hcov _ ((OpenPartialHomeomorph.mem_manifoldInterior_iff ι (h hx)).1 hx)
    exact ⟨_, mem_image_of_mem _ he, h hx, hxe⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
    refine HasLocalClass.congr (hA e he e' he' (ι x) ⟨hx.2, hx'.2⟩) ?_
    have : ∀ᶠ z in 𝓝 (e (ι x)), e.symm z ∈ ι.target :=
      (e.symm.continuousAt (e.map_source hx.2)).preimage_mem_nhds
        (ι.open_target.mem_nhds (by rw [e.left_inv hx.2]; exact ι.map_source hx.1))
    filter_upwards [this] with z hz
    simp [ι.right_inv hz]

namespace PuncturedTorus

/-- The inversion in the unit sphere. -/
def invert (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (‖z‖ ^ 2)⁻¹ • z

end PuncturedTorus

end Port

end

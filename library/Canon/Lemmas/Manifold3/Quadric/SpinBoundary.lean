/-
The disc bundle of the quadric is a spin manifold whose spin boundary is projective space.
-/
import Canon.Lemmas.Manifold3.Quadric.Flat
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Lemmas.Manifold.ImmersedSpin
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Manifold.SpinBoundary
import Canon.Bordism.Ends
import Canon.Bordism.Empty

/-!
# The spin boundary of the disc bundle of the quadric

Let `W` be a connected bordism from the empty manifold to real projective three-space, with a
smooth, orientation preserving map `j` into the quadric `Manifold3.Quadric.Space`.  The quadric
is immersed in `ℝ⁴` by `Manifold3.Quadric.flat`, so `W` is immersed in `ℝ⁴` by `flat ∘ j`,
preserving orientation, and hence has a spin structure at every base frame
(`Manifold.nonempty_spinStructure_of_preserves_euclidean`).  Restricted along the frame map of
the outgoing end (`BordismB.exists_isBoundaryOf_outEnd`) it gives a spin structure of projective
space that is the spin boundary of the one of `W`.

## Main results

* `Manifold3.Quadric.exists_isBoundaryOf`: there are a base frame and a spin structure of
  projective space, a frame map of the outgoing end and a spin structure of `W`, such that the
  first spin structure is the boundary of the second.
-/

open Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

variable {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
  (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
  (j : W.carrier → Space)

/-- **The disc bundle is a spin manifold with spin boundary projective space.**  A connected
bordism `W` from the empty manifold to real projective three-space with a smooth map `j` to the
quadric that preserves orientation at every point has a spin structure `τ`, pulled back from
`ℝ⁴` along the immersion `flat ∘ j`, and projective space has a spin structure `σ` that is the
boundary of `τ` along the outgoing end of `W`. -/
theorem exists_isBoundaryOf [ConnectedSpace W.carrier] (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Space.orientation j w) :
    ∃ (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀)
      (F : C(Manifold.OrientedFrameBundle o, Manifold.OrientedFrameBundle W.orientation))
      (τ : Manifold.SpinStructureB W.orientation (F p₀)), σ.IsBoundaryOf W.outEnd F τ := by
  obtain ⟨F, hF⟩ := BordismB.exists_isBoundaryOf_outEnd W
  obtain ⟨p₀, -⟩ := Manifold.OrientedFrameBundle.exists_proj_eq o
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (Classical.arbitrary (SphereQuotient Quaternion.signSubgroup))
  have hg : ContMDiff (𝓡∂ 4) (𝓡 4) 1 (flat ∘ j) :=
    (contMDiff_flat.comp hj).of_le (by simp)
  have hpres : W.orientation.Preserves (Manifold.Orientation.euclidean 4) (flat ∘ j) :=
    fun w => Manifold.Orientation.PreservesAt.comp (preserves_flat (j w)) (ho w)
      ((contMDiff_flat (j w)).mdifferentiableAt (by simp))
      ((hj w).mdifferentiableAt (by simp))
  obtain ⟨τ⟩ := Manifold.nonempty_spinStructure_of_preserves_euclidean W.orientation (flat ∘ j)
    hg hpres (F p₀)
  obtain ⟨σ, hσ⟩ := hF p₀ τ
  exact ⟨p₀, σ, F, τ, hσ⟩

end Quadric

end Manifold3

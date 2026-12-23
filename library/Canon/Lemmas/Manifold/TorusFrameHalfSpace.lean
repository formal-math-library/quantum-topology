/-
The coordinate frame of the flat torus charted over the half-space.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Manifold.Orientation.ModelChange

/-!
# The flat torus over the half-space, with its coordinate frame

Manifolds with boundary are charted over the half-space, and so are the closed manifolds among
them.  This file puts the flat torus `ℝᵈ / ℤᵈ` with its coordinate frame in that form: the
manifold is `Manifold.OverHalfSpace d (Manifold.FlatTorus d)`, the identity map is a
diffeomorphism from the flat torus, and the frame and the orientation are carried along it.

* `Manifold.FlatTorus.orientation_torusFrame`: the coordinate frame of the flat torus is
  positive for the standard orientation.
* `Manifold.FlatTorus.halfSpaceFrame d`: the coordinate frame of the flat torus charted over the
  half-space; `Manifold.FlatTorus.isLocalFrameOn_halfSpaceFrame`: it is a smooth frame, and
  `Manifold.FlatTorus.orientation_halfSpaceFrame`: it is positive for the orientation that
  corresponds to the standard one.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The coordinate frame of the flat torus is positive for the standard orientation: at every
point its basis, in the order of the coordinates, has the orientation of the torus. -/
theorem orientation_torusFrame (d : ℕ) (q : FlatTorus d) :
    ((isLocalFrameOn_torusFrame.toBasisAt (mem_univ q)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)).orientation =
      (orientation d).toFun q := by
  have h0 : ∀ i, (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i =
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := fun i => by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hb : (isLocalFrameOn_torusFrame (d := d)).toBasisAt (mem_univ q) =
      (show Basis (Fin d) ℝ (TangentSpace (𝓡 d) q) from
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) :=
    Basis.eq_of_apply_eq fun i =>
      (IsLocalFrameOn.toBasisAt_coe isLocalFrameOn_torusFrame (mem_univ q) i).trans (h0 i).symm
  rw [hb]
  exact Basis.orientation_reindex (R := ℝ) (M := EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _

variable (d : ℕ) [NeZero d]

/-- The coordinate frame of the flat torus charted over the half-space: the image of the frame
of the coordinate vector fields under the identity map, which is a diffeomorphism from the flat
torus. -/
def halfSpaceFrame : Fin d → (x : OverHalfSpace d (FlatTorus d)) → TangentSpace (𝓡∂ d) x :=
  pushFrame (OverHalfSpace.diffeomorph d (FlatTorus d) ∞) torusFrame

/-- The coordinate vector fields form a smooth frame of the flat torus charted over the
half-space. -/
theorem isLocalFrameOn_halfSpaceFrame :
    IsLocalFrameOn (𝓡∂ d) (EuclideanSpace ℝ (Fin d)) ∞ (halfSpaceFrame d) univ :=
  isLocalFrameOn_pushFrame _ isLocalFrameOn_torusFrame

/-- The coordinate frame of the flat torus charted over the half-space is positive for the
orientation that corresponds to the standard orientation of the flat torus. -/
theorem orientation_halfSpaceFrame (x : OverHalfSpace d (FlatTorus d)) :
    (((isLocalFrameOn_halfSpaceFrame d).toBasisAt (mem_univ x)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)).orientation =
      (OverHalfSpace.orientation d (orientation d)).toFun x :=
  orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (OverHalfSpace.diffeomorph d (FlatTorus d) ∞) (ModelChange.preserves_equiv _ _ _)
    isLocalFrameOn_torusFrame (isLocalFrameOn_halfSpaceFrame d) (orientation_torusFrame d) x

end FlatTorus

end Manifold

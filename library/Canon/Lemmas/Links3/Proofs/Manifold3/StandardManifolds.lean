import Canon.Manifold3.Models.Standard
import Canon.Models.Published2.ClosedBall.Orientation
import Canon.Published3.Manifold3.CircleProducts
import Canon.Published3.Manifold3.SolidTorus

/-!
# The solid torus, the 3-torus and `S¹ × S²`

`Manifold3.SolidTorus` and `Published3.SolidTorus` are both the product of the circle and the closed
disc, charted over the half-space.  The charts of the disc differ, but the smooth structure is the
same, so the identity is a diffeomorphism; it keeps the core circle, the meridian disc and the
standard orientation.

The closed manifolds `Manifold3.ThreeTorus` and `Manifold3.CircleSphere` are charted over the
half-space, the official standard orientations are those of the products `S¹ × S¹ × S¹` and
`S¹ × S²`.  Under the identity they correspond.
-/

noncomputable section

open scoped Manifold ContDiff
open Manifold Published.Links.ClosedBallOrientation

namespace Published3.Links.StandardManifolds

/-- The identity of the product of the circle and the closed disc. -/
def circleProdBall : (Circle × Manifold.ClosedBall 2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 2), (𝓡 1).prod (𝓡∂ 2)⟯
    (Circle × Published2.ClosedBall 2) :=
  prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞) (diffeomorph 2)

/-- The identity of the solid torus, as a diffeomorphism between the two versions. -/
def solidTorus : Manifold3.SolidTorus ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Published3.SolidTorus :=
  Manifold3.SolidTorus.ofProd.symm.trans (circleProdBall.trans
    (EuclideanProdOverHalfSpace.diffeomorph solidTorusCoordinates solidTorusCoordinates_inr_zero _
      ∞))

/-- **The solid tori** are diffeomorphic by the map that keeps both coordinates. -/
theorem exists_diffeomorph_solidTorus :
    ∃ e : Manifold3.SolidTorus ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Published3.SolidTorus,
      ∀ (w : Circle) (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1),
        e (Manifold3.SolidTorus.mk w (Manifold.ClosedBall.mk v hv)) =
          SolidTorus.mk w (Published2.ClosedBall.mk v hv) :=
  ⟨solidTorus, fun _ _ _ => rfl⟩

/-- **The core circles** of the two solid tori agree. -/
theorem solidTorus_core (w : Circle) :
    solidTorus (Manifold3.SolidTorus.core w) = SolidTorus.core w :=
  rfl

/-- **The meridian disc** of the first solid torus is that of the second over `1`. -/
theorem solidTorus_meridianDisc (x : Manifold.ClosedBall 2) :
    solidTorus (Manifold3.SolidTorus.meridianDisc x) =
      SolidTorus.meridianDisc 1 (diffeomorph 2 x) :=
  rfl

/-- **The standard orientations** of the two solid tori agree. -/
theorem preserves_solidTorus :
    Manifold3.SolidTorus.orientation.Preserves SolidTorus.orientation solidTorus := by
  have h1 : (Surface.circleOrientation.prod (Manifold.ClosedBall.orientation 2)).Preserves
      (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2)) circleProdBall :=
    Orientation.Preserves.prodMap (Orientation.preserves_diffeomorph_refl _)
      (preserves_diffeomorph 2) ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
      ((diffeomorph 2).mdifferentiable (by simp))
  have h2 : (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2)).Preserves
      SolidTorus.orientation (EuclideanProdOverHalfSpace.diffeomorph solidTorusCoordinates
        solidTorusCoordinates_inr_zero (Circle × Published2.ClosedBall 2) ∞) :=
    ModelChange.preserves_equiv _ _ _
  exact Manifold3.SolidTorus.preserves_ofProd.diffeomorph_symm.diffeomorph_trans
    (h1.diffeomorph_trans h2)

/-- **The standard orientations of the 3-torus** agree: an orientation of `S¹ × S¹ × S¹` is the
official one exactly when the identity carries it to that of the 3-torus over the half-space. -/
theorem preserves_threeTorus_iff
    (o : Manifold.Orientation ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (Circle × Circle × Circle)) :
    o.Preserves Manifold3.ThreeTorus.orientation Manifold3.ThreeTorus.ofProd ↔
      o = threeTorusOrientation :=
  ⟨fun h => h.eq_left Manifold3.ThreeTorus.preserves_ofProd,
    fun h => h ▸ Manifold3.ThreeTorus.preserves_ofProd⟩

/-- **The standard orientations of** `S¹ × S²` agree: an orientation of the product is the official
one exactly when the identity carries it to that of the product over the half-space. -/
theorem preserves_circleSphere_iff (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
    (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    o.Preserves Manifold3.CircleSphere.orientation Manifold3.CircleSphere.ofProd ↔
      o = circleSphereOrientation :=
  ⟨fun h => h.eq_left Manifold3.CircleSphere.preserves_ofProd,
    fun h => h ▸ Manifold3.CircleSphere.preserves_ofProd⟩

end Published3.Links.StandardManifolds

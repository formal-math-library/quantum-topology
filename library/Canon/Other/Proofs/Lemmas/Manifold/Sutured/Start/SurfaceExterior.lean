import Canon.Other.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# The exterior of a knot with a Seifert surface as a sheet

A tube about a knot is adapted to a Seifert surface when it meets the surface in the rays of one
direction. Its exterior is a piece without sutures whose whole edge is `R₊`, and the surface is a
sheet of it, cut out by a map to the circle which is the meridian angle near the tube.

## Main definitions

* `Canon.Sutured.IsSurfaceExterior`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {K : Knot}

/-- The tube `τ` is Seifert framed and adapted to the surface `F`, `E` is its exterior with the
whole edge in `R₊` and `φ` is the meridian sheet of `F` on it. -/
structure IsSurfaceExterior (F : SeifertSurface K.1)
    (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (E : Piece SphereThree)
    (φ : SphereThree → ℂ) : Prop where
  isOpenEmbedding : IsOpenEmbedding τ
  contMDiff : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ
  isSeifertFramedTube :
    IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage (toSphereThree ∘ τ)
  mem_carrier_iff : ∀ z w, τ (z, w) ∈ F.carrier ↔ w.im = 0 ∧ 0 ≤ w.re
  side_eq : E.side = ((toSphereThree ∘ τ) '' (univ ×ˢ ball 0 1))ᶜ
  height_tube : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E.height (toSphereThree (τ (z, w))) = ‖w‖ ^ 2 - 1
  one_le_height : ∀ x ∉ (toSphereThree ∘ τ) '' (univ ×ˢ ball 0 2), 1 ≤ E.height x
  sign_eq : ∀ x, E.sign x = 2
  filled_eq : E.filled = ∅
  isSheet : E.IsSheet φ
  angle_tube : ∀ z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
    φ (toSphereThree (τ (z, w))) = w / (‖w‖ : ℂ)
  sheet_eq : E.sheet φ = toSphereThree '' (F.carrier \ τ '' (univ ×ˢ ball 0 1))

end Canon.Sutured

end

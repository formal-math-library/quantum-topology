/-
Ribbon diagrams over a surface with vectors in their bands.
-/
import Canon.Bridge.Proofs.CGP.Graph.Realisation
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Drawn

/-!
# Vectors in the bands of a ribbon diagram over a surface

The ribbons of a `RibbonGraphB.SurfaceDiagram` carry normals of their bands and its coupons have
their ribbons attached at any places, in any directions. A `Canon.SkeinDiagram` has vectors in the
bands and coupons with ribbons attached at equidistant places, perpendicularly to the bases. The
first becomes the second when the squares of the coupons are parametrised anew along their
horizontal lines and vectors in the bands are chosen.

## Main definitions

* `Links5.SurfaceSkein.IsBanded`: such changes of parameters and vectors for a diagram.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject)
open RibbonGraphB (SurfaceDiagram IsOrientedAtlas det3 legSign level outward portAt shear
  spaceDeriv)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}

/-- The functions `g` and the vectors `w` turn the diagram `S`, given by normals, into one given by
vectors in its bands. The functions `g` change the parameters of the squares along their horizontal
lines so that the ribbons are attached at equidistant places, perpendicularly to the bases. The
vectors `w` along the ribbons form positive frames with the directions of the ribbons and the
normals; at the coupons they run along the bases, and near the free ends they are the framing
vectors of the points of `X` and `Y`. -/
structure IsBanded (S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y))
    (g : Fin S.graph.coupons → ℝ × ℝ → ℝ) (w : Fin S.graph.ribbons → ℝ → (ℝ × ℝ) × ℝ) : Prop where
  shift (c : Fin S.graph.coupons) : IsSideShift (g c)
  smooth (r : Fin S.graph.ribbons) : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ fun s =>
    (⟨S.strand r s, w r s⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))
  periodic (r : Fin S.graph.ribbons) (hr : S.graph.annular r = true) : Periodic (w r) 1
  det3_pos (r : Fin S.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < det3 (outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1) (triple (w r s))
      (S.framing r s)
  leg_base (ℓ : S.graph.Leg) : S.strand (S.graph.legEnd ℓ).1 (level (S.graph.legEnd ℓ).2) =
    S.plaque ℓ.coupon (shear (g ℓ.coupon) (portAt ℓ))
  leg_velocity (ℓ : S.graph.Leg) : ∃ a : ℝ, 0 < a ∧ outward (S.graph.dir (S.graph.legEnd ℓ).1) •
      spaceDeriv (S.strand (S.graph.legEnd ℓ).1) (level (S.graph.legEnd ℓ).2) 1 =
    (legSign S.graph ℓ * a) •
      spaceDeriv (fun q => S.plaque ℓ.coupon (shear (g ℓ.coupon) q)) (portAt ℓ) (0, 1)
  leg_band (ℓ : S.graph.Leg) : ∃ a : ℝ, 0 < a ∧
    triple (w (S.graph.legEnd ℓ).1 (level (S.graph.legEnd ℓ).2)) = (-(legSign S.graph ℓ * a)) •
      spaceDeriv (fun q => S.plaque ℓ.coupon (shear (g ℓ.coupon) q)) (portAt ℓ) (1, 0)
  bottom (b : Fin S.graph.ribbons × Bool) (hb : S.graph.IsFree b) (i : Fin X.size)
    (hi : S.strand b.1 (level b.2) = ((X.point i).proj, 0)) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), w b.1 s = ((X.point i).2, 0)
  top (b : Fin S.graph.ribbons × Bool) (hb : S.graph.IsFree b) (i : Fin Y.size)
    (hi : S.strand b.1 (level b.2) = ((Y.point i).proj, 1)) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), w b.1 s = ((Y.point i).2, 0)

end Links5.SurfaceSkein

end

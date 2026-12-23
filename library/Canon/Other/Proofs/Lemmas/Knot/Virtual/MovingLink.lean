import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Atlas
import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Skein.Thickening

/-!
# Moving links in a thickened surface

The thickened surface is an oriented interval bundle, so it has coordinates adapted to its
projection. A link standing still is a moving link, and a moving link is a link at each time of
its interval, with a regular projection at the times of general position.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A thickened surface has a fibre atlas over the surface, positive for the orientation of the
surface followed by the upward direction. -/
theorem nonempty_fibreAtlas_thickenedSurface (S : ClosedOrientedManifold 2)
    (hM : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3) :
    Nonempty (FibreAtlas (𝓡 2) thickenedModel hM (Skein.thickeningOrientation S.orientation)
      (Prod.fst : ThickenedSurface S → S.carrier)) :=
  exists_fibreAtlas finrank_euclideanSpace_fin hM _
    (isIntervalBundleWithZeroSection_prod (𝓡 2) S.carrier)

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {hM : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3}
  {A : FibreAtlas (𝓡 2) thickenedModel hM (Skein.thickeningOrientation S.orientation)
    (Prod.fst : ThickenedSurface S → S.carrier)}

variable (A) in
/-- A link in a thickened surface as a moving link at rest. -/
def restingFamily (L : SurfaceLink S) : SurfaceFamily A where
  numComponents := L.numComponents
  curve i z := L.curve i z.2
  contMDiff i := (L.isFamily.smooth i).comp contDiff_snd.contMDiff
  periodic i _ t := L.isFamily.periodic i t
  isInteriorPoint _ _ _ _ := BoundarylessManifold.isInteriorPoint
  injective _ _ i j s t h := L.isFamily.eq_imp i j s t h
  immersed _ _ i t := L.isFamily.velocity_ne_zero i t

end SurfaceLink

namespace SurfaceFamily

variable {S : ClosedOrientedManifold 2} {hM : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3}
  {A : FibreAtlas (𝓡 2) thickenedModel hM (Skein.thickeningOrientation S.orientation)
    (Prod.fst : ThickenedSurface S → S.carrier)}
  (G : SurfaceFamily A) {τ : ℝ}

/-- The components at a time of the interval form a link. -/
lemma isSurfaceLinkFamily (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsSurfaceLinkFamily fun i t => G.curve i (τ, t) :=
  ⟨fun i => (G.contMDiff i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
    fun i t => G.periodic i τ t, fun i t => G.immersed τ hτ i t,
    fun i j s t h => G.injective τ hτ i j s t h⟩

/-- The link in the thickened surface at a time of the interval. -/
def linkAt (hτ : τ ∈ Icc (0 : ℝ) 1) : SurfaceLink S :=
  ⟨G.numComponents, fun i t => G.curve i (τ, t), G.isSurfaceLinkFamily hτ⟩

/-- At a time of general position the link has a regular projection. -/
lemma IsGenericAt.isGeneric_linkAt {G : SurfaceFamily A} (hg : G.IsGenericAt τ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (G.linkAt hτ).IsGeneric := by
  have hmeet : ∀ p q : Fin G.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → G.shadow p.1 (τ, p.2) = G.shadow q.1 (τ, q.2) → G.IsMeeting τ p q :=
    fun p q hp hq hne h =>
      ⟨h, fun hs => hne ((G.linkAt hτ).eq_of_sameParam_of_mem hp hq hs)⟩
  refine ⟨fun i t => hg.immersed (i, t), fun p q r hp hq hr hpq hpr => ?_,
    fun p q hp hq hne h => hg.transverse p q (hmeet p q hp hq hne h)⟩
  by_contra! hne
  exact hne.2.2 ((G.linkAt hτ).eq_of_sameParam_of_mem hq hr
    (hg.noTriple p q r (hmeet p q hp hq hne.1 hpq) (hmeet p r hp hr hne.2.1 hpr)))

end SurfaceFamily

end Canon

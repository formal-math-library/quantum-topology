import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Skein.FramedLink

/-!
# Framed links of space as banded links of the three-sphere

A framed link in `ℝ³`, with its framing vectors, is a banded link of `ℝ³` in the sense of links in
manifolds, and inverse stereographic projection carries it into the three-sphere.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A link of space with a framing of each component satisfies the conditions on banded links. -/
theorem SpatialFramedLink.isFramedLinkBand (F : SpatialFramedLink) :
    IsFramedLinkBand (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      fun i t => (⟨F.curve i t, F.framing i t⟩ : TangentBundle (𝓡 3) _) := by
  refine ⟨fun i => ?_, fun i t => ?_, fun i j s t h => F.eq_imp i j s t h, fun i t => ?_⟩
  · exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 ((F.smooth i).prodMk (F.isFraming i).smooth) :
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
          fun t => (F.curve i t, F.framing i t))
  · show (⟨F.curve i (t + 1), F.framing i (t + 1)⟩ : TangentBundle (𝓡 3) _) =
      ⟨F.curve i t, F.framing i t⟩
    rw [F.periodic i t, (F.isFraming i).periodic t]
  · have hv : curveVelocity (𝓡 3) (F.curve i) t = deriv (F.curve i) t := by
      simp [curveVelocity, mfderiv_eq_fderiv]; rfl
    rw [LinearIndependent.pair_iff' (by rw [hv]; exact F.deriv_ne_zero i t)]
    intro c hc
    exact (F.isFraming i).ne_smul_deriv t c (by rw [← hv]; exact hc.symm)

/-- The banded link of the three-sphere that a framed link of space gives. -/
def SpatialFramedLink.sphereBand (F : SpatialFramedLink) : FramedLink (𝓡 3) SphereThree :=
  ({ numComponents := F.numComponents
     band := fun i t => ⟨F.curve i t, F.framing i t⟩
     isFramedLinkBand := F.isFramedLinkBand } : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).map
    contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective

end Canon

end

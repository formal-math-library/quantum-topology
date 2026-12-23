import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Skein.FramedLink

/-!
# Framed links in space as framed links in manifolds

A framed link in `ℝ³` is a framed link in the manifold `ℝ³`; inverse stereographic projection
carries it to a framed link in the three-sphere.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

/-- A framed link in `ℝ³`, read as a framed link in the manifold `ℝ³`.
-/
def toFramedLink (F : SpatialFramedLink) :
    FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := F.numComponents
  band i t := ⟨F.curve i t, F.framing i t⟩
  isFramedLinkBand :=
    { smooth := fun i => by
        have h : ContMDiff 𝓘(ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun t => (F.curve i t, F.framing i t) :=
          (F.smooth i).contMDiff.prodMk (F.isFraming i).smooth.contMDiff
        rw [chartedSpaceSelf_prod] at h
        exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)).comp h
      periodic := fun i t => by
        exact congrArg₂ (fun (a : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3)) =>
          (⟨a, b⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
          (F.periodic i t) ((F.isFraming i).periodic t)
      injective := fun i j s t hst => F.eq_imp i j s t hst
      independent := fun i t => by
        have hv : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F.curve i) t =
            deriv (F.curve i) t := by
          rw [curveVelocity, mfderiv_eq_fderiv]; rfl
        show LinearIndependent ℝ
          ![curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F.curve i) t, F.framing i t]
        rw [hv]
        have h : LinearIndependent ℝ ![deriv (F.curve i) t, F.framing i t] :=
          (LinearIndependent.pair_iff' (F.deriv_ne_zero i t)).2
            fun a h => (F.isFraming i).ne_smul_deriv t a h.symm
        exact h }

/-- A framed link in `ℝ³`, read as a framed link in the three-sphere by inverse stereographic
projection, whose differential carries the framing.

-/
def toSphereLink (F : SpatialFramedLink) : FramedLink (𝓡 3) SphereThree :=
  F.toFramedLink.map contMDiff_toSphereThree toSphereThree_injective
    mfderiv_toSphereThree_injective

end Canon.SpatialFramedLink

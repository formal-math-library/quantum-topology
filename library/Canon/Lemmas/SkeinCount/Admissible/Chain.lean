/-
Radial four-chains as admissible branes.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.AdmissibleBrane
import Canon.Lemmas.SkeinCount.ChainBrane

/-!
# Radial four-chains as admissible branes

A four-chain in the sense of `SkeinCount.FourChain` does not come back to its Lagrangian.  With the
empty two-chain it is an admissible brane.

## Main definition

* `SkeinCount.FourChain.admissibleBrane`: the admissible brane.

## Main results

* `SkeinCount.FourChain.isTransverse_admissibleBrane_iff`: transversality to the chain and to the
  admissible brane.
* `SkeinCount.FourChain.linkingNumber_admissibleBrane`: the linking numbers with them.
-/

open Set SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.FourChain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m}
  (C : FourChain J i o v) (hJ : σ.IsTamed J)
  (hσ : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w])
  (hi : σ.IsLagrangianEmbedding (𝓡 3) i)

/-- **The admissible brane of a radial four-chain**, with the empty two-chain. -/
def admissibleBrane : AdmissibleBrane J i o v where
  form := σ
  isTamed := hJ
  brane := (C.brane hJ hσ hi).toBraneFamily
  map_eq := rfl
  orientation_eq := rfl
  vectorField_eq := rfl
  isCompatible := ⟨hJ, C.startsAlongRays⟩
  film := (C.brane hJ hσ hi).film

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {u : S → X}
  (hu : ∀ p ∈ (𝓡∂ 2).boundary S,
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))

include hu

/-- **Transversality** to the admissible brane is transversality to the chain, for curves that are
holomorphic along their boundary. -/
theorem isTransverse_admissibleBrane_iff :
    (C.admissibleBrane hJ hσ hi).IsTransverse u ↔ C.IsTransverse u := by
  constructor
  · rintro ⟨hs, h⟩
    exact (C.isTransverse_brane_iff hJ hσ hi (u := nodalMap u hs) hu).1 h
  · intro h
    exact ⟨h.contMDiff, (C.isTransverse_brane_iff hJ hσ hi (u := nodalMap u h.contMDiff) hu).2 h⟩

/-- **The linking number** with the admissible brane is that with the chain, for transverse curves
that are holomorphic along their boundary. -/
theorem linkingNumber_admissibleBrane (hJ' : IsAlmostComplexStructure J) (h : C.IsTransverse u) :
    (C.admissibleBrane hJ hσ hi).linkingNumber hJ' u = C.linkingNumber hJ' u :=
  (dif_pos h.contMDiff).trans
    (C.degree_linkingNumber_brane hJ hσ hi (u := nodalMap u h.contMDiff) hu h)

end SkeinCount.FourChain

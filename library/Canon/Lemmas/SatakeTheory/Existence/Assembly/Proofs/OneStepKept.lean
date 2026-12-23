import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ChainsPush
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.KernelEdges
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.StepInputs

/-!
# Operators with one Hecke input and a kernel

Tensoring with a kernel keeps universal arrows over the operators where the kernel is universal.
When such an operator has at most one Hecke input and separate labels in its output, the arrows are
still universal after push-forward to the local Hecke spaces.

## Main results

* `SatakeTheory.keepsTransports_kernelTensor`: universal arrows tensored with the kernel.
* `SatakeTheory.keepsAt_pushforward_of_hasOneStep`: their push-forward.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  (hf : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian f
    ((nerveHoFunctor K).map f))

include hH hf

/-- **Tensoring with a kernel keeps universal arrows** where the kernel is universal. -/
theorem keepsTransports_kernelTensor :
    KeepsTransports (spaceSheaves.proj (spectralSpace X W)) (middleSheaves.proj k H _)
      (kernelTensor (spectralSpace X W) H τ K hK) f := by
  have := quasicategory_middleSheaves (X := X) hH W
  intro e he hec
  refine isCoCartesianEdge_kernelTensor hH W τ K hK hec ?_
  rw [he]
  exact SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian
    (isCoCartesianFibration_middleSheaves (X := X) hH W) ((nerve.edgeMk f).map K) f (he := hf)

variable {G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X}
  (hG : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
    (middleSheaves.fromChains k H (spectralSpace X W)) G)
  (hW : W.IsPerfectArtinStack) (hP : PreservesFiniteProductsOfPoints W.obj)
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  (h : ∀ D : Prestack k, IsFullyFaithfulPullback hq (Prestack.prod.snd W D))

include hG hW hP h

/-- **Operators with one Hecke input are kept** by tensoring with the kernel and pushing forward. -/
theorem keepsAt_pushforward_of_hasOneStep (hs : HasOneStep f) {c : Fin Z.index.card}
    (hZ : IsSeparateAt Z c) (x) :
    KeepsAt (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) f x := by
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hT : mapHo (kernelTensor (spectralSpace X W) H τ K hK) ⋙
      indexFunctor (middleSheaves.proj k H (spectralSpace X W)) =
        indexFunctor (spaceSheaves.proj (spectralSpace X W)) :=
    (mapHo_comp_indexFunctor _ _).trans
      (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ K hK))
  have hp : IsCoCartesianFibration (spaceSheaves.proj (spectralSpace X W)) :=
    isCoCartesianFibration_spectralSheaves X W
  obtain ⟨σ, hσ⟩ := hG.exists_counit
  rw [mapHo_comp]
  let σ' : (mapHo (kernelTensor (spectralSpace X W) H τ K hK) ⋙ mapHo G) ⋙ fromChainsHo k H X W ⟶
      mapHo (kernelTensor (spectralSpace X W) H τ K hK) :=
    { app := fun x => σ.app ((mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj x)
      naturality := fun _ _ f => σ.naturality _ }
  intro y φ hφ
  refine KeepsAt.of_transportsFinal (fromChainsHo_comp W)
    (fun _ _ f a => keepsAt_fromChainsHo hH W f a)
    (hasLifts_indexFunctor (isCoCartesianFibration_localHeckeSheaves hH)) ?_ σ' (fun x => ?_)
    (hasLifts_indexFunctor hp)
    (transportsFinal_fromChains (leftFibrations_chains hH).1 hH W hP hW h hs hZ)
    (IsHomLift.domain_eq (indexFunctor (spaceSheaves.proj (spectralSpace X W))) f φ)
    ((keepsTransports_kernelTensor hH τ K hK hf).keepsAt hp (kernelTensor_proj _ _ _ _ _) x) φ hφ
  · rw [Functor.assoc, mapHo_comp_indexFunctor, hG.comp_proj, hT]
  · rw [← hT]
    exact hσ _

end SatakeTheory

end

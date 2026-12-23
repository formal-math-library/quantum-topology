import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.Proofs.KeptJoins
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelScalars
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SpectralFunctor
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.TupleIdentity

/-!
# The map from spectral sheaves to crystals of a monoidal functor

Let `S` be a linear symmetric monoidal functor from the representations of a connected reductive
group, with classifying stack `W`, to half-twisted crystals on the local Hecke spaces, with rigid
joins.  Tensoring with the kernel of `S` and pushing forward to the local Hecke spaces gives a map
from the sheaves on the spectral space of `W` that keeps the operations, colimits and crystals on
tuples, and takes the sheaf of a representation over one label to the value of `S`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.exists_spectralMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj} [RightRigidCategory (FDComod.{u, u} k A)]
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  [PreservesFiniteCoproducts S.toFiber] [PreservesFiniteCoproducts r.toFiber]

/-- **The map from spectral sheaves to crystals** of a monoidal functor. -/
theorem exists_spectralMap (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A)
    (hη : IsClassifyingStack k A η)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))
    (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
      IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
    (hSe : S.IsExchanged) (hre : r.IsExchanged)
    (hSl : ∀ V (c : k), S.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (hrl : ∀ V (c : k), r.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (h𝒬 : ∀ V, halfTwisted k H X (S.toFunctor.obj V))
    (hR : OneLabelFunctor.HasRigidJoins.{u} S (localStrata hL hH hq).realisation
      (halfTwisted k H X)) :
    ∃ (Φ : spaceSheaves (spectralSpace X W) ⟶ localHeckeSheaves k H X)
      (hΦ : Φ ≫ sheafFamily.proj _ _ = spaceSheaves.proj (spectralSpace X W)),
      (∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z),
        KeepsTransports (spaceSheaves.proj (spectralSpace X W)) (sheafFamily.proj _ _) Φ f) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s)) ∧
      (∀ V, ∃ i : S.toFunctor.obj V ≅ (mapHo Φ).obj (r.toFunctor.obj V),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) ∧
      AreNaturallyEquivalentOver (sheafFamily.proj _ _)
        ((tupleSheaves X).ι ≫ sheafFamily.pullback (spectralSpace X W).hom rfl rfl ≫ Φ)
        (automorphicPullback H X) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨τ, hτ⟩ := PointwiseTensor.exists_isUnital hp (UnitPower.section_comp_proj k)
    fun e => UnitPower.isCoCartesianEdge_section e
  have hq' := isCoCartesianFibration_middleSheaves (X := X) hH W
  have := hq'.1
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    (isCoCartesianFibration_spectralSheaves X W).1
  have hW : W.IsPerfectArtinStack :=
    have : Algebra.Smooth k A := hA.1
    isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨K, κ, 𝒩, hK, hκ, hs, h𝒩⟩ := exists_kernelSection hL hH hq hq' hη.2.1.2.1 τ hA hη hr hSe
    hre (fun a c => kernelFunctor_map_smul hH W τ hSl hrl a.out c) h𝒬 hR
  obtain ⟨G, hG, hGk, hGc⟩ := exists_pushforward_fromChains (X := X) hH hW
  obtain ⟨hk, hv⟩ := keepsTransports_pushforward hH hA hη τ K hK h𝒩.isStronglyCocartesian hG hr hκ
    hs hGk hGc fun adj _ hd hc _ hx =>
      keepsAt_joinLabels_kernelTensor hH hA hη adj τ hK hd hc h𝒩.isStronglyCocartesian hG hx
  have hΦ : (kernelTensor (spectralSpace X W) H τ K hK ≫ G) ≫ sheafFamily.proj _ _ =
      spaceSheaves.proj (spectralSpace X W) := (Category.assoc _ _ _).trans
    ((congrArg _ hG.comp_proj).trans (kernelTensor_proj _ H τ K hK))
  refine ⟨_, hΦ, hk, fun s => ?_, hv, ?_⟩
  · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
    exact preservesSmallColimits_fibreMap_comp (kernelTensor_proj _ H τ K hK) hG.comp_proj hΦ
      (preservesSmallColimits_fibreMap_kernelTensor τ K hK (leftFibrations_middleSpace W hL) Y)
      (hGc _)
  · have := areNaturallyEquivalentOver_automorphicPullback hH
      (isFullyFaithfulPullback_prodSnd (hq := hp) hA hη) hG (areNaturallyEquivalentOver_kernelTensor
        hH hK h𝒩.isStronglyCocartesian_joinLabels hτ)
    simpa using this

end SatakeTheory

end

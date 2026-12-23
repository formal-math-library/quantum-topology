import Canon.Lemmas.SatakeTheory.Existence.FinalTuples
import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.RightAdjointOver
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColourPush

/-!
# Push-forward to the local Hecke spaces

Let `W` be a perfect stack, as the classifying stack of a reductive group.  Pullback of sheaves from
the local Hecke spaces to the middle spaces has a right adjoint over the operators.  It keeps the
members of tuples, and over every tuple it preserves small colimits.

## Main results

* `SatakeTheory.exists_pushforward_fromChains`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory ClassicalLanglands FactorisationOperad
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k}

include hH in
/-- Pullback of crystals to the middle spaces preserves small colimits over every tuple. -/
theorem preservesSmallColimits_fibreMap_fromChains (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
      (middleSheaves.fromChains_proj k H _) s) :=
  @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _
    (isCoCartesianFibration_localHeckeSheaves hH).1 (isCoCartesianFibration_middleSheaves hH W).1
      _ _ (pullback.lift_snd _ _ _) s

include hH in
/-- **Push-forward to the local Hecke spaces** from the middle spaces. -/
theorem exists_pushforward_fromChains (hW : W.IsPerfectArtinStack) :
    ∃ (G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X)
      (hG : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
        (middleSheaves.fromChains k H (spectralSpace X W)) G),
      (∀ S b, KeepsTransports (middleSheaves.proj k H (spectralSpace X W)) (sheafFamily.proj _ _) G
        (positionMap S b)) ∧
      ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap G hG.comp_proj s) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hM := isCoCartesianFibration_middleSheaves (X := X) hH W
  have := hA.1
  have := hM.1
  have := quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  have := quasicategory_of_innerFibration (middleSheaves.proj k H (spectralSpace X W))
  have hQ := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  have hQ' := quasicategory_fibre (middleSheaves.proj k H (spectralSpace X W))
  have hF := middleSheaves.fromChains_proj k H (spectralSpace X W)
  have hFc := fun e he => isCoCartesianEdge_fromChains_app (X := X) hH W (e := e) he
  have hfin := exists_isFinalFrom_fromChains (H := H) hL hW
  obtain ⟨G, hG⟩ := exists_isRightAdjointOver hF hA hM hFc
    (fun s _ => hasColimitsOfShape_of_isCocomplete
      (isCocomplete_fibre_sheafFamily (leftFibrations_localPoints hL) s) inferInstance)
    (fun s _ => (preservesSmallColimits_iff _).1
      (preservesSmallColimits_fibreMap_fromChains hH s) _ inferInstance) hfin
  obtain ⟨σ, hσ⟩ := hG.exists_counit
  have hk : ∀ S b, KeepsTransports (middleSheaves.proj k H (spectralSpace X W))
      (sheafFamily.proj _ _) G (positionMap S b) := fun S b => .of_keepsAt hA fun y =>
    keepsAt_positionMap_of_final (hasTuples_localHeckeSheaves hH) (hasTuples_middleSheaves hH W)
      (mapHomotopyCategory_comp_indexFunctor _ _)
      (fun _ _ _ a => KeepsTransports.keepsAt hA hF (fun e _ => hFc e) a)
      ((mapHomotopyCategory_comp_indexFunctor _ _).trans
        (congrArg (fun r => indexFunctor r) hG.comp_proj))
      (Functor.id_comp _) σ hσ (hasLifts_indexFunctor hM) (fun _ _ _ h => h)
      (fun b z ρ hρ => by
        have h := hfin z
        rwa [IsHomLift.codomain_eq (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
          (positionMap S b) ρ] at h) b
  refine ⟨G, hG, hk, (hasSheafTuples_middleSheaves hH W).preservesSmallColimits_fibreMap
    (hasSheafTuples_localHeckeSheaves hH) hG.comp_proj hk fun d => ?_⟩
  obtain ⟨h₁, h₂, R, adj, hR⟩ := exists_cocontinuous_adjunction_fromChains (H := H) hL hW
    (Y := single d) (inferInstanceAs (Subsingleton (Fin 1))) (0 : Fin 1)
  exact (@FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent _ _ h₁ _ _
    (hG.areNaturallyEquivalent_fibreMap hF _ (hM := h₁) (hN := h₂) adj)).2 hR

end SatakeTheory

import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValue
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ChainEmbedding
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterFields
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedCrystals
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes

/-!
# Universal values on the local Hecke spaces along an isogeny

Pullback of crystals on the local Hecke spaces along an isogeny of reductive groups keeps an edge
with universal values if the product of its start vanishes at the chains of the second group whose
image lifts to the first group while they do not.

## Main results

* `MainEquivalence.pushHom_induction`: pushes to outputs are maps to output parts.
* `MainEquivalence.isUniversalLocalEdge_localHeckePullback`: kept edges.
* `MainEquivalence.isUniversalLocalEdge_localHeckePullback_of_pointsOff`: kept edges from vanishing.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet Simplicial Opposite Limits InfinityCat
  MonoidalCategory CartesianMonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory.MainEquivalence (isogenyHom)

noncomputable section

namespace MainEquivalence

/-- Every push to an output is, up to equality of operations, the map to the output part. -/
theorem pushHom_induction {motive : ∀ {ρ σ : FactorisationOperation.{u + 1}}, (ρ ⟶ σ) → Prop}
    (h : ∀ ρ, motive (toOutputPart ρ)) (τ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (c : Fin (FactorisationOperad.toFinPtd.obj (τ.obj 1)).card) :
    motive ((SubOperation.toOperation τ).map (pushHom c)) := by
  have key : ∀ (ρ : FactorisationOperation.{u + 1}) (g : ρ.tgt ⟶ ρ.tgt) (_ : g = 𝟙 ρ.tgt)
      (o : ρ ⟶ ⟨ρ.tgt, ρ.tgt, g, ρ.root⟩), o.pre = ρ.hom → o.post = 𝟙 ρ.tgt → motive o := by
    intro ρ g hg o e₁ e₂
    subst hg
    obtain rfl : o = toOutputPart ρ := Operation.Hom.ext e₁ e₂
    exact h ρ
  exact key ((SubOperation.toOperation τ).obj (startPart c)) _ (τ.map_id 1) _ rfl (τ.map_id 1)

section Chains

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- The arrow to the image of a chain, along an isogeny. -/
theorem transportHom_comp_localTransportAlong {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)
    (a : (localFibre hL₁ ρ).obj) :
    transportHom (RootedChainPoint.toBase k H₂ X) (exists_isHomLift_of_leftFibrations hL₂) o
        (fibreObj (rootedFunctor hφ X) (𝟭 _) rfl a) ≫
      ((localTransportAlong hφ hL₁ hL₂ o).inv.app a).1 =
    (rootedFunctor hφ X).map (transportHom (RootedChainPoint.toBase k H₁ X)
      (exists_isHomLift_of_leftFibrations hL₁) o a) := by
  let i := fibreTransportApp (rootedFunctor hφ X) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations hL₁) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) o a
  refine (congrArg (· ≫ i.inv.1) (fibreTransportApp_spec (rootedFunctor hφ X) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations hL₁) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) o a).2.symm).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (congrArg Subtype.val i.hom_inv_id)).trans (Category.comp_id _)

variable [CharZero k] {τ : ComposableArrows FactorisationOperad.{u + 1} 1}

/-- The paths to images, for the chains of the second group whose image lifts to the first. -/
abbrev outerPath (c : Fin (FactorisationOperad.toFinPtd.obj (τ.obj 1)).card) :=
  PointArrows.liftedPath (exists_isHomLift_of_leftFibrations hL₁)
    (existsUnique_factor_of_leftFibrations hL₁) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) (isPullback_localChains k H₂ X)
    (leftFibrations_localPoints hL₂) (rootedFunctor hφ X) rfl (pushHom c)

/-- **Edges with universal values pull back along an isogeny** if maps out of the product of their
start, on chains whose image lifts, are the maps of its pullback. -/
theorem isUniversalLocalEdge_localHeckePullback
    (hU : ∀ ρ : FactorisationOperation.{u + 1}, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (localTransport hL₂ (toOutputPart ρ))))
    {e : (localHeckeSheaves k H₂ X) _⦋1⦌} (he : IsUniversalLocalEdge k H₂ X e)
    (hJ : ∀ (c : Fin (FactorisationOperad.toFinPtd.obj (e.1.obj 1)).card)
      (M N : HoCrystals (outerLifts hφ hL₁ hL₂ ((SubOperation.toOperation e.1).map (pushHom c))))
      (v : (sectionsFunctor (moduleFamilyProj k) _ (outerPath hφ hL₁ hL₂ c).source_base).obj
        (valueObj e.2.2 (startPart c)) ⟶ ((toSheafColours _).obj M).1),
      Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v →
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift
        ((SubOperation.toFinPtd e.1).map (pushHom c) ≫ eqToHom (toFinPtd_endPart c)) v →
        Function.Bijective ((Prestack.sheafPullback (deRhamMap (toOuterLifts hφ hL₁ hL₂
          ((SubOperation.toOperation e.1).map (pushHom c))))).map : (M ⟶ N) → _)) :
    IsUniversalLocalEdge k H₁ X ((localHeckePullback hφ X).app _ e) := fun c =>
  PointArrows.isUniversalValue_comp_map_of_comp (exists_isHomLift_of_leftFibrations hL₁)
    (existsUnique_factor_of_leftFibrations hL₁) (isPullback_localChains k H₁ X)
    (leftFibrations_localPoints hL₁) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) (isPullback_localChains k H₂ X)
    (leftFibrations_localPoints hL₂) (rootedFunctor hφ X) rfl (g := automorphicMap hφ X)
    (pullback.lift_snd _ _ _)
    (G := dgPointsOverMap (automorphicMap hφ X) (automorphicMap_toAlgebras hφ X))
    (pullback.lift_fst _ _ _) _ (pullback.lift_snd _ _ _)
    (pushHom_induction (motive := fun o => Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (localTransport hL₂ o))) hU e.1 c) (toFinPtd_endPart c) e.2.2
    (J := toOuterLifts hφ hL₁ hL₂ ((SubOperation.toOperation e.1).map (pushHom c)))
    (PointArrows.precomp_pairLift _ _ _ _ _ _ _
      (transportHom_comp_localTransportAlong hφ hL₁ hL₂ _)) rfl (he c) (hJ c)

end Chains

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- **Edges with universal values pull back along an integral map of groups** if the product of
their start vanishes at the chains whose image lifts while they do not. -/
theorem isUniversalLocalEdge_localHeckePullback_of_pointsOff
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (hJ : ∀ ρ : FactorisationOperation.{u + 1}, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (toOuterLifts hφ hL₁ hL₂ (toOutputPart ρ))))
    {e : (localHeckeSheaves k H₂ X) _⦋1⦌} (he : IsUniversalLocalEdge k H₂ X e)
    (hM : ∀ (c : Fin (FactorisationOperad.toFinPtd.obj (e.1.obj 1)).card)
      (M : HoCrystals (outerLifts hφ hL₁ hL₂ ((SubOperation.toOperation e.1).map (pushHom c))))
      (v : (sectionsFunctor (moduleFamilyProj k) _ (outerPath hφ hL₁ hL₂ c).source_base).obj
        (valueObj e.2.2 (startPart c)) ⟶ ((toSheafColours _).obj M).1),
      Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v →
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift
        ((SubOperation.toFinPtd e.1).map (pushHom c) ≫ eqToHom (toFinPtd_endPart c)) v →
        M.as.as ∈ zeroCrystals _ (pointsOff (toOuterLifts hφ hL₁ hL₂
          ((SubOperation.toOperation e.1).map (pushHom c))))) :
    IsUniversalLocalEdge k H₁ X ((localHeckePullback hφ X).app _ e) :=
  isUniversalLocalEdge_localHeckePullback hφ hL₁ hL₂
    (fun ρ => Hecke.isUniversallyLeftAdjointable_toOutputPart hH₂
      (fun {_ _} f {_ _} h => exists_runPushMap hH₂ f h)
      (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH₂ P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH₂ f h₁ h₂ h₃ h h')
      (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂) ρ)
    he fun c M N v hv hv' => pushHom_induction (motive := fun o =>
      ∀ M N : HoCrystals (outerLifts hφ hL₁ hL₂ o), M.as.as ∈ zeroCrystals _
        (pointsOff (toOuterLifts hφ hL₁ hL₂ o)) → Function.Bijective
          ((Prestack.sheafPullback (deRhamMap (toOuterLifts hφ hL₁ hL₂ o))).map : (M ⟶ N) → _))
      (fun ρ _ _ => bijective_hoPullback_map_of_pointsOff
        (bijective_toOuterLifts_map hφ hL₁ hL₂ hi hH₁) (hJ ρ)
          (isSeenAtFields_outerLifts hφ hL₁ hL₂ hH₁ hH₂)) e.1 c M N (hM c M v hv hv')

end MainEquivalence

end

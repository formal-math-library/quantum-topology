import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourPushes
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PushKinds
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft

/-!
# Pushes of chains of a reductive group

For a connected reductive group on a smooth projective curve, transport of chains along the push
of every output of an operator of Hecke actions is universally left adjointable on de Rham
prestacks: for colours by the slices of local chains, for the module by modifying bundles on the
curve one step at a time.

## Main results

* `SatakeTheory.isUniversallyLeftAdjointable_push_of_reductive`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- **Transports of chains along the pushes of all outputs are universally left adjointable** for
a connected reductive group. -/
theorem isUniversallyLeftAdjointable_push_of_reductive
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
        ((SubOperation.toOperation σ).map (pushHom c)))) := by
  have := quasicategory_moduleBase k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hL := (leftFibrations_chains (X := X) hH).1
  have hsurj := fun {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} (ho : IsNodeExtension o)
      {N : GlobalNode ρ'} (hN : IsLeastOverStart o N)
      (v : (curveFibre X (hopfGroup k H) ρ').obj) A hA M =>
    exists_stepModification_of_chains (v := v) hN.inputs_eq_empty hN.start_le
      (fun b _ S s => exists_chain_over_node ho hN b S s) A hA M
  exact isUniversallyLeftAdjointable_pushHom χ hχ _ _
    (fun h c f e₁ e₂ => isUniversallyLeftAdjointable_colourPush χ hχ _ _
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      (fun ρ => isUniversallyLeftAdjointable_toOutputPart hH
        (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
        (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
        (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
          isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ρ)
      h c f e₁ e₂)
    (fun h f e₁ e₂ => isUniversallyLeftAdjointable_modulePush χ hχ _ _
      (fun ρ a ha => exists_descended_curveFibre hH hsurj ρ a ha)
      (fun h o e₁ e₂ => isUniversallyLeftAdjointable_curvePush_of_modifications hH hsurj h o e₁ e₂)
      h f e₁ e₂) σ c

end SatakeTheory

end

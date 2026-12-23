import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.ReductiveFibrations
import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLift
import Canon.Lemmas.SatakeTheory.Existence.ChainPointLifts
import Canon.Lemmas.SatakeTheory.Existence.KeptColours
import Canon.Lemmas.SatakeTheory.Existence.PushedArrows

/-!
# The local Hecke spaces lift backwards along operators that keep colours

Chains of modifications have cartesian lifts along maps of operations that keep the colours of the
output and of the inputs.  So the dg points of the local Hecke spaces lift backwards along the parts
of an operator that forgets positions and keeps the colours of the others.

## Main results

* `SatakeTheory.liftsAlongParts_localPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat ClassicalLanglands SSet
  LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Chains have cartesian lifts** along maps of operations that keep the colours. -/
theorem exists_isStronglyCartesian_of_keepsColours (hH : HopfAlgebra.IsReductive k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (y : RootedChainPoint.{u, u + 1} k H X) (a : Arrow FactorisationOperation.{u + 1})
    (ha : KeepsColours a.hom.pre ∧ KeepsColours a.hom.post)
    (hy : ((RootedChainPoint.toBase k H X).obj y).1 = a.right) :
    ∃ (x : RootedChainPoint.{u, u + 1} k H X) (m : x ⟶ y),
      (RootedChainPoint.toBase k H X).IsStronglyCartesian
        ((a.hom, 𝟙 ((RootedChainPoint.toBase k H X).obj y).2) :
          ((a.left, ((RootedChainPoint.toBase k H X).obj y).2) : OperationWithAlgebra k) ⟶
            (a.right, ((RootedChainPoint.toBase k H X).obj y).2)) m := by
  obtain ⟨ρ, σ, f⟩ := a
  obtain rfl : ((RootedChainPoint.toBase k H X).obj y).1 = σ := hy
  have hf : KeepsSteps f := keepsSteps_of_keepsColours ha.1 ha.2
  obtain ⟨x, m, hm, hu⟩ := hf.exists_backLift (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
    (fun P {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH P h₁₂ h h₂₃ h')
    (fun P {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap P hH h h') y rfl fun i j h => by
      have e : ∀ i, labelMap (f ≫ eqToHom rfl) i = labelMap f i := fun i =>
        congrArg (labelMap · i) (Category.comp_id f)
      exact y.chain.disjoint i j fun hij => h ((congrArg₂ (colour ρ).cluster (e i) (e j)).mpr
        (ha.2.cluster f.map_root hij))
  have hm' := KeepsSteps.isHomLift_of_isMapOver hm rfl
  refine ⟨x, m, @isStronglyCartesian_of_isCartesian _ _ _ _ _ _ _ _ _ _ _ ?_ fun c w =>
    exists_isStronglyCocartesian_of_leftFibrations hL c w⟩
  refine @Functor.IsCartesian.mk _ _ _ _ _ _ _ _ _ _ _ hm' fun {x'} g hg => ?_
  obtain ⟨χ, ⟨h, h'⟩, hu⟩ := hu x' g (KeepsSteps.isMapOver_of_isHomLift hg)
  obtain ⟨-, -, hR, -⟩ := hm
  exact ⟨χ, ⟨KeepsSteps.isHomLift_of_isMapOver h hR, h'⟩, fun χ' ⟨h₁, h₂⟩ =>
    hu χ' ⟨KeepsSteps.isMapOver_of_isHomLift h₁, h₂⟩⟩

/-- **The local Hecke spaces lift backwards** along the parts of an operator that forgets positions
and keeps the colours of the others. -/
theorem liftsAlongParts_localPoints (hH : HopfAlgebra.IsReductive k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    {S T : FactorisationOperad.{u + 1}} {f : S ⟶ T} (hf : KeepsColours f) :
    LiftsAlongParts (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
      (ComposableArrows.mk₁ f) :=
  (LiftsBackwardsAlong.pullback (liftsBackwardsAlong_automorphicPoints
    (exists_isStronglyCartesian_of_keepsColours hH hL)) _).mono
      fun _ => keepsColours_of_isPartArrow hf

end SatakeTheory

end

import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour

/-!
# The kernel of the trivial colour

A Satake functor takes the structure sheaf with one label to a Hecke colour that acts trivially.
Its kernel vanishes off the trivial modifications and is the structure sheaf there.

See more: Section 5 of the paper of Mirković and Vilonen on the geometric Satake equivalence.

## Main results

* `MainEquivalence.IsActionKernelClass.unit`: the kernel.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (valueTuple pullbackClass sheafClass underlyingPullback QCoh
  structureSheaf)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S) {s : ℕ}

include hL hH hS in
/-- **The kernel of the trivial colour** vanishes off the trivial modifications and is the structure
sheaf there. -/
theorem IsActionKernelClass.unit {e : Fin (0 + 1) → Fin s}
    {K : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsActionKernelClass S hG e 1 (sheafClass K)) :
    pullbackClass (deRhamMap (colouredSection L 0 e)) (sheafClass K) = 1 ∧
      OneLabel.ZeroOver {c | (heckeInclusion χ hχ hG 0 e).obj c ∈
        Kashiwara.avoiding _ (trivialLocus χ hχ 0 hG)} (hoObj ((Prestack.underlyingPullback
          (deRhamMap (rootedCurveTransport L (toColourAction 0 e)))).app _ K)) := by
  obtain ⟨c, hc⟩ := SatakeTheory.Tori.exists_toFullFibre_eq ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG 0).app _ (structureSheaf _)))
  have h₁ : IsActionKernelClass S hG e 1 (sheafClass ((chainSheaves hG e).app _ c)) :=
    ⟨_, c, Prestack.sheafClass_structureSheaf _, congrArg Subtype.val hc, rfl⟩
  have h₂ := h.unique hS.1.choose hL h₁
  obtain ⟨v₀, hv₀, h₀⟩ := exists_labelsSection ((toFullFibre (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} 0).points)).app _ c)
  have h₃ : (chainSheaves hG e).app _ c = chainSheaf hG hv₀ (e := e) :=
    congrArg ((Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _)
      (colourSheaves_app_eq hG s hv₀ h₀)
  rw [h₃] at h₂
  have h₄ : ((fibreMap S hS.1.choose _).app _
      ((fromSpreadSheaves X BG 0).app _ (structureSheaf _))).1.1 = ⟨_, v₀, hv₀⟩ :=
    (congrArg (fun z => z.1.1) hc).symm.trans h₀
  have hD : pullbackClass (deRhamMap (rootedCurveTransport L (toColourAction 0 e)))
      (sheafClass K) = pullbackClass (deRhamMap ((heckeInclusion χ hχ hG 0 e).comp
        (heckeDisc hG hL))) (sheafClass (discSheaf hL hv₀)) := by
    rw [h₂, sheafClass_chainSheaf, colourSheaf_eq_pullback hL hG,
      ← Prestack.pullbackClass_sheafClass, ← pullbackClass_deRhamMap_comp,
      ← pullbackClass_deRhamMap_comp]
    exact pullbackClass_discs hG hL e _
  constructor
  · rw [pullbackClass_deRhamMap_comp, hD, ← pullbackClass_deRhamMap_comp]
    refine (DFunLike.congr_fun (pullbackClass_eq_of_natTrans (BasedCategory.whiskerRight
      (actedSectionHecke L 0 e) ((actedInclusion χ hχ 0 hG).comp (heckeDisc hG hL)))) _).trans ?_
    refine (pullbackClass_deRhamMap_comp ((ClassicalPrestack.fiberProductFst _ _).comp
      (curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (projectionOperation.{u} 0)))
      ((trivialFibreMap χ hχ 0 hG).comp (heckeDisc hG hL)) _).trans ?_
    exact (congrArg _ (pullbackClass_discSheaf_trivial hG hL hH hS.hasSatakeValues.hasUnitValues
      h₄)).trans
      (map_one _)
  · let D := (underlyingPullback (deRhamMap (heckeDisc hG hL))).app _ (discSheaf hL hv₀)
    let J := heckeInclusion χ hχ hG 0 e
    obtain ⟨i⟩ : Nonempty (hoObj ((underlyingPullback (deRhamMap J)).app _ D) ≅ hoObj
        ((underlyingPullback (deRhamMap (rootedCurveTransport L (toColourAction 0 e)))).app _
          K)) := by
      refine Prestack.sheafClass_eq_iff.1 ?_
      rw [← Prestack.pullbackClass_sheafClass, ← Prestack.pullbackClass_sheafClass,
        ← Prestack.pullbackClass_sheafClass, hD, pullbackClass_deRhamMap_comp]
    refine OneLabel.ZeroOver.of_iso (fun y hy n =>
      (OneLabel.homologyVanishes_crystalPullback_iff J (hoObj D) y n).2 fun a => ?_) i
    exact homologyVanishes_discSheaf hG hL hv₀ hH hS.hasSatakeValues.hasUnitValues
      ((congrArg (fun z => (S.app _ z).1)
      fromSpreadSheaves_structureSheaf.symm).trans h₄) _ (by rwa [classicalPointAt_dgPointsMap])
        n a

end MainEquivalence

end

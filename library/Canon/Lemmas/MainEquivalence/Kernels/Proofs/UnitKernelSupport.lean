import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TrivialDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses
import Canon.Lemmas.MainEquivalence.Local.Proofs.JoinedUnits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour

/-!
# The support of the unit kernel

A Satake functor takes the structure sheaf to a Hecke colour that acts trivially.  Its kernel is the
inverse image of the unit on discs, and vanishes off the trivial modifications.

## Main results

* `MainEquivalence.IsActionKernelClass.exists_isChainUnit`: the kernel comes from the unit on discs.
* `MainEquivalence.IsActionKernelClass.zeroOver_unit`: it vanishes off the trivial modifications.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass SheafClasses structureSheaf)
open LanglandsTheory.RanTuples (wholeObj)
open SatakeTheory.LocalHecke (colourCrystal sheafClass_colourCrystal_eq twistedIndex)
open SSet.Truncated (HomotopyCategory)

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
  (hH : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S) {n s : ℕ} {e : Fin (n + 1) → Fin s}

include hS in
/-- **The unit kernel** is the inverse image of the unit on discs. -/
theorem IsActionKernelClass.exists_isChainUnit {f : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsActionKernelClass S hG e 1 f) :
    ∃ D, IsChainUnit hL hH D ∧
      f = pullbackClass (deRhamMap (actionDisc hG hL e)) (sheafClass D) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hq.1
  have := hA.1
  obtain ⟨c, hc⟩ := SatakeTheory.Tori.exists_toFullFibre_eq ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG n).app _ (structureSheaf _)))
  have hv := app_fibre_vertex ((toFullFibre _ _).app _ c)
  have hy : (twistedIndex k H X).obj (HomotopyCategory.mk ((toFullFibre _ _).app _ c).1) =
      (heckeObject n).points := congrArg nerveEquiv hv
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (wholeObj.{u} n)) :
        SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toFullFibre _ _).app _ c).1.1, (vertex_mem_fibre_iff _ _ _).2 hv⟩
  have hx : x.1 = (S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
      (nerveEquiv.symm (wholeObj.{u} n)))).1 :=
    (congrArg (fun z => z.1.1) hc).trans
      (congrArg (fun m => (S.app _ m).1) fromSpreadSheaves_structureSheaf)
  refine ⟨(colourCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _ x,
    isChainUnit_unitRepresentations_whole hS hx, ?_⟩
  rw [h.unique hS.1.choose hL ⟨_, c, Prestack.sheafClass_structureSheaf _, congrArg Subtype.val hc,
    rfl⟩, sheafClass_chainSheaves hG hL e c hy]
  exact congrArg _ (sheafClass_colourCrystal_eq hL hH (M := ((toFullFibre _ _).app _ c).1) (x := x)
    rfl hy (0 : Fin 1)).symm

include hL hH hS in
/-- **The unit kernel vanishes off the trivial modifications.** -/
theorem IsActionKernelClass.zeroOver_unit
    {K : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsActionKernelClass S hG e 1 (sheafClass K)) :
    OneLabel.ZeroOver {c | (heckeInclusion χ hχ hG n e).obj c ∈
      Kashiwara.avoiding _ (trivialLocus χ hχ n hG)} (hoObj ((Prestack.underlyingPullback
        (deRhamMap (rootedCurveTransport L (toColourAction n e)))).app _ K)) := by
  obtain ⟨D, hD, hK⟩ := h.exists_isChainUnit hL hH hS
  let G := (rootedCurveTransport L (toColourAction n e)).comp (actionDisc hG hL e)
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 (((Prestack.pullbackClass_sheafClass (deRhamMap G)
    D).symm.trans ((pullbackClass_deRhamMap_comp _ _ _).trans (congrArg _ hK.symm))).trans
      (Prestack.pullbackClass_sheafClass _ K))
  refine OneLabel.ZeroOver.of_iso (fun y hy m => OneLabel.ZeroOver.pullback G
    (fun φ => mem_agreeing_of_hom hL φ) hD.zeroOver y (fun b f hb hbS => ?_) m) i
  refine hy ((heckeInclusion χ hχ hG n e).obj b) ((heckeInclusion χ hχ hG n e).map f)
    ((heckeInclusion χ hχ hG n e).w_obj b ▸ hb) ?_
  rintro _ ⟨⟩
  exact (labelsChainDisc_mem_agreeing_iff hG hL b).1 hbS

end MainEquivalence

end

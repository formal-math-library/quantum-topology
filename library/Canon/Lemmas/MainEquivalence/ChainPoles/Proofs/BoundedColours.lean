import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourBounds
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourPoles
import Canon.Lemmas.MainEquivalence.DeepBundles.IrreducibleCoefficients

/-!
# Poles of the modifications of a colour

A colour is given by representations, one for each of its labels.  Where its kernel does not vanish,
the poles of the modification in a representation with a highest weight are bounded by the weights
of these representations.

## Main results

* `MainEquivalence.hasMovesLE_of_mem_closure`: poles of sums.
* `SatakeTheory.MainEquivalence.hasPolesLE_of_hasWeightsLE`: the poles of the modifications.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet
open ClassicalLanglands DerivedGeometry HopfAlgebra InfinityCat LanglandsTheory.Hecke
  LanglandsSpectral LanglandsStatement ModuleOperation SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.Tori
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory hiding pointDisc
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

open SatakeTheory.MainEquivalence

/-- Moves whose poles in some functions are bounded have bounded poles in their sums. -/
theorem hasMovesLE_of_mem_closure {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {n : ℕ} {ν : Fin (n + 1) → ℤ}
    {a : (labelsDisc hL n).obj} {S : Set H} (hS : ∀ c ∈ S, HasMovesLE hL ν c a) {c : H}
    (hc : c ∈ AddSubmonoid.closure S) : HasMovesLE hL ν c a := by
  intro R x i t ht f u hf hu
  induction hc using AddSubmonoid.closure_induction with
  | mem c hc => exact hS c hc ht hf hu
  | zero => exact ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
  | add c c' _ _ h h' =>
    obtain ⟨b, hb⟩ := h
    obtain ⟨b', hb'⟩ := h'
    exact ⟨b + b', by rw [map_add, map_add, mul_add, hb, hb']⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : IsReductive k H) {P : Pinning k H Λ} (hHd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include hH hHd hdual hη hS

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} (hD : D.torus = P.torus)
  (hb : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})

include hD hb

/-- **The modifications of a colour** of representations of bounded weights have bounded poles where
the kernel of the colour does not vanish. -/
theorem hasPolesLE_of_hasWeightsLE {i : ι} {d : ℕ} (V : D.FundamentalRep b i d) {n s : ℕ}
    {e : Fin (n + 1) → Fin s} {U : Labels.{u} n → FDComod.{u, u} k Hd}
    {v : Labels.{u} n → SheafClasses BG}
    (hv : ∀ a, IsRepresentationClass η (degreeZero (U a)) (v a))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = ∏ a, pullbackClass (entryValue X BG a) (v a)) {ν : Labels.{u} n → ℤ}
    (hν : ∀ a, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ (V.weight 0)).toAddMonoidHom).comp Pd.torus) (ν a) (U a).toComod)
    {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀}
    (h₀ : ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG n).app _ O)).1.1 =
      ⟨_, v₀, hv₀⟩)
    {p : Fin s → ℤ} (hp : ∀ j, p j = ∑ a with e a = j, ν ⟨a⟩)
    {z : (labelsActionFibre L e).obj} (hz : IsField ((labelsActionFibre L e).p.obj z))
    (h : ¬ VanishesAt (sheafClass (labelsChainSheaf hG e hv₀)) z)
    {w : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
    {y : (sliceTotal (curveTransport X (hopfGroup k H)
      (toLastPart (mapOperation (colourAction.{u + 1} n e)))) w).obj}
    (hy : y.1 = (forgetCurveRoots L _).obj z) :
    HasPolesLE (fun t ↦ p (_root_.MainEquivalence.stepLabel (reachedNode _) w t)) V.c
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off := by
  have := hHd.1
  have : Algebra.FiniteType k Hd := inferInstance
  refine hasPolesLE_of_not_vanishesAt (leftFibrations_chains (X := X) hH).1 hG
    (ν := fun a => ν ⟨a⟩) hp V.isComatrix (fun f ha q r => ?_) hz h hy
  refine hasMovesLE_of_mem_closure ?_ (V.mem_closure_coeffMap hH hD hb q r)
  rintro _ ⟨W, κ, hW, hκ, hle, ξ, x, rfl⟩
  exact hasMovesLE_of_not_vanishesAt hH hHd hdual hη hS hle hκ hv hO hν h₀ f ha ξ x

end SatakeTheory.MainEquivalence

end

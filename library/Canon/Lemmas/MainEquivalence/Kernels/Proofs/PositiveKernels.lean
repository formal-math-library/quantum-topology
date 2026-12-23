import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModificationModules
import Canon.Lemmas.MainEquivalence.Local.Proofs.SpreadCrystals
import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictClasses
import Canon.Lemmas.MainEquivalence.Local.Proofs.TupleDegrees

/-!
# Kernels in positive degrees

A Satake functor takes an exterior product of irreducible representations of the dual group to a
Hecke colour.  If one of them is not trivial, the kernel of the colour has positive degrees on the
trivial modifications, where the labels are a smooth tuple of points.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `MainEquivalence.IsActionKernelClass.isZero_chartModule`: the degrees of the kernel.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsTheory DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint SatakeTheory.MainEquivalence MonoidalCategory SatakeTheory.LocalHecke
open AlgebraicGeometry.BeilinsonDrinfeld (tuple)
open LanglandsTheory.RanTuples (Labels wholeObj)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh SheafClasses pullbackClass sheafClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (θ : CanonicalSquareRoot X.hom) (hHd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {n s : ℕ} {e : Fin (n + 1) → Fin s} {V : Labels.{u} n → FDComod.{u, u} k Hd} {i₀ : Labels.{u} n}
  [Simple (V i₀)] (hV : IsEmpty (V i₀ ≅ 𝟙_ _)) {c : Labels.{u} n → SheafClasses BG}
  (hc : ∀ i, IsRepresentationClass η (degreeZero (V i)) (c i))

include hL hH θ hHd hdual hη hS hV hc in
/-- **The kernel of a product of irreducible representations** that are not all trivial has positive
degrees on the trivial modifications, where the labels are a smooth tuple of points. -/
theorem IsActionKernelClass.isZero_chartModule
    {N : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (hN : IsActionKernelClass S hG e (spreadClass X c) (sheafClass N.as.as))
    (w : (droppedPairs L n e).obj) [Algebra.Smooth k ((droppedPairs L n e).p.obj w)]
    (hw : Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) =>
      ((pairEnds L n e).obj w).snd.2 ⟨e i.down⟩).left) {d : ℤ} (hd : d ≤ 0) :
    IsZero ((chartModule w).obj (((hoPull (deRhamMap (colouredSection L n e))).obj N)⟦d⟧)) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  obtain ⟨A, a, hA, ha, hN⟩ := hN
  have h := (congrArg (fun M => (twistedIndex k H X).obj (HomotopyCategory.mk M)) ha).trans
    (twistedIndex_app hS.1 ((fromSpreadSheaves X BG n).app _ A))
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (wholeObj.{u} n)) :
        SSet.{u + 1}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2
    (nerveEquiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm))⟩
  obtain ⟨i⟩ := (isExactFunctor_trivialCrystalHo hL hH (wholeObj.{u} n)
    (0 : Fin 1)).nonempty_shiftIso (hoObj x)
  have hT := (chartBounded.shift_iff (s := (n : ℤ)) 1).1 ((trivialCoaisle_spreadClass hL hH θ hHd
    hdual hη hS hV hc hA (x := x) (congrArg Subtype.val ha) (0 : Fin 1)).of_iso i)
  exact isZero_chartModule_colouredSection hL hH
    (D := hoObj ((colourCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _ x))
    (hN.symm.trans ((sheafClass_chainSheaves hG hL e a h).trans
      (congrArg _ (sheafClass_colourCrystal_eq hL hH rfl h (0 : Fin 1)).symm))) w
    fun y _ hy => isZero_chartModule_of_smoothTuple hT y (hy hw)
      (hd.trans_lt (by rw [show (heckeColour.{u} n).size = n from rfl]; lia))

end MainEquivalence

end

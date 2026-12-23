import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PositiveKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitKernelMaps
import Canon.Lemmas.MainEquivalence.Kernels.SmoothTuples
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.TupleZeroMaps

/-!
# Maps out of the unit kernel

A Satake functor takes an exterior product of irreducible representations of the dual group to a
Hecke colour.  If one of them is not trivial, the kernel of the unit has no maps to the kernel of
this colour: on the trivial modifications the first one is in degree zero, and the second one has
positive degrees.

## Main results

* `MainEquivalence.eq_zero_of_isActionKernelClass`: maps out of the unit kernel.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsTheory DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint SatakeTheory.MainEquivalence MonoidalCategory SatakeTheory.ModuleFibre
open AlgebraicGeometry.BeilinsonDrinfeld (tuple power_hom_ext coord_comp coord_tuple)
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductSnd)
open DerivedGeometry.Prestack (isStableCategory_qcoh SheafClasses sheafClass)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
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

section Points

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Modules of crystals on bundles with a root and a tuple of points are zero when those on chains
without the colour are. -/
theorem isZero_chartModule_of_pairEnds (he : Function.Injective e)
    {M : StableHomotopy (isStableCategory_qcoh (rootedTuples L s).deRham)} {d : ℤ}
    (h : ∀ (v : (droppedPairs L n e).obj) (_ : Algebra.Smooth k ((droppedPairs L n e).p.obj v)),
      Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) =>
        ((pairEnds L n e).obj v).snd.2 ⟨e i.down⟩).left →
      IsZero ((chartModule v).obj (((hoPull (deRhamMap (pairEnds L n e))).obj M)⟦d⟧)))
    (w : (rootedTuples L s).obj) [Algebra.Smooth k ((rootedTuples L s).p.obj w)]
    (hw : Smooth (tuple w.snd.2).left) : IsZero ((chartModule w).obj (M⟦d⟧)) := by
  obtain ⟨v, μ, hμ⟩ := (isPointEquivalence_pairEnds L n e).2 w
  have : IsIso ((rootedTuples L s).p.map μ) := by
    rw [IsHomLift.fac' (rootedTuples L s).p (𝟙 ((rootedTuples L s).p.obj w)) μ]
    infer_instance
  have := (rootedTuples L s).isStronglyCocartesian μ
  have : IsIso μ := Functor.IsStronglyCocartesian.isIso_of_base_isIso (rootedTuples L s).p
    ((rootedTuples L s).p.map μ) μ
  have hs {a b : (rootedTuples L s).obj} (m : a ⟶ b) [IsIso m] :
      ((rootedTuples L s).p.map m).hom.toRingHom.Smooth :=
    .of_bijective (ConcreteCategory.bijective_of_isIso ((rootedTuples L s).p.map m))
  have h₁ := smooth_of_hom (inv μ) (hs _)
  have h₂ : Algebra.Smooth k ((droppedPairs L n e).p.obj v) := by
    rw [← (pairEnds L n e).w_obj]
    exact h₁
  refine isZero_chartModule_of_hom μ (hs _) ((isZero_chartModule_hoPull _ v M d).1 (h v h₂ ?_))
  have hw' : Smooth (tuple ((pairEnds L n e).obj v).snd.2).left := by
    let g := (inv μ).snd
    have e : tuple ((pairEnds L n e).obj v).snd.2 =
        (algSpec (CommRingCat.of k)).map g.1.op ≫ tuple w.snd.2 :=
      power_hom_ext fun i => (coord_tuple _ i).trans ((congrFun g.2 i).symm.trans
        ((coord_comp _ _ i).trans (congrArg _ (coord_tuple w.snd.2 i))).symm)
    have : IsIso g := inferInstanceAs (IsIso ((fiberProductSnd _ _).map (inv μ)))
    have : IsIso g.1 := inferInstanceAs (IsIso ((pointsStack X _).p.map g))
    have : IsIso ((algSpec (CommRingCat.of k)).map g.1.op).left :=
      inferInstanceAs (IsIso ((algSpec (CommRingCat.of k) ⋙ Over.forget _).map g.1.op))
    rw [e, Over.comp_left]
    infer_instance
  exact smooth_tuple_comp hw' fun i j hij => ULift.down_injective (he (congrArg ULift.down hij))

end Points

include hL hH θ hHd hdual hη hS hV hc in
/-- **The kernel of the unit has no maps** to the kernel of a product of irreducible representations
that are not all trivial. -/
theorem eq_zero_of_isActionKernelClass (he : Function.Injective e)
    {M N : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (hM : IsActionKernelClass S hG e 1 (sheafClass M.as.as))
    (hN : IsActionKernelClass S hG e (spreadClass X c) (sheafClass N.as.as)) (f : M ⟶ N) :
    f = 0 := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  let σ := hoPull (deRhamMap (colouredSection L n e))
  let E := hoPull (deRhamMap (pairEnds L n e))
  have : E.IsEquivalence := (isPointEquivalence_pairEnds L n e).isEquivalence_hoPull
  let i := E.objObjPreimageIso (σ.obj M)
  let j := E.objObjPreimageIso (σ.obj N)
  have h₁ : E.preimage (i.hom ≫ σ.map f ≫ j.inv) = 0 := eq_zero_of_smoothTuples hH L
    (fun w _ hw d hd => isZero_chartModule_of_pairEnds he (fun v _ _ =>
      (hM.isZero_chartModule_unit hL hH hS v hd.ne').of_iso
        ((chartModule v).mapIso ((shiftFunctor _ d).mapIso i))) w hw)
    (fun w _ hw d hd => isZero_chartModule_of_pairEnds he (fun v _ hv =>
      (hN.isZero_chartModule hL hH θ hHd hdual hη hS hV hc v hv hd).of_iso
        ((chartModule v).mapIso ((shiftFunctor _ d).mapIso j))) w hw) _
  have h₂ : σ.map f = 0 := by
    have h := E.map_preimage (i.hom ≫ σ.map f ≫ j.inv)
    rw [h₁, Functor.map_zero] at h
    rw [← cancel_epi i.hom, ← cancel_mono j.inv, Category.assoc, ← h, comp_zero, zero_comp]
  exact (bijective_hoPullback_colouredSection χ hχ hG n e (hM.zeroOver_unit hL hH hS)
    (hM.negatedCrystals hL) (hN.negatedCrystals hL)).1 (h₂.trans (Functor.map_zero _ _ _).symm)

end MainEquivalence

end

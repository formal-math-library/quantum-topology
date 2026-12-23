import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NegatedKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ColouredSection
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitTupleKernel
import Canon.Lemmas.MainEquivalence.StackBundles.PointsCharts
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.TupleFunctions

/-!
# Maps between unit kernels

The unit kernel of a Hecke colour is supported on the chains all whose bundles are equal, and is the
structure sheaf there.  These chains are bundles with roots and points of the curve, and functions
on them do not depend on the points.  So a map between unit kernels is zero as soon as it is zero
where some of the points agree.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_relabel`: functions on bundles with roots and points.
* `MainEquivalence.IsActionKernelClass.negatedCrystals`: kernels are negated by signs of roots.
* `MainEquivalence.IsActionKernelClass.eq_zero_of_transport`: maps between unit kernels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass SheafClasses isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Zeros

variable {k : Type u} [Field k] [CharZero k] {X Y Z : ClassicalPrestack k}
  {M N : StableHomotopy (isStableCategory_qcoh Z.deRham)} {f : M ⟶ N}

/-- Inverse images along morphisms with a transformation are zero at the same maps. -/
theorem hoPull_map_eq_zero_iff_of_hom {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (α : F ⟶ G) :
    (hoPull (deRhamMap F)).map f = 0 ↔ (hoPull (deRhamMap G)).map f = 0 := by
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Z.deRham)
    (hD := isStableCategory_qcoh Y.deRham) (areNaturallyEquivalent_underlyingPullback_deRhamMap α)
  exact map_eq_zero_iff_of_iso e

/-- The inverse image along a composite is zero where that of the inverse image is. -/
theorem hoPull_comp_map_eq_zero_iff (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    (hoPull (deRhamMap (F.comp G))).map f = 0 ↔
      (hoPull (deRhamMap F)).map ((hoPull (deRhamMap G)).map f) = 0 :=
  map_eq_zero_iff_of_iso (eqToIso (hoPull_comp (Hecke.deRhamMap_comp F G).symm).symm)

/-- Inverse images of crystals along an equivalence on points are an equivalence. -/
theorem _root_.SatakeTheory.IsPointEquivalence.isEquivalence_hoPull
    {F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hF : IsPointEquivalence F) :
    (hoPull (deRhamMap F)).IsEquivalence :=
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := Prestack.quasicategory_qcoh Y.deRham
  have := Prestack.quasicategory_qcoh Z.deRham
  isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap F fun R _ =>
    hF.isEquivalence_fibre R)

end Zeros

section Bundles

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Functions on bundles with roots and points** are determined where points agree. -/
theorem eq_zero_of_relabel (hH : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack X (hopfGroup k H))) {ι κ : Type u} [Fintype ι] (φ : ι → κ)
    {f : End (unitObject ((squareRootGerbe L).prod (pointsStack X ι)).deRham)}
    (hf : (hoPull (deRhamMap (relabel L φ))).map f = 0) : f = 0 := by
  refine eq_zero_of_map_tuples ((hasSmoothCharts_squareRootGerbe hH L).prod ?_) _ (fun P hP => ?_)
    hf
  · obtain ⟨M, b, hb, h⟩ := exists_tupleCharts (X := X) ι
    exact ⟨M, b, fun i => (hb i).1, h⟩
  · obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
    let y : (pointsStack X κ).obj := ⟨(squareRootGerbe L).p.obj P, fun _ =>
      testHom (CommAlgCat.ofHom (Algebra.ofId k ((squareRootGerbe L).p.obj P))) ≫ x⟩
    obtain ⟨w, rfl, -⟩ := BunPicard.exists_prod_point P y rfl
    exact ⟨w, hP, ⟨𝟙 _⟩⟩

variable {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- **Maps between copies of the unit on chains without colours** are determined where points
agree. -/
theorem eq_zero_of_idle (hH : HopfAlgebra.IsReductive k H) {Y Y₀ : HeckeActionOperad.{u + 1}}
    {P₀ : FactorisationOperad.{u + 1}} {v₀ : MarkedFin.{u + 1} Unit} {t : ℕ}
    {f₀ : Y₀ ⟶ ⟨P₀, v₀, t⟩} (h₀ : IsIdle (mapOperation f₀))
    (g : mapOperation f₀ ⟶ identityOperation Y)
    {M N : StableHomotopy (isStableCategory_qcoh (rootedCurveFibre L (identityOperation Y)).deRham)}
    (hM : M ≅ unitObject _) (hN : N ≅ unitObject _) {f : M ⟶ N}
    (hf : (hoPull (deRhamMap (rootedCurveTransport L g))).map f = 0) : f = 0 := by
  let S₀ := startFunctor L (identityOperation Y)
  have hS := isPointEquivalence_startFunctor (L := L) (isIdle_identityOperation Y)
  have β := cutTupleTransport L g (GlobalCut.start _)
  rw [cutTuple_lift L h₀] at β
  have := hS.isEquivalence_hoPull
  have := (isPointEquivalence_startFunctor (L := L) h₀).isEquivalence_hoPull
  have e := hoPull_obj_unitObject (deRhamMap S₀)
  let i := hM ≪≫ eqToIso e.symm
  let j := hN ≪≫ eqToIso e.symm
  obtain ⟨f₁, h₁⟩ := (hoPull (deRhamMap S₀)).map_surjective (i.inv ≫ f ≫ j.hom)
  have h₂ : f₁ = 0 := by
    refine eq_zero_of_relabel hH L _ ((hoPull (deRhamMap (startFunctor L _))).map_eq_zero_iff.1
      ((hoPull_comp_map_eq_zero_iff _ _).1 ((hoPull_map_eq_zero_iff_of_hom β).2
        ((hoPull_comp_map_eq_zero_iff _ _).2 ?_))))
    rw [h₁, Functor.map_comp, Functor.map_comp, hf, Limits.zero_comp, Limits.comp_zero]
  rw [h₂, Functor.map_zero] at h₁
  rw [← cancel_epi i.inv, ← cancel_mono j.hom, Category.assoc, ← h₁, Limits.comp_zero,
    Limits.zero_comp]

/-- **Maps on chains of one colour** that are zero where labels agree are zero on the chains all
whose bundles are equal, if they are maps between copies of the unit there. -/
theorem hoPull_unchangedBundles_map_eq_zero (hH : HopfAlgebra.IsReductive k H)
    {Y Z : HeckeActionOperad.{u + 1}} {f' : Y ⟶ Z}
    (o : mapOperation f' ⟶ mapOperation (colourAction n e))
    {M N : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)} {r : M ⟶ N}
    (hM : (hoPull (deRhamMap (unchangedBundles (colourAction n e)))).obj M ≅ unitObject _)
    (hN : (hoPull (deRhamMap (unchangedBundles (colourAction n e)))).obj N ≅ unitObject _)
    (hr : (hoPull (deRhamMap (rootedCurveTransport L o))).map r = 0) :
    (hoPull (deRhamMap (unchangedBundles (colourAction n e)))).map r = 0 := by
  let f₀ := relabelModule (s := s) (t := Z.size) (moduleObject.{u + 1} s).points
    (ModuleOperation.labelMap o)
  have h₀ : IsIdle (mapOperation f₀) := Set.eq_empty_of_forall_notMem fun i _ => Fin.elim0 i
  obtain ⟨α⟩ := ((NatOver.transport _ o).factor (natOver_unchangedChains (L := L) h₀
    (isIdle_identityOperation _) (ModuleFibre.toStart f₀) o fun _ => rfl)
      (Category.comp_id _)).nonempty_hom
  refine eq_zero_of_idle hH h₀ (ModuleFibre.toStart f₀) hM hN ?_
  refine (hoPull_comp_map_eq_zero_iff _ _).1 ((hoPull_map_eq_zero_iff_of_hom α).1
    ((hoPull_comp_map_eq_zero_iff _ _).2 ?_))
  rw [hr, Functor.map_zero]

end Bundles

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {n s : ℕ} {e : Fin (n + 1) → Fin s}

include hL in
/-- Kernels are negated by the sign of the first root. -/
theorem IsActionKernelClass.negatedCrystals {a : SheafClasses (spreadPrestack X BG (Labels.{u} n))}
    {K : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsActionKernelClass S hG e a (sheafClass K)) :
    negatedCrystals ((labelsActionFibre L e).hoCentre (startCentre L _)) (hoObj K) := by
  obtain ⟨A, c, -, -, hc⟩ := h
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 hc
  exact (SatakeTheory.negatedCrystals _).prop_of_iso i (negatedCrystals_chainSheaves hL hG e c)

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hH : HopfAlgebra.IsReductive k H)
  (hS : IsSatakeMap P Pd η S)

include hL hH hS in
/-- **Maps between unit kernels** are seen where labels agree. -/
theorem IsActionKernelClass.eq_zero_of_transport
    {M N : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (hM : IsActionKernelClass S hG e 1 (sheafClass M.as.as))
    (hN : IsActionKernelClass S hG e 1 (sheafClass N.as.as)) {Y Z : HeckeActionOperad.{u + 1}}
    {f : Y ⟶ Z} (o : mapOperation f ⟶ mapOperation (colourAction n e)) {r : M ⟶ N}
    (hr : (hoPull (deRhamMap (rootedCurveTransport L o))).map r = 0) : r = 0 := by
  have hu {K : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
      (hK : IsActionKernelClass S hG e 1 (sheafClass K.as.as)) : Nonempty
        ((hoPull (deRhamMap (unchangedBundles (colourAction n e)))).obj K ≅
          CoarseFunctor.unitObject _) :=
    Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ _).symm.trans
      ((hK.pullbackClass_unchangedBundles hL hH hS).trans
        (Prestack.sheafClass_structureSheaf _).symm))
  obtain ⟨i⟩ := hu hM
  obtain ⟨j⟩ := hu hN
  have h := hoPull_unchangedBundles_map_eq_zero hH o i j hr
  obtain ⟨α⟩ := nonempty_droppedPair_colouredSection (L := L) n e
  have := (isPointEquivalence_droppedPair (L := L) n e).isEquivalence_hoPull
  have h' : (hoPull (deRhamMap (colouredSection L n e))).map r = 0 := by
    refine (hoPull (deRhamMap (droppedPair n e))).map_eq_zero_iff.1
      ((hoPull_comp_map_eq_zero_iff _ _).1 ((hoPull_map_eq_zero_iff_of_hom α).2
        ((hoPull_comp_map_eq_zero_iff _ _).2 ?_)))
    exact (congrArg (hoPull (deRhamMap _)).map h).trans (Functor.map_zero _ _ _)
  exact (bijective_hoPullback_colouredSection χ hχ hG n e (hM.zeroOver_unit hL hH hS)
    (hM.negatedCrystals hL) (hN.negatedCrystals hL)).1 (h'.trans (Functor.map_zero _ _ _).symm)

end MainEquivalence

end

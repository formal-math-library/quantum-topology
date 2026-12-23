import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleRead
import Canon.Lemmas.MainEquivalence.Families.Proofs.StartBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects

/-!
# Crystals on bundles with points, read on bundles with points

A crystal on bundles with a root and `n` points of the curve is a sheaf on the automorphic spaces of
the module with `n` labels.  Its reading on bundles with points is its inverse image along the
bundles at the start of chains without modifications.

## Main definitions and results

* `SatakeTheory.MainEquivalence.alonePoints`: the points over the identity of the module.
* `SatakeTheory.MainEquivalence.alonePoints_snd`: they are the points of the readings.
* `SatakeTheory.MainEquivalence.exists_startSection`: the readings of crystals.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
open SatakeTheory.ModuleFibre
open Simplicial
open LanglandsStatement.HeckeActionOperad (moduleObject)
open DerivedGeometry.ClassicalPrestack (deRhamMap classicalPoints)

namespace SatakeTheory.MainEquivalence

/-- Inverse images of sheaves are those of their sections. -/
theorem underlyingMap_sectionsPullback {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (f : Y ⟶ Z) : underlyingMap (sectionsPullback (moduleFamilyProj k) (Prestack.dgPointsMap f)
      (Prestack.dgPointsMap_algebra f)) (sectionsPullback_proj _ _ _) =
    Prestack.underlyingPullback f :=
  rfl

/-- The chains of objects at one parameter. -/
theorem lift_const_parameterChains {k : Type u} [CommRing k] (P : ClassicalPrestack k)
    {I : Type (u + 1)} [Category.{0} I] (i : I) {C : Type (u + 1)} [Category.{u} C]
    (Φ : I × P.obj ⥤ C) :
    lift (SSet.const (nerveEquiv.symm i)) (𝟙 _) ≫ parameterChains Φ = classicalPoints P ≫
      nerveMap (Functor.prod' ((Functor.const _).obj i) (𝟭 _) ⋙ Φ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let c : ComposableArrows P.obj d.unop.len := (classicalPoints P).app d x
  let o : ComposableArrows I d.unop.len := (SSet.const (nerveEquiv.symm i) :
    (Prestack.dgPoints P.deRham : SSet.{u + 1}) ⟶ nerve _).app d x
  have e : Functor.prod' o c = c ⋙ Functor.prod' ((Functor.const _).obj i) (𝟭 _) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  exact congrArg (· ⋙ Φ) e

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}

section

variable [IsProper X.hom] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ)

/-- Bundles with points as points over the identity of the module. -/
def alonePoints : (Prestack.dgPoints (rootedTuples L n).deRham : SSet.{u + 1}) ⟶
    operationPoints (globalOperations χ hχ)
      (ModuleOperation.toOperation.obj (identityOperation (moduleObject.{u + 1} n))) :=
  Prestack.dgPointsMap (deRhamMap ((aloneChains L n).comp (curveInclusion χ hχ
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) _))) ≫
      (chainSpaceIso hG _).hom

/-- Their bundles are those at the start. -/
theorem alonePoints_operationMap : alonePoints hG n ≫ operationMap hG (startFunctor L _) =
    Prestack.dgPointsMap (deRhamMap (aloneStart L n)) := by
  rw [alonePoints, Category.assoc, chainSpaceIso_hom_operationMap]
  rfl

end

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ)

/-- The identity of the module with its own labels. -/
@[reducible] def aloneOperation (n : ℕ) : BaseSlots.Operations.{u} (Fin n) :=
  InfinityCat.Operation.identity (π := BaseSlots.forget.{u} (Fin n) ⋙ HeckeActionOperad.toFinPtd)
    (BaseSlots.moduleAlone n) (tuplePosition.{u} n)

/-- The chains at the identity of the module. -/
theorem chains_aloneOperation : Functor.prod' ((Functor.const _).obj (aloneOperation.{u} n))
      (𝟭 (rootedTuples L n).obj) ⋙ BaseSlots.chains hH χ hχ n =
    (aloneTuples L n ⋙ IdleTuple.chains L) ⋙ Collage.inclLeft := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y g => ?_
  · exact (rfl : (.left ((aloneTuples L n).obj x).chain : HeckeChain χ hχ) = _)
  · exact heq_of_eq (rfl : (IdleTuple.chains L).map ((aloneTuples L n).map g) = _)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
theorem alonePoints_algebra : alonePoints hG n ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
    Prestack.dgPoints.algebra (rootedTuples L n).deRham := by
  have h := fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG)
        (ModuleOperation.toOperation.obj (identityOperation (moduleObject.{u + 1} n)))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Prestack.dgPointsMap_algebra _))

/-- **They are the points at the identity of the module.** -/
theorem alonePoints_snd : alonePoints hG n ≫ pullback.snd _ _ =
    lift (SSet.const (nerveEquiv.symm (aloneOperation.{u} n))) (𝟙 _) ≫
      BaseSlots.points hH χ hχ n := by
  have h := alonePoints_algebra hG n
  have h' : (lift (SSet.const (nerveEquiv.symm (aloneOperation.{u} n))) (𝟙 _) ≫
      BaseSlots.points hH χ hχ n) ≫ pullback.snd _ _ =
        Prestack.dgPoints.algebra (rootedTuples L n).deRham := by
    rw [Category.assoc, chainPoints_algebra, lift_snd_assoc, Category.id_comp]
  refine pullback.hom_ext (points_hom_ext (isPullback_globalChains χ hχ) ?_ ?_ ?_) ?_
  · have h₁ := DisjointAction.fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
        (leftFibrations_globalPoints hG)
          (ModuleOperation.toOperation.obj (identityOperation (moduleObject.{u + 1} n)))
    have h₂ := chainPoints_chains (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ n)
    simp only [Category.assoc] at h₁ h₂ ⊢
    refine ((congrArg (_ ≫ ·) h₁).trans ?_).trans (congrArg (_ ≫ ·) h₂).symm
    rw [← Category.assoc, ClassicalPrestack.dgPointsMap_classicalPoints, lift_const_parameterChains,
      chains_aloneOperation]
    rfl
  · have h₁ := chainPoints_operation (isPullback_globalChains χ hχ)
      (BaseSlots.chains_comp hH χ hχ n)
    have h₂ : alonePoints hG n ≫ pullback.snd _ _ ≫ globalOperations χ hχ = SSet.const
        (nerveEquiv.symm (ModuleOperation.toOperation.obj
          (identityOperation (moduleObject.{u + 1} n)))) :=
      (congrArg (_ ≫ ·) pullback.condition.symm).trans ((congrArg (_ ≫ ·)
        (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    simp only [Category.assoc] at h₁ h₂ ⊢
    refine h₂.trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₁).symm)
    rw [lift_fst_assoc]
    exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.const_comp _ _).symm
  · have h₁ := congrArg (· ≫ toAnimated k) (h.trans h'.symm)
    simp only [Category.assoc] at h₁ ⊢
    rw [pullback.condition]
    exact h₁
  · exact (Category.assoc _ _ _).trans (h.trans h'.symm)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
theorem tupleSections_toFamily : tupleSections hG n ≫ toFamily (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple n) =
    correspondenceFamily.ofSections (X := moduleObject.{u + 1} n)
      (fun s => (eq_tuplePosition s).symm) (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (Prestack.dgPoints.algebra (rootedTuples L n).deRham)
      (operationMap hG (startFunctor L (identityOperation (moduleObject n))))
      (operationMap_algebra hG _) := by
  have h := congrArg (· ≫ (fibre _ _).ι) (tupleSections_toFibre hG n)
  exact h

/-- **Crystals on bundles with points** are read as their inverse images. -/
theorem exists_startSection :
    ∃ s : (Prestack.QCoh (rootedTuples L n).deRham : SSet.{u + 1}) ⟶
        pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ),
      s ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (BaseSlots.moduleAlone n)) ∧
      s ≫ pullback.snd _ _ = tupleSections hG n ≫ toFamily (globalOperations χ hχ)
        (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple n) ∧
      s ≫ bundleReading hH χ hχ n = Prestack.underlyingPullback (deRhamMap (aloneStart L n)) ≫
        constantFamily.ofSections _ (moduleFamilyProj k) := by
  let v : nerve (BaseSlots.{u} (Fin n)) _⦋0⦌ := nerveEquiv.symm (BaseSlots.moduleAlone n)
  have hs : SSet.const v ≫ nerveMap (BaseSlots.forget.{u} (Fin n)) =
      (tupleSections hG n ≫ toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (moduleTuple n)) ≫ globalProjection χ hχ := by
    have ht : toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (moduleTuple n) ≫ globalProjection χ hχ = SSet.const (ModuleFibre.moduleTuple.{u} n) :=
      (congrArg (toFibre (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (moduleTuple n) ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ht).trans (SSet.comp_const _ _))).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let s := pullback.lift (SSet.const v) _ hs
  have hs' : s ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  refine ⟨s, pullback.lift_fst _ _ _, hs', ?_⟩
  have key := ofSections_familyReading (p := moduleFamilyProj k) (π := HeckeActionOperad.toFinPtd)
    (Ψ := BaseSlots.forget.{u} (Fin n)) (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (a := BaseSlots.points hH χ hχ n) (b := Prestack.dgPoints.algebra (rootedTuples L n).deRham)
    (c := Prestack.dgPoints.algebra (rootedTuples L n).deRham)
    (chainPoints_operation _ (BaseSlots.chains_comp hH χ hχ n))
    (chainPoints_algebra _ (BaseSlots.chains_comp hH χ hχ n)) (d := BaseSlots.moduleAlone n)
    (r := tuplePosition.{u} n) (fun s => (eq_tuplePosition s).symm)
    (ζ := operationMap hG (startFunctor L (identityOperation (moduleObject n))))
    (operationMap_algebra hG _) (f := Prestack.dgPointsMap (deRhamMap (aloneStart L n)))
    (Prestack.dgPointsMap_algebra _)
    (z := alonePoints hG n) (alonePoints_snd hH hG n) (alonePoints_operationMap hG n)
    (s := s) (pullback.lift_fst _ _ _) (hs'.trans (tupleSections_toFamily hG n))
  exact key.trans (congrArg (· ≫ constantFamily.ofSections _ (moduleFamilyProj k))
    (underlyingMap_sectionsPullback _))

end SatakeTheory.MainEquivalence

end

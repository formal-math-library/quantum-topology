import Canon.Lemmas.MainEquivalence.Exchange.Proofs.HalfTwistedIntegrals
import Canon.Lemmas.MainEquivalence.Families.Proofs.LabelledSheaves
import Canon.Lemmas.MainEquivalence.Families.Proofs.StartSections
import Canon.Lemmas.MainEquivalence.Transformations.Crystals

/-!
# Half-twisted crystals as modules of a family

Let the half-twisted crystals on bundles with `n` points map to the fibre of a family of sheaves on
automorphic spaces over the module with `n` labels, as the sheaves that they are.  The readings of
these modules on bundles with points are the crystals, at the start of chains.

## Main definitions and results

* `SatakeTheory.MainEquivalence.crystalsAtStart`: half-twisted crystals at the start of chains.
* `SatakeTheory.MainEquivalence.crystalsAtStartIso`: they are the given crystals.
* `SatakeTheory.MainEquivalence.crystalModules_read`: the readings.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor InfinityCat.Operators
open SatakeTheory.ModuleFibre
open Simplicial
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open DerivedGeometry.ClassicalPrestack (deRhamMap crystalFunctor)
open DerivedGeometry.Prestack (sheafPullback)

namespace SatakeTheory.MainEquivalence

/-- The inverse image along the identity. -/
theorem crystalFunctor_obj_id {k : Type u} [Field k] [CharZero k] (Y : ClassicalPrestack k) :
    (crystalFunctor Y Y).obj (BasedFunctor.id _) = 𝟭 _ := by
  have h : Prestack.underlyingPullback (deRhamMap (BasedFunctor.id Y.toBasedCategory)) = 𝟙 _ :=
    (congrArg Prestack.underlyingPullback
      (rfl : deRhamMap (BasedFunctor.id Y.toBasedCategory) = 𝟙 _)).trans
        (Prestack.underlyingPullback_id Y.deRham)
  exact (congrArg (fun f : _ ⟶ _ => (hoFunctor.map f).toFunctor) h).trans
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))

/-- Isomorphic morphisms to a prestack have isomorphic inverse images of crystals. -/
def crystalIso {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k}
    {F : Y.toBasedCategory ⥤ᵇ Y.toBasedCategory} (τ : BasedFunctor.id _ ⟶ F) [IsIso τ] :
    𝟭 (StableHomotopy (Prestack.isStableCategory_qcoh Y.deRham)) ≅
      sheafPullback (deRhamMap F) :=
  eqToIso (crystalFunctor_obj_id Y).symm ≪≫ (crystalFunctor Y Y).mapIso (asIso τ)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- Half-twisted crystals on bundles with points, on the bundles at the start of their chains. -/
@[reducible] def crystalsAtStart : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⥤
      sheafColours (rootedTuples L n).deRham :=
  ofHalfTwistedProd L _ ⋙ sheafPullback (deRhamMap (aloneStart L n)) ⋙ toSheafColours _

/-- **They are the given crystals.** -/
def crystalsAtStartIso : ofHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⋙
    toSheafColours (rootedTuples L n).deRham ≅ crystalsAtStart L n :=
  Functor.isoWhiskerLeft (ofHalfTwistedProd L _) ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (crystalIso (toAloneStart L n)) _)

section Family

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)
  {F : Q ⟶ globalHeckeSheaves χ hχ} (hF : F ≫ globalProjection χ hχ = q)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {c : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre q (nerveEquiv.symm (moduleObject.{u + 1} n))}

variable (c) in
/-- Crystals in the fibre over the module, on homotopy categories. -/
def crystalModules : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⥤
    (indexFunctor q).Fiber (moduleObject.{u + 1} n) :=
  mapHo c ⋙ fibreToFiber q (nerveEquiv.symm (moduleObject.{u + 1} n))

/-- **Their readings** are the crystals at the start. -/
theorem crystalModules_read [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hc : c ≫ (fibre _ _).ι ≫ F = (halfTwistedProd L _).ι ≫ tupleSections hG n ≫
      toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple n)) :
    BaseChange.lift (BaseSlots.forget (Fin n)) (indexFunctor q)
        ((Functor.const _).obj (BaseSlots.moduleAlone n))
          (crystalModules c ⋙ Functor.Fiber.fiberInclusion)
            (fun f => ((crystalModules c).map f).2) ⋙ readBundles hH hq hF n =
      crystalsAtStart L n ⋙ Functor.Fiber.fiberInclusion ⋙ (homotopyMap
        (C := Prestack.qcohMonoidal hm (rootedTuples L n).deRham)
        (D := valueTuples hm (rootedTuples L n).deRham)
          (isSymMonFunctor_toPointwise hm _)).functor := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_startSection hH hG n
  let v : nerve (BaseSlots.{u} (Fin n)) _⦋0⦌ := nerveEquiv.symm (BaseSlots.moduleAlone n)
  have hv : SSet.const v ≫ nerveMap (BaseSlots.forget.{u} (Fin n)) =
      (c ≫ (fibre q (nerveEquiv.symm (moduleObject.{u + 1} n))).ι) ≫ q := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let t := pullback.lift (SSet.const v) _ hv
  have ht₁ : t ≫ pullback.fst _ _ = SSet.const v := pullback.lift_fst _ _ _
  have ht₂ : t ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have ht : t ≫ sheavesWithLabels hF n = (halfTwistedProd L _).ι ≫ s := by
    have k₁ : sheavesWithLabels hF n ≫ pullback.fst _ _ = pullback.fst _ _ :=
      pullback.lift_fst _ _ _
    have k₂ : sheavesWithLabels hF n ≫ pullback.snd _ _ = pullback.snd _ _ ≫ F :=
      pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) k₁).trans (ht₁.trans
        ((SSet.comp_const _ _).symm.trans ((congrArg (_ ≫ ·) h₁.symm).trans
          (Category.assoc _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) k₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) ht₂).trans
          ((Category.assoc _ _ _).trans (hc.trans
            ((congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm))))))
  have e₁ : BaseChange.lift (BaseSlots.forget (Fin n)) (indexFunctor q)
        ((Functor.const _).obj (BaseSlots.moduleAlone n))
          (crystalModules c ⋙ Functor.Fiber.fiberInclusion)
            (fun f => ((crystalModules c).map f).2) ⋙ baseChangeHo _ hq = mapHo t := by
    refine comp_baseChangeHo _ hq ?_ ?_
    · exact ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor ht₁).trans
        (indexFunctor_const _))).symm
    · exact ((mapHo_comp _ _).symm.trans ((congrArg mapHo ht₂).trans (mapHo_comp _ _))).symm
  refine (congrArg (· ⋙ mapHo (sheavesWithLabels hF n ≫ bundleReading hH χ hχ n)) e₁).trans ?_
  have h₄ := (exists_constantTuples hm.1
    (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2
      (Prestack.dgPoints.algebra (rootedTuples L n).deRham)
  have e₂ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ bundleReading hH χ hχ n) ht).trans
    ((Category.assoc _ _ _).trans (congrArg ((halfTwistedProd L _).ι ≫ ·)
      (h₃.trans (congrArg (Prestack.underlyingPullback (deRhamMap (aloneStart L n)) ≫ ·)
        h₄.symm)))))
  refine ((mapHo_comp _ _).symm.trans (congrArg mapHo e₂)).trans ?_
  refine ((mapHo_comp _ _).trans (congrArg (mapHo (halfTwistedProd L _).ι ⋙ ·)
    ((mapHo_comp _ _).trans (congrArg
      (mapHo (Prestack.underlyingPullback (deRhamMap (aloneStart L n))) ⋙ ·)
        (mapHo_comp _ _))))).trans ?_
  rfl

end Family

end SatakeTheory.MainEquivalence

end

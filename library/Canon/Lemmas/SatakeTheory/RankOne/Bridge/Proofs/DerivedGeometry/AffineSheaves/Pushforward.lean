import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.InfinityCat.GeneratorTransport
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.InfinityCat.Operators.ExteriorFactor
import Canon.Lemmas.InfinityCat.Operators.ProjectionUnitGenerated
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.DGCategoriesOverVect
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated

/-!
# Sheaves on affine prestacks and their pushforward

Quasi-coherent sheaves on a prestack with a strongly initial dg point, such as the point or the
spectrum of an animated algebra, are the modules over the algebra of that dg point.  So over a
field of characteristic zero they form a compactly generated stable presentably symmetric monoidal
infinity-category whose unit is a compact generator.  Pullback along a map of two such prestacks
sends the shifts of the unit to the shifts of the unit, so it has a right adjoint, and every right
adjoint preserves small colimits, is conservative and satisfies the projection formula
(Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1 and I.3.2).

## Main results

* `DerivedGeometry.Prestack.forall_of_isUnitObject_of_closed`: the unit generates.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

namespace Prestack

open _root_.DerivedGeometry.Prestack

omit [CharZero k] in
/-- The point has a strongly initial dg point. -/
theorem exists_isStronglyInitial_point :
    ∃ y : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y :=
  ⟨groundPoint k, (isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point
    (groundPoint k)).1 (isStronglyInitial_groundSemifree k)⟩

variable [Quasicategory (DGAlgebra k)] {X Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- Sheaves on a prestack with a strongly initial dg point are the modules over a semifree
algebra, the units corresponding. -/
theorem exists_equivalence_moduleCategory (hy : IsStronglyInitial y) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (e : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R),
      IsEquivalence e ∧ ∀ z,
        (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsUnitObject z →
          Nonempty (hoObj (e.app _ z) ≅ hoObj (unitObject R)) := by
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : algebraVertex R = v)
      (E : (QCohTensor Y : SSet.{u + 1}) ⟶ DerivedGeometry.Mod v)
      (hE : IsSymMonFunctor (qcohProj Y) (modProj v) E),
      IsEquivalence (InfinityCat.underlyingMap E hE.1) →
      ∃ e : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R,
        IsEquivalence e ∧ ∀ z, (qcohMonoidal hq Y).IsUnitObject z →
          Nonempty (hoObj (e.app _ z) ≅ hoObj (unitObject R)) := by
    rintro v rfl E hE he
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
    refine ⟨InfinityCat.underlyingMap E hE.1, he, fun z hz => ?_⟩
    have := Operators.isEquivalence_underlyingToColours D
    obtain ⟨i⟩ := Operators.nonempty_iso_unit_map (C := qcohMonoidal hq Y) (D := D) hE hz
    obtain ⟨j⟩ := Operators.nonempty_objColour_iso_unit
      (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R))
    exact ⟨(Operators.underlyingToColours D).preimageIso
      (X := Truncated.HomotopyCategory.mk _) (Y := Truncated.HomotopyCategory.mk _) (i ≪≫ j.symm)⟩
  have hE := isSymMonFunctor_evaluation hq Y y
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    hR ▸ quasicategory_moduleCategory R
  obtain ⟨e, he, hι⟩ := exists_isEquivalence_of_isStronglyInitial hq.1 Y hy
  have heq : e = InfinityCat.underlyingMap (Prestack.evaluation Y y) hE.1 :=
    (cancel_mono (underlying _).ι).1 (hι.trans (underlyingMap_ι _ _).symm)
  exact ⟨R, key _ hR (Prestack.evaluation Y y) hE (heq ▸ he)⟩

/-- Sheaves on a prestack with a strongly initial dg point form a compactly generated
infinity-category. -/
theorem isCompactlyGenerated_of_isStronglyInitial (hy : IsStronglyInitial y) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}) := by
  obtain ⟨R, e, he, -⟩ := exists_equivalence_moduleCategory hy
  have := he.1
  have := he.2.1
  obtain ⟨hR, hP⟩ := isPresentable_moduleCategory R
  obtain ⟨hc, hl, -⟩ := (he.isPresentable_iff).2 hP
  have := isEquivalence_hoFunctor_map he
  let U : ℤ → (moduleCategory R) _⦋0⦌ := fun n =>
    moduleObject R ((SemifreeModule.unit R.1.obj).shift n)
  choose s hs using fun n => Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map e).toFunctor.objPreimage (hoObj (U n)))
  have hiso : ∀ n, Nonempty (hoObj (e.app _ (s n)) ≅ hoObj (U n)) := fun n =>
    ⟨eqToIso (congrArg (hoFunctor.map e).toFunctor.obj (hs n)) ≪≫
      (hoFunctor.map e).toFunctor.objObjPreimageIso (hoObj (U n))⟩
  have : Small.{u} (Set.range s) := inferInstance
  refine @isCompactlyGenerated_of_detecting _ _ hc hl (Set.range s) this ?_
    (he.detectsInvertible (detectsInvertible_unitShifts R) ?_)
  · rintro _ ⟨n, rfl⟩
    obtain ⟨i⟩ := hiso n
    exact (he.isCardinalCompact_iff _ _).1 (isCardinalCompact_of_retract
      ⟨i.hom, i.inv, i.hom_inv_id⟩ (isCardinalCompact_shift_unit R n))
  · rintro _ ⟨n, rfl⟩
    exact ⟨s n, ⟨n, rfl⟩, hiso n⟩

/-- The unit sheaves on a prestack with a strongly initial dg point are compact. -/
theorem isCardinalCompact_unit_of_isStronglyInitial (hy : IsStronglyInitial y)
    {z : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hz : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsUnitObject z) :
    SSet.IsCardinalCompact.{u} ℵ₀ z := by
  obtain ⟨R, e, he, hu⟩ := exists_equivalence_moduleCategory hy
  have := he.2.1
  obtain ⟨i⟩ := hu z hz
  exact (he.isCardinalCompact_iff _ _).1
    (isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (isCardinalCompact_unitObject R))

/-- **The unit generates.**  A property of the sheaves on a prestack with a strongly initial dg
point that holds at a unit and is closed under small colimits and fibres holds at all of them. -/
theorem forall_of_isUnitObject_of_closed (hy : IsStronglyInitial y)
    {z₀ : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsUnitObject z₀)
    (P : (QCoh Y : SSet.{u + 1}) _⦋0⦌ → Prop) (h0 : P z₀)
    (hcolim : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (p : K ⟶ (QCoh Y : SSet.{u + 1})) (c : (coconeSpace p) _⦋0⦌),
        (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (coconeApex c))
    (hfib : ∀ (a b z w : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (f'' : Edge a z) (g : Edge z w)
      (g'' : Edge a b) (f : Edge b w) (h : Edge a w) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), SSet.IsZeroVertex (QCoh Y : SSet.{u + 1}) z →
        SSet.IsPullbackSquare τ₁ τ₂ → P b → P w → P a)
    (a : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : P a := by
  obtain ⟨R, e, he, hu⟩ := exists_equivalence_moduleCategory hy
  obtain ⟨hQ, hM, G, h₁, h₂⟩ := id he
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨i⟩ := hu z₀ hz₀
  exact IsEquivalence.forall_of_generator ⟨hM, hQ, e, h₂.symm, h₁.symm⟩
    ((hoFunctor.map G).toFunctor.mapIso i.symm ≪≫ (η.app (hoObj z₀)).symm)
    (forall_of_unitObject_of_closed R (isCardinalCompact_shift_unit R)
      (detectsInvertible_unitShifts R)) P h0 hcolim hfib a

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

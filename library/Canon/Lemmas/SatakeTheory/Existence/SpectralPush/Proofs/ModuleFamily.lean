import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.TransportConservative
import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleDualisable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.DerivedGeometry.ModulePerfectCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.PerfectSheaves
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.FurtherTheory.InfinityCat.GeneratorEquivalence
import Canon.Lemmas.InfinityCat.FamilySheaves.ModuleFamily
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable

/-!
# The modules over semifree dg algebras are a family of modules

The members of the family are the modules over an algebra.  Over affine parameters the sheaves of
the family are the modules over one algebra, so that the unit is a compact generator.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, arXiv:0805.0157,
Section 3.

## Main results

* `SatakeTheory.isModuleFamily_moduleFamilyProj`: the family of modules.
* `SatakeTheory.isCompactGenerator_unit_moduleFamily`: the unit generates.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

open FamilySheaves

variable (k : Type u) [Field k] [CharZero k]

/-- **The modules over semifree commutative dg algebras form a family of modules.** -/
theorem isModuleFamily_moduleFamilyProj : IsModuleFamily (moduleFamilyProj k) where
  family := isCoCartesianFamily_moduleFamilyProj k
  compactlyGenerated s := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
    obtain ⟨hR, hc, hl, -⟩ := exists_isPresentable_moduleCategory R
    exact isCompactlyGenerated_of_detecting (C := moduleCategory R) hc hl
      (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
      (Set.forall_mem_range.2 (isCardinalCompact_shift_unit R)) (detectsInvertible_unitShifts R)
  dualisable s x hx := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
    obtain ⟨M, hM⟩ := exists_eq_moduleObject x
    subst hM
    obtain ⟨_, _, _, _, _, φ, -, hdist⟩ := InfinityFoundations.exists_isTriangulated_hoFunctor
      (moduleCategory R) (isStableCategory_moduleCategory R)
    exact SemifreeModule.IsRetractOfFinite.isDualisable
      ((isCardinalCompact_moduleObject_iff φ hdist M).1 hx)
  stable s := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
    exact isStableCategory_moduleCategory R
  tensor s K hK := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
    exact isCompatibleWithColimitsOfShape_modProj R K hK
  adjunction f hs ht := by
    obtain ⟨F, G, hF, ⟨adj⟩, hG⟩ := exists_adjunction_transport_moduleOne f hs ht
    exact ⟨F, G, hF, ⟨adj⟩, hG, isConservative_of_adjunction_transport f hF adj⟩
  cartesian e x hx := exists_cartesianEdge_moduleOneProj e x hx
  baseChange zz :=
    isCartesianEdge_end_of_isPushoutSquare (isCoCartesianFibration_moduleFamilyProj k) zz

/-- An object that an equivalence carries to a compact generator is one. -/
theorem isCompactGenerator_of_isEquivalence_app {X Y : SSet.{u + 1}} {E : X ⟶ Y}
    (hE : InfinityCat.IsEquivalence E) {x : X _⦋0⦌} {y : Y _⦋0⦌} (i : hoObj (E.app _ x) ≅ hoObj y)
    (hy : IsCompactGenerator.{u} y) : IsCompactGenerator.{u} x := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := hE
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  exact FurtherTheory.isCompactGenerator_of_isEquivalence ⟨hY, hX, E, h₂.symm, h₁.symm⟩
    ((hoFunctor.map G).toFunctor.mapIso i.symm ≪≫ (η.app (hoObj x)).symm) hy

variable [Quasicategory (DGAlgebra k)]

/-- **The unit of the modules over affine parameters is a compact generator.** -/
theorem isCompactGenerator_unit_moduleFamily {U : SSet.{u + 1}} [Quasicategory U]
    (v : U ⟶ DGAlgebra k) {c : U _⦋0⦌} (hc : IsStronglyInitial c)
    {e : (underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family v)).obj _⦋0⦌}
    (he : (sheaves (isModuleFamily_moduleFamilyProj k).family v).IsUnitObject e) :
    IsCompactGenerator.{u} e := by
  have hp := isModuleFamily_moduleFamilyProj k
  have hE := hp.isEquivalence_evaluation v hc
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq (v.app _ c)
  have hg : ∀ s, algebraVertex R = s → ∃ y : (underlying (familyFibreProj (moduleFamilyProj k) s) :
      SSet.{u + 1}) _⦋0⦌, (⟨_, familyFibreProj (moduleFamilyProj k) s, hp.family.2 s⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1}).IsUnitObject y ∧ IsCompactGenerator.{u} y := by
    rintro _ rfl
    have h : IsCompactGenerator.{u} (C := moduleCategory R) (unitObject R) :=
      ⟨isCardinalCompact_unitObject R, forall_of_unitObject_of_closed R
        (isCardinalCompact_shift_unit R) (detectsInvertible_unitShifts R)⟩
    exact ⟨unitObject R, isUnitObject_unitObject R _, h⟩
  obtain ⟨y, hy, hyg⟩ := hg _ hR
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
    (C := sheaves hp.family v)
    (D := ⟨_, familyFibreProj (moduleFamilyProj k) (v.app _ c), hp.family.2 _⟩)
    (isSymMonFunctor_evaluation hp.family v c) he hy
  exact isCompactGenerator_of_isEquivalence_app hE i hyg

end SatakeTheory

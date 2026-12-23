import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScalarMaps
import Canon.Lemmas.SatakeTheory.Unique.Scalars.UnitScalars

/-!
# Scalars are given by the unit over a base colour

In a family of sheaves multiplication by a scalar on an object over one step is given by the same
scalar on the unit over the base colour.

## Main results

* `SatakeTheory.scalarMap_comp_of_isHomLift`: multiplication by scalars and a map over an operator.
* `SatakeTheory.isUnitScalar_scalarMap`: scalars over one step.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement
  FactorisationOperad
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section Operators

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {k : Type u} [CommRing k]
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}

variable {x y : ((truncation 2).obj (correspondenceFamily ω β
  (moduleFamilyProj k))).HomotopyCategory}

/-- Multiplication by scalars lies over the identity. -/
theorem isHomLift_id_scalarMap {R : O} (hx : (indexFunctor
      (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj x = R) (c) :
    (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (𝟙 R)
      (scalarMap x c) := by
  subst hx
  rw [← indexFunctor_map_scalarMap x c]
  infer_instance

/-- Multiplication by scalars commutes with a map over a given operator. -/
theorem scalarMap_comp_of_isHomLift {R S : O} (f : R ⟶ S) (φ : x ⟶ y)
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    {s t : ℕ → k} (h : ∀ j, pushScalars (InfinityCat.positionMap π f) (fun i => s i) j = t j) :
    scalarMap x (fun i => s i) ≫ φ = φ ≫ scalarMap y fun j => t j := by
  subst_hom_lift (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))) f φ
  rw [scalarMap_comp]
  exact congrArg (φ ≫ scalarMap y ·) (funext h)

end Operators

variable {k : Type u} [CommRing k]

/-- Scalars at two positions over one. -/
theorem pushScalars_two (f : Fin 2 → Option (Fin 1)) (s : ℕ → k) (j : Fin 1) :
    pushScalars f (fun i => s i) j =
      (if f 0 = some 0 then s 0 else 1) * (if f 1 = some 0 then s 1 else 1) := by
  obtain rfl := Subsingleton.elim j 0
  exact (Finset.prod_filter _ _).trans (Fin.prod_univ_two _)

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}

/-- **Multiplication by a scalar is given by the unit** over the base colour. -/
theorem isUnitScalar_scalarMap
    (hP : HasTuples (indexFunctor
      (correspondenceFamily.proj (π := toFinPtd) ω β (moduleFamilyProj k))))
    {E B x : ((truncation 2).obj
      (correspondenceFamily (π := toFinPtd) ω β (moduleFamilyProj k))).HomotopyCategory}
    (η : E ⟶ B)
    (hη : Functor.IsStronglyCocartesian (indexFunctor
      (correspondenceFamily.proj (π := toFinPtd) ω β (moduleFamilyProj k))) BesideStep.add η)
    (hx : (indexFunctor
      (correspondenceFamily.proj (π := toFinPtd) ω β (moduleFamilyProj k))).obj x = steps 1)
    (c : k) :
    IsUnitScalar (indexFunctor
        (correspondenceFamily.proj (π := toFinPtd) ω β (moduleFamilyProj k))) η
      (scalarMap B fun _ => c) (scalarMap x fun _ => c) := by
  obtain ⟨d⟩ := exists_besideUnit hP η hx
  have h₀ := d.isStronglyCocartesian_base
  have h₁ := d.isStronglyCocartesian_self
  have h₂ := d.isHomLift_act
  let s : ℕ → k := fun i => if i = 0 then c else 1
  refine ⟨d, scalarMap d.pair fun i => s i,
    isHomLift_id_scalarMap (IsHomLift.domain_eq _ BesideStep.base d.base) _,
    scalarMap_comp_of_isHomLift BesideStep.base d.base (s := s)
      (t := fun _ => c) fun j => (pushScalars_two _ s j).trans ?_, ?_,
    scalarMap_comp_of_isHomLift BesideStep.act d.act (s := s) (t := fun _ => c) fun j =>
      (pushScalars_two _ s j).trans
        ((congrArg₂ (· * ·) (if_pos rfl) (if_pos rfl)).trans (mul_one c))⟩
  · refine (congrArg₂ (· * ·) (if_pos (positionIndex_self (0 : Fin 2) 0)) (if_neg ?_)).trans
      (mul_one c)
    exact fun h => absurd (eq_of_positionIndex (b := (0 : Fin 2)) (a := 1) (c := 0) h) (by decide)
  · refine (scalarMap_comp_of_isHomLift BesideStep.step d.self (s := s)
      (t := fun _ => 1) fun j => (pushScalars_two _ s j).trans ?_).trans
        ((congrArg (d.self ≫ ·) (scalarMap_one x)).trans (Category.comp_id _))
    refine (congrArg₂ (· * ·) (if_neg ?_) (if_pos (positionIndex_self (1 : Fin 2) 0))).trans
      (mul_one _)
    exact fun h => absurd (eq_of_positionIndex (b := (1 : Fin 2)) (a := 0) (c := 0) h) (by decide)

end SatakeTheory

import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Group.Torsion
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Endomorphisms that fix an element

The endomorphisms of an object with some property may all fix a non-zero element of a torsion-free
value of one functor that keeps finite coproducts.  Then they all have one value under an additive
map, which is not zero, so their multiples only have the property for one factor.

## Main definitions and results

* `SatakeTheory.HasFixedElement`
* `SatakeTheory.HasFixedElement.exists_additiveMap`
-/

universe u v

open CategoryTheory Limits

namespace SatakeTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor to additive groups that keeps finite coproducts has a torsion-free value with a
non-zero element fixed by the endomorphisms with some property. -/
def HasFixedElement {c : C} (P : (c ⟶ c) → Prop) : Prop :=
  ∃ S : C ⥤ AddCommGrpCat.{u}, PreservesFiniteCoproducts S ∧ IsAddTorsionFree (S.obj c) ∧
    ∃ x : S.obj c, x ≠ 0 ∧ ∀ φ, P φ → S.map φ x = x

namespace HasFixedElement

variable {c : C}

/-- Fewer endomorphisms. -/
theorem mono {P Q : (c ⟶ c) → Prop} (h : HasFixedElement.{u} Q) (hP : ∀ φ, P φ → Q φ) :
    HasFixedElement.{u} P := by
  obtain ⟨S, hS, ht, x, hx, h⟩ := h
  exact ⟨S, hS, ht, x, hx, fun φ hφ => h φ (hP φ hφ)⟩

/-- Endomorphisms with images that fix an element. -/
theorem map (F : C ⥤ D) [PreservesFiniteCoproducts F] {P : (F.obj c ⟶ F.obj c) → Prop}
    (h : HasFixedElement.{u} P) : HasFixedElement.{u} fun φ : c ⟶ c => P (F.map φ) := by
  obtain ⟨S, hS, ht, x, hx, h⟩ := h
  exact ⟨F ⋙ S, comp_preservesFiniteCoproducts F S, ht, x, hx, fun φ hφ => h _ hφ⟩

/-- Images of endomorphisms under an equivalence. -/
theorem of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] {P : (F.obj c ⟶ F.obj c) → Prop}
    (h : HasFixedElement.{u} fun φ : c ⟶ c => P (F.map φ)) : HasFixedElement.{u} P := by
  obtain ⟨S, hS, ht, x, hx, h⟩ := h
  let u := F.asEquivalence.unitIso
  let e := (S.mapIso (u.app c)).addCommGroupIsoToAddEquiv
  have : PreservesFiniteCoproducts F.inv := ⟨fun _ => inferInstance⟩
  refine ⟨F.inv ⋙ S, comp_preservesFiniteCoproducts F.inv S,
    @Function.Injective.isAddTorsionFree _ (S.obj c) _ _ ht e.symm.toAddMonoidHom e.symm.injective,
    e x, (map_ne_zero_iff e e.injective).2 hx, fun φ hφ => ?_⟩
  obtain ⟨γ, rfl⟩ := F.map_surjective φ
  refine (ConcreteCategory.congr_hom ((S.map_comp _ _).symm.trans ((congrArg S.map
    (u.hom.naturality γ).symm).trans (S.map_comp _ _))) x).trans ?_
  exact congrArg e (h γ hφ)

/-- **The endomorphisms have one value** under an additive map. -/
theorem exists_additiveMap [Preadditive C] [HasFiniteBiproducts C] {P : (c ⟶ c) → Prop}
    (h : HasFixedElement.{u} P) : ∃ (M : Type u) (_ : AddCommGroup M) (_ : IsAddTorsionFree M)
      (ψ : (c ⟶ c) →+ M) (y : M), y ≠ 0 ∧ ∀ φ, P φ → ψ φ = y := by
  obtain ⟨S, hS, ht, x, hx, h⟩ := h
  have := additive_of_preservesFiniteCoproducts S hS
  exact ⟨S.obj c, inferInstance, ht, AddMonoidHom.mk' (fun φ => S.map φ x) fun φ ψ => by
    rw [S.map_add]; rfl, x, hx, h⟩

end HasFixedElement

end SatakeTheory

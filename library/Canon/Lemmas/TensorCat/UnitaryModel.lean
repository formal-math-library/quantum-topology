import Canon.Lemmas.CategoryTheory.IsoTransport
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FiniteAbelianSmall
import Canon.Lemmas.TensorCat.ShrinkHomsModule
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.UnitaryTransport
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# Models of a unitary modular category in any universes

A unitary modular category `M` has, for any two universes, a model whose objects form a type of
the first and whose morphisms lie in the second: a unitary modular category `C` and a braided
`ℂ`-linear equivalence `C ⥤ M` that is a unitary monoidal functor
(`TensorCat.exists_unitaryModular_model`).

The isomorphism classes of objects of `M` are indexed by a small type and the spaces of
morphisms are finite-dimensional, so `M` is equivalent to a category `C` with objects and
morphisms in the given universes; the tensor product, the braiding and the dagger are carried
over along the equivalence.  For the structure isomorphisms of the equivalence to be unitary,
the isomorphisms between the objects of `M` and their representatives are chosen unitary:
isomorphic objects are unitarily isomorphic.

## Main definitions

* `TensorCat.inducedEquivalence obj p i`: the equivalence of a category with the full
  subcategory on a family of objects, with a prescribed unit isomorphism.

## Main results

* `TensorCat.exists_isUnitaryModular_of_equivalence`: a `ℂ`-linear category that is equivalent
  to a unitary modular category, by an equivalence whose unit isomorphism is unitary, carries the
  structure of a unitary modular category for which the equivalence is braided and unitary
  monoidal.
* `TensorCat.exists_unitaryModular_model`: the model in any universes.
-/

universe v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u} [Category.{v} E]

/-- The unit of a composite of equivalences is the unit of the first followed by the image
of the unit of the second. -/
theorem _root_.CategoryTheory.Equivalence.trans_unit_app (e : C ≌ D) (f : D ≌ E) (X : C) :
    (e.trans f).unit.app X = e.unit.app X ≫ e.inverse.map (f.unit.app (e.functor.obj X)) := by
  simp only [Functor.id_obj, Functor.comp_obj, Equivalence.unit, Equivalence.trans_unitIso,
    Functor.isoWhiskerRight_trans, Iso.trans_assoc, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.rightUnitor_inv_app, CategoryTheory.Functor.map_id, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.comp_id, Category.id_comp]
  rfl

/-- The inverse of the unit of a composite of equivalences. -/
theorem _root_.CategoryTheory.Equivalence.trans_unitInv_app (e : C ≌ D) (f : D ≌ E) (X : C) :
    (e.trans f).unitInv.app X =
      e.inverse.map (f.unitInv.app (e.functor.obj X)) ≫ e.unitInv.app X := by
  simp only [Functor.comp_obj, Functor.id_obj, Equivalence.unitInv, Equivalence.trans_unitIso,
    Functor.isoWhiskerRight_trans, Iso.trans_assoc, Iso.trans_inv, Functor.isoWhiskerRight_inv,
    Iso.symm_inv, Functor.isoWhiskerLeft_inv, Category.assoc, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    CategoryTheory.Functor.map_id, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  rfl

end Equivalence

section Family

variable {M : Type u₂} [Category.{v₂} M] {ι : Type u} (obj : ι → M) (p : M → ι)
  (i : ∀ X : M, X ≅ obj (p X))

/-- The equivalence of a category `M` with its full subcategory on a family `obj` of objects
that meets every isomorphism class, for a choice `i X : X ≅ obj (p X)` of isomorphisms: the
unit isomorphism of the equivalence is the chosen family `i`. -/
def inducedEquivalence : M ≌ InducedCategory M obj where
  functor :=
    { obj := p
      map := fun {X Y} f => InducedCategory.homMk ((i X).inv ≫ f ≫ (i Y).hom)
      map_id := fun X => by
        apply InducedCategory.hom_ext
        simp
      map_comp := fun f g => by
        apply InducedCategory.hom_ext
        simp }
  inverse := inducedFunctor obj
  unitIso := NatIso.ofComponents i (fun f => by simp)
  counitIso := NatIso.ofComponents (fun j => InducedCategory.isoMk (i (obj j)).symm)
    (fun f => by
      apply InducedCategory.hom_ext
      simp)
  functor_unitIso_comp X := by
    apply InducedCategory.hom_ext
    simp

end Family

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M] [DaggerCategory M] [IsUnitaryModular M]

section Transport

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]

/-- Let `M` be a unitary modular category and `e : M ≌ C` an equivalence with a `ℂ`-linear
category `C` whose inverse functor `C ⥤ M` is additive and linear and whose unit isomorphisms
`X ≅ e⁻¹ (e X)` are unitary.  Then `C`, with the tensor product, the braiding and the dagger
carried over along `e`, is a unitary modular category, and the inverse functor of `e` is braided
and a unitary monoidal functor: it commutes with the daggers and its structure isomorphisms are
unitary. -/
theorem exists_isUnitaryModular_of_equivalence (e : M ≌ C) [e.inverse.Additive]
    [e.inverse.Linear ℂ] (hu : ∀ X : M, dagger (e.unit.app X) = e.unitInv.app X) :
    ∃ (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : IsFusion ℂ C)
      (_ : DaggerCategory C) (_ : IsUnitaryModular C) (_ : e.inverse.Braided),
      IsUnitaryMonoidalFunctor e.inverse := by
  let _ : MonoidalCategory C := Monoidal.transport e
  let _ : BraidedCategory C := Monoidal.Transported.instBraidedCategory e
  let hG : e.inverse.Braided :=
    inferInstanceAs (Monoidal.equivalenceTransported e).inverse.Braided
  let hF : e.functor.Monoidal :=
    letI : e.symm.functor.Monoidal := hG.toMonoidal
    e.symm.inverseMonoidal
  have hFa : e.functor.Additive :=
    haveI : e.symm.functor.Additive := ‹e.inverse.Additive›
    e.symm.inverse_additive
  have hFl : e.functor.Linear ℂ :=
    haveI : e.symm.functor.Additive := ‹e.inverse.Additive›
    haveI : e.symm.functor.Linear ℂ := ‹e.inverse.Linear ℂ›
    e.symm.inverseLinear ℂ
  have hC : IsFusion ℂ C := IsFusion.of_equivalence ℂ e
  let _ : DaggerCategory C := DaggerCategory.transport e.inverse
  -- the structure isomorphisms of the inverse functor are components of the unit
  have hε : dagger (ε e.inverse) = η e.inverse := hu _
  have hμ : ∀ X Y : C, dagger (μ e.inverse X Y) = δ e.inverse X Y := fun X Y => hu _
  have hUM : IsUnitaryModular C := IsUnitaryModular.transport e.inverse hε hμ
  exact ⟨inferInstance, inferInstance, hC, inferInstance, hUM, hG,
    fun _ _ f => DaggerCategory.map_dagger_transport e.inverse f, hμ, hε⟩

end Transport

section Model

attribute [local instance] shrinkHomsSMul shrinkHomsLinear

variable (M) in
/-- **Models in any universes.**  A unitary modular category `M` has, for any universes `u` and
`v`, a model with objects in `Type u` and morphisms in `Type v`: a unitary modular category `C`
and a braided functor `G : C ⥤ M` that is an equivalence of categories, additive, `ℂ`-linear and
a unitary monoidal functor (it commutes with the daggers and its structure isomorphisms are
unitary). -/
theorem exists_unitaryModular_model :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : IsFusion ℂ C)
      (_ : DaggerCategory C) (_ : IsUnitaryModular C) (G : C ⥤ M) (_ : G.Braided),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧ IsUnitaryMonoidalFunctor G := by
  -- a small family of objects that meets every isomorphism class, by unitary isomorphisms
  obtain ⟨ι, obj, hobj⟩ := IsFiniteAbelian.exists_small_family.{_, _, _, u} ℂ M
  have hC : IsCStarPositive M := IsCStarCat.cstarPositive
  choose p hp using hobj
  choose i hi using fun X => exists_unitary_iso_of_isCStarPositive hC (hp X).some
  -- the spaces of morphisms are finite-dimensional, hence small
  have hsmall : LocallySmall.{v} (InducedCategory M obj) := ⟨fun X Y =>
    haveI := IsLocallyFinite.finite_hom (k := ℂ) (obj X) (obj Y)
    haveI := small_of_finite_of_small.{_, _, v} ℂ (obj X ⟶ obj Y)
    small_of_injective InducedCategory.homEquiv.injective⟩
  let e : M ≌ ShrinkHoms.{u} (InducedCategory M obj) :=
    (inducedEquivalence obj p i).trans (ShrinkHoms.equivalence (InducedCategory M obj))
  have hlin : (ShrinkHoms.inverse (InducedCategory M obj)).Linear ℂ :=
    shrinkHoms_inverse_linear ℂ (InducedCategory M obj)
  have hadd : e.inverse.Additive :=
    inferInstanceAs (ShrinkHoms.inverse (InducedCategory M obj) ⋙ inducedFunctor obj).Additive
  have hlin' : e.inverse.Linear ℂ :=
    inferInstanceAs
      ((ShrinkHoms.inverse (InducedCategory M obj) ⋙ inducedFunctor obj).Linear ℂ)
  -- the unit of the equivalence is the chosen family of unitary isomorphisms
  have hu : ∀ X : M, dagger (e.unit.app X) = e.unitInv.app X := by
    intro X
    have h1 : e.unit.app X = (i X).hom := by
      rw [Equivalence.trans_unit_app]
      exact Category.comp_id (i X).hom
    have h2 : e.unitInv.app X = (i X).inv := by
      rw [Equivalence.trans_unitInv_app]
      exact Category.id_comp (i X).inv
    exact (congrArg (fun f => dagger f) h1).trans ((hi X).trans h2.symm)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exists_isUnitaryModular_of_equivalence e hu
  exact ⟨ShrinkHoms.{u} (InducedCategory M obj), inferInstance, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, e.inverse, h6, e.isEquivalence_inverse, hadd, hlin', h7⟩

end Model

end TensorCat

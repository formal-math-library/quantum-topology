import Canon.Other.Proofs.Category.Unitary
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Pulling back unitary structures

A unitary structure pulls back along a fully faithful linear braided functor whose comparison
isomorphisms are unitary.
-/

open CategoryTheory MonoidalCategory ComplexConjugate Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe v v' u u'

namespace MonoidalUnitaryStructure

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  (U : MonoidalUnitaryStructure A)

/-- The dagger of a transport along an equality is the transport back. -/
theorem dagger_eqToHom {X Y : A} (h : X = Y) : U.dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  have e := U.dagger_comp (U.dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at e
  simpa using e.symm

/-- Being each other's adjoints is symmetric. -/
theorem dagger_eq_symm {X Y : A} {f : X ⟶ Y} {g : Y ⟶ X} (h : U.dagger f = g) :
    U.dagger g = f := by
  rw [← h, U.dagger_dagger]

end MonoidalUnitaryStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A unitary structure pulls back along a fully faithful linear braided functor with unitary
comparisons. -/
def UnitaryStructure.comap (V : UnitaryStructure D) (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]
    [F.Additive] [F.Linear ℂ] (hμ : ∀ X Y, V.dagger (μ F X Y) = δ F X Y)
    (hε : V.dagger (ε F) = η F) : UnitaryStructure C where
  dagger f := F.preimage (V.dagger (F.map f))
  dagger_comp f g := F.map_injective (by simp [V.dagger_comp])
  dagger_dagger f := F.map_injective (by simp [V.dagger_dagger])
  dagger_add f g := F.map_injective (by simp [V.dagger_add])
  dagger_smul z f := F.map_injective (by simp [V.dagger_smul])
  eq_zero_of_dagger_comp_self {X Y} f h := by
    refine F.map_injective ?_
    rw [F.map_zero]
    refine V.eq_zero_of_dagger_comp_self _ ?_
    have e := congrArg F.map h
    rwa [F.map_comp, F.map_preimage, F.map_zero] at e
  dagger_tensorHom f g := F.map_injective (by
    have hδ : ∀ X Y, V.dagger (δ F X Y) = μ F X Y := fun X Y => V.dagger_eq_symm (hμ X Y)
    simp only [F.map_preimage, Functor.Monoidal.map_tensor, V.dagger_comp, V.dagger_tensorHom,
      hδ, hμ, Category.assoc])
  dagger_associator X Y Z := F.map_injective (by
    have hδ : ∀ X Y, V.dagger (δ F X Y) = μ F X Y := fun X Y => V.dagger_eq_symm (hμ X Y)
    have hid : ∀ X : D, V.dagger (𝟙 X) = 𝟙 X := fun X => V.dagger_eqToHom rfl
    simp only [F.map_preimage, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, V.dagger_comp, V.dagger_associator, ← tensorHom_id,
      ← id_tensorHom, V.dagger_tensorHom, hid, hδ, hμ, Category.assoc])
  dagger_leftUnitor X := F.map_injective (by
    have hδ : ∀ X Y, V.dagger (δ F X Y) = μ F X Y := fun X Y => V.dagger_eq_symm (hμ X Y)
    have hη : V.dagger (η F) = ε F := V.dagger_eq_symm hε
    have hid : ∀ X : D, V.dagger (𝟙 X) = 𝟙 X := fun X => V.dagger_eqToHom rfl
    simp only [F.map_preimage, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_leftUnitor_inv, V.dagger_comp, V.dagger_leftUnitor, ← tensorHom_id,
      V.dagger_tensorHom, hid, hδ, hη, Category.assoc])
  dagger_rightUnitor X := F.map_injective (by
    have hδ : ∀ X Y, V.dagger (δ F X Y) = μ F X Y := fun X Y => V.dagger_eq_symm (hμ X Y)
    have hη : V.dagger (η F) = ε F := V.dagger_eq_symm hε
    have hid : ∀ X : D, V.dagger (𝟙 X) = 𝟙 X := fun X => V.dagger_eqToHom rfl
    simp only [F.map_preimage, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_rightUnitor_inv, V.dagger_comp, V.dagger_rightUnitor, ← id_tensorHom,
      V.dagger_tensorHom, hid, hδ, hη, Category.assoc])
  dagger_braiding X Y := F.map_injective (by
    have hδ : ∀ X Y, V.dagger (δ F X Y) = μ F X Y := fun X Y => V.dagger_eq_symm (hμ X Y)
    rw [F.map_preimage, Functor.map_braiding, V.dagger_comp, V.dagger_comp, V.dagger_braiding,
      hμ, hδ]
    rw [← IsIso.Iso.inv_hom, ← IsIso.Iso.inv_hom, F.map_inv]
    simp [Functor.map_braiding])

end Canon

end

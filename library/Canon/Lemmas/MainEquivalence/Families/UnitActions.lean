import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Actions through the unit of a linear monoidal category

An algebra that acts on the unit of a linear monoidal category acts on the targets of all linear
monoidal functors, for example through the functions on a base on sheaves over this base.

## Main definitions

* `SatakeTheory.CoarseFunctor.unitAction`: the action.
* `CategoryTheory.Iso.conjAlgHom`: transport along isomorphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Conjugation by an isomorphism of a linear category. -/
def CategoryTheory.Iso.conjAlgHom (k : Type*) {C : Type*} [Field k] [Category* C] [Preadditive C]
    [Linear k C] {X Y : C} (i : X ≅ Y) : End X →ₐ[k] End Y :=
  { i.conj with
    map_one' := map_one i.conj
    map_zero' := by simp [Iso.conj_apply]
    map_add' := fun f g => by
      change i.inv ≫ (f + g) ≫ i.hom = i.inv ≫ f ≫ i.hom + i.inv ≫ g ≫ i.hom
      rw [Preadditive.add_comp, Preadditive.comp_add]
    commutes' := fun c => by
      change i.inv ≫ (c • 𝟙 _) ≫ i.hom = c • 𝟙 _
      rw [Linear.smul_comp, Linear.comp_smul]
      simp }

namespace SatakeTheory.CoarseFunctor

variable {k C D R : Type*} [Field k] [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [Linear k C] [Linear k D]
  [MonoidalLinear k D] [CommRing R] [Algebra k R]

/-- **An algebra that acts on the unit** of a monoidal category acts on the target of a monoidal
functor. -/
def unitAction (ρ : R →ₐ[k] End (𝟙_ C)) (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] :
    R →ₐ[k] CatCenter D :=
  { (unitCenter D).comp ((mapUnit F).comp ρ.toRingHom) with
    commutes' := fun c => by
      ext X
      change unitScalar (mapUnit F (ρ (algebraMap k R c))) X = c • 𝟙 X
      rw [AlgHom.commutes]
      change unitScalar (mapUnit F (c • 𝟙 _)) X = c • 𝟙 X
      rw [mapUnit_apply, F.map_smul, Linear.smul_comp, Linear.comp_smul, unitScalar,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      simp }

/-- The action, by tensor products with endomorphisms of the unit. -/
theorem unitAction_app [BraidedCategory D] (ρ : R →ₐ[k] End (𝟙_ C)) (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear k] (r : R) (X : D) : (unitAction ρ F r).app X =
      (ρ_ X).inv ≫ X ◁ (ε F ≫ F.map (ρ r) ≫ η F) ≫ (ρ_ X).hom := by
  have h : unitScalar (mapUnit F (ρ r)) (𝟙_ D) = mapUnit F (ρ r) := by
    simp [unitScalar, unitors_equal, unitors_inv_equal]
  change unitScalar (mapUnit F (ρ r)) X = _
  rw [← mapUnit_apply, ← h, whiskerLeft_unitScalar, ← comp_unitScalar, Iso.inv_hom_id_assoc, h]

end SatakeTheory.CoarseFunctor

end

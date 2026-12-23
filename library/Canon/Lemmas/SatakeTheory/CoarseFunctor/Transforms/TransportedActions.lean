import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Actions on isomorphic objects

An algebra that acts on an object of a linear category acts on isomorphic ones.

## Main definitions

* `SatakeTheory.Transforms.transportAction`
-/

open CategoryTheory

namespace SatakeTheory.Transforms

variable {k A C : Type*} [CommRing k] [CommRing A] [Algebra k A] [Category* C] [Preadditive C]
  [Linear k C] {M M' : C}

/-- The action on an isomorphic object. -/
def transportAction (e : M ≅ M') (α : A →ₐ[k] End M) : A →ₐ[k] End M' where
  toFun a := e.inv ≫ α a ≫ e.hom
  map_one' := by simp [End.one_def]
  map_mul' a b := by simp [End.mul_def]
  map_zero' := by
    rw [map_zero]
    exact (congrArg (e.inv ≫ ·) Limits.zero_comp).trans Limits.comp_zero
  map_add' a b := by
    rw [map_add]
    exact (congrArg (e.inv ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  commutes' r := by
    rw [α.commutes]
    change e.inv ≫ (r • 𝟙 M) ≫ e.hom = r • 𝟙 M'
    simp

theorem comp_hom_transportAction (e : M ≅ M') (α : A →ₐ[k] End M) (a : A) :
    α a ≫ e.hom = e.hom ≫ transportAction e α a :=
  (e.hom_inv_id_assoc _).symm

end SatakeTheory.Transforms

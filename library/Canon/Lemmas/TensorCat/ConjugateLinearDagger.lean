import Canon.CategoryTheory.Dagger.Basic
import Canon.TensorCat.Unitary

/-!
# Daggers on complex linear categories are the conjugate-linear daggers

`CategoryTheory.DaggerCategory` is a dagger on any category and `TensorCat.DaggerCategory` a
dagger on a `ℂ`-linear category that acts by conjugate-linear maps.  The second is exactly the
first with this condition, `TensorCat.exists_equiv_daggerCategory`.
-/

universe v u

namespace TensorCat

open CategoryTheory

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- The daggers of a `ℂ`-linear category, in the sense of `TensorCat.DaggerCategory`, are its
daggers as a category, in the sense of `CategoryTheory.DaggerCategory`, that are conjugate-linear
on the spaces of morphisms: one bijection keeps the adjoint of every morphism. -/
theorem exists_equiv_daggerCategory :
    ∃ e : DaggerCategory C ≃ {D : CategoryTheory.DaggerCategory C //
        ∀ (X Y : C) (f g : X ⟶ Y) (a : ℂ),
          D.dagger (a • f + g) = starRingEnd ℂ a • D.dagger f + D.dagger g},
      ∀ (D : DaggerCategory C) {X Y : C} (f : X ⟶ Y), (e D).1.dagger f = D.dagger f := by
  refine ⟨{
    toFun := fun D => ⟨{
      dagger := fun f => D.dagger f
      dagger_id := fun X => ?_
      dagger_comp := D.dagger_comp
      dagger_dagger := D.dagger_dagger }, fun X Y f g a => ?_⟩
    invFun := fun D => {
      dagger := fun {X Y} => {
        toFun := D.1.dagger
        map_add' := fun f g => ?_
        map_smul' := fun a f => ?_ }
      dagger_comp := D.1.dagger_comp
      dagger_dagger := D.1.dagger_dagger }
    left_inv := fun D => rfl
    right_inv := fun D => rfl }, fun D X Y f => rfl⟩
  · have h := D.dagger_comp (𝟙 X) (D.dagger (𝟙 X))
    rw [Category.id_comp, D.dagger_dagger, Category.id_comp] at h
    exact h.symm
  · exact (map_add D.dagger _ _).trans (congrArg (· + D.dagger g) (map_smulₛₗ D.dagger a f))
  · have h := D.2 X Y f g 1
    rwa [one_smul, map_one, one_smul] at h
  · have h0 := D.2 X Y 0 0 1
    rw [one_smul, map_one, one_smul, add_zero, left_eq_add] at h0
    have h := D.2 X Y f 0 a
    rwa [add_zero, h0, add_zero] at h

end TensorCat

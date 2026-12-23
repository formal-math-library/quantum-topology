/-
The action respects the braiding of the component of degree one.
-/
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# Translating the braiding of the trivial component

For a braided `G`-crossed structure the translates of an object of degree `1` have degree `1`,
and each functor of the action carries the braiding of two objects of degree `1` to the braiding
of their translates, up to its tensor maps.

* `TensorCat.BraidedGCrossed.component_one_translate`
* `TensorCat.BraidedGCrossed.map_trivialBraiding`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The translates of an object of degree `1` have degree `1`. -/
theorem component_one_translate (S : BraidedGCrossed k G C) (g : G) {X : C}
    (hX : S.grading.component 1 X) : S.grading.component 1 ((S.action.F g).obj X) := by
  simpa using S.map_component g 1 X hX

/-- A functor of the action carries the braiding of an object of degree `1` to that of its
translate. -/
theorem map_trivialBraiding (S : BraidedGCrossed k G C) (g : G) (X : C)
    (hX : S.grading.component 1 X) (Y : C) :
    μ (S.action.F g) X Y ≫ (S.action.F g).map (S.trivialBraiding X hX Y).hom =
      (S.trivialBraiding _ (S.component_one_translate g hX) ((S.action.F g).obj Y)).hom ≫
        μ (S.action.F g) Y X := by
  have h := S.braiding_action g 1 X hX Y
  have hdeg : g * 1 * g⁻¹ = 1 := by simp
  have hc := S.braiding_comp_eqToHom hdeg ((S.action.F g).obj X) (S.map_component g 1 X hX)
    (S.component_one_translate g hX) ((S.action.F g).obj Y)
  have hu := δ_natural_left (S.action.F g) (S.action.unitIso.hom.app Y) X
  rw [← cancel_mono (δ (S.action.F g) Y X), Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, trivialBraiding_hom, Functor.map_comp, Category.assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj] at hu h ⊢
  rw [← hu]
  rw [S.action.γ_app_one g Y] at h
  rw [← cancel_mono (eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_one g).symm) ▷
    (S.action.F g).obj X)]
  simp only [Category.assoc, ← comp_whiskerRight]
  rw [h, Functor.Monoidal.μ_δ_assoc, trivialBraiding_hom, ← hc, Category.assoc,
    Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, S.action.unitIso_hom_app_F g Y,
    S.action.γ_congr hdeg rfl Y]
  simp
  
end BraidedGCrossed

end TensorCat

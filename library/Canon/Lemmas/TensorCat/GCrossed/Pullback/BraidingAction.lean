/-
The crossed braiding pulled back along a monoidal equivalence is compatible with the action.
-/
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Defs
import Canon.Lemmas.TensorCat.Grading

/-!
# Pulling back along a monoidal equivalence: the crossed braiding and the action

Let `e : C₀ ≌ D` be a monoidal equivalence and `S` a braided `G`-crossed structure on `D`, with
action `T` and crossed braiding `c`.  On `C₀` the element `g` acts by
`e.functor ⋙ T_g ⋙ e.inverse`, and the crossed braiding is
`TensorCat.BraidedGCrossed.pullbackBraiding`.  This file proves the two axioms of a braided
`G`-crossed structure which tie the braiding to the action: the functor of `g` moves the
degrees by conjugation, and it carries the crossed braiding to the crossed braiding of the
images.

The second statement is checked after applying the faithful functor `e.functor` and composing
with the comparison map of `e.functor` and the counit of `e`.  The counit identifies
`e.functor ⋙ (e.functor ⋙ T_g ⋙ e.inverse)` with `e.functor ⋙ T_g`, compatibly with the
comparison maps of the tensor product (`CategoryTheory.Equivalence.map_δ_conj_comp_counit`),
with the isomorphisms `γ_{g,h}` (`TensorCat.GroupAction.map_pullbackγ_hom_app_comp_counit`) and
with the crossed braiding (`TensorCat.BraidedGCrossed.map_pullbackBraiding_hom`).  Both sides
then become the two sides of the axiom of `S` at the images, after the counit and the image
under `T_g` of the comparison map of `e.functor`.

## Main results

* `TensorCat.BraidedGCrossed.pullback_map_component`: the functors of the pulled back action
  move the degrees by conjugation.
* `TensorCat.BraidedGCrossed.pullbackBraiding_action`: the pulled back crossed braiding is
  compatible with the pulled back action.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₀ u₀ v u

namespace CategoryTheory.Equivalence

variable {C₀ : Type u₀} [Category.{v₀} C₀] {D : Type u} [Category.{v} D] (e : C₀ ≌ D)

/-- Naturality of the counit of an equivalence, for a morphism carried through the two
functors. -/
@[reassoc]
theorem functor_map_inverse_map_comp_counit {A B : D} (f : A ⟶ B) :
    e.functor.map (e.inverse.map f) ≫ e.counit.app B = e.counit.app A ≫ f :=
  e.counit.naturality f

variable [MonoidalCategory C₀] [MonoidalCategory D] [e.functor.Monoidal] [e.inverse.Monoidal]
  [e.IsMonoidal]

/-- The counit of a monoidal equivalence at a tensor product: the comparison maps of the two
functors followed by the tensor product of the counits. -/
@[reassoc]
theorem map_δ_inverse_comp_counit (A B : D) :
    e.functor.map (δ e.inverse A B) ≫ δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
        (e.counit.app A ⊗ₘ e.counit.app B) = e.counit.app (A ⊗ B) := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.counit) A B
  rw [Functor.LaxMonoidal.comp_μ] at h
  simp only [Functor.LaxMonoidal.id_μ, Category.comp_id, Functor.id_obj] at h
  rw [← h]
  simp [← Functor.map_comp_assoc]

/-- The comparison map of the conjugate `e.functor ⋙ T ⋙ e.inverse` of a functor `T` by a
monoidal equivalence `e`, carried to the target by `e.functor` and the counit: it becomes the
comparison map of `e.functor ⋙ T`. -/
@[reassoc]
theorem map_δ_conj_comp_counit (T : D ⥤ D) [T.OplaxMonoidal] (U V : C₀) :
    e.functor.map (δ (e.functor ⋙ T ⋙ e.inverse) U V) ≫
        δ e.functor (e.inverse.obj (T.obj (e.functor.obj U)))
          (e.inverse.obj (T.obj (e.functor.obj V))) ≫
        (e.counit.app (T.obj (e.functor.obj U)) ⊗ₘ e.counit.app (T.obj (e.functor.obj V))) =
      e.counit.app (T.obj (e.functor.obj (U ⊗ V))) ≫ T.map (δ e.functor U V) ≫
        δ T (e.functor.obj U) (e.functor.obj V) := by
  rw [comp_δ, comp_δ]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [e.map_δ_inverse_comp_counit, e.functor_map_inverse_map_comp_counit,
    e.functor_map_inverse_map_comp_counit_assoc]

end CategoryTheory.Equivalence

namespace TensorCat

section Action

variable {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (e : C₀ ≌ D) (A : GroupAction G D)

/-- The isomorphism `γ_{g,h}` of the pulled back action, carried to the target by `e.functor`
and the counit. -/
@[reassoc]
theorem GroupAction.map_pullbackγ_hom_app_comp_counit (g h : G) (Y : C₀) :
    e.functor.map ((GroupAction.pullbackγ e A g h).hom.app Y) ≫
        e.counit.app ((A.F (g * h)).obj (e.functor.obj Y)) =
      e.counit.app
          ((A.F g).obj (e.functor.obj (e.inverse.obj ((A.F h).obj (e.functor.obj Y))))) ≫
        (A.F g).map (e.counit.app ((A.F h).obj (e.functor.obj Y))) ≫
        (A.γ g h).hom.app (e.functor.obj Y) := by
  rw [GroupAction.pullbackγ_hom_app]
  exact e.functor_map_inverse_map_comp_counit _

/-- The identification of the functors of two equal group elements in the pulled back action,
carried to the target by `e.functor` and the counit. -/
@[reassoc]
theorem GroupAction.map_eqToHom_pullback_comp_counit {m m' : G} (hm : m = m') (Y : C₀)
    (p : e.inverse.obj ((A.F m).obj (e.functor.obj Y)) =
      e.inverse.obj ((A.F m').obj (e.functor.obj Y))) :
    e.functor.map (eqToHom p) ≫ e.counit.app ((A.F m').obj (e.functor.obj Y)) =
      e.counit.app ((A.F m).obj (e.functor.obj Y)) ≫
        eqToHom (congrArg (fun m => (A.F m).obj (e.functor.obj Y)) hm) := by
  subst hm
  simp

end Action

section Braiding

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : C₀ ≌ D) (S : BraidedGCrossed k G D)

/-- The functors `e.functor ⋙ T_g ⋙ e.inverse` of the pulled back action move the degrees by
conjugation: they send an object whose image has degree `h` to an object whose image has degree
`g * h * g⁻¹`. -/
theorem BraidedGCrossed.pullback_map_component (g h : G) (X : C₀)
    (hX : S.grading.component h (e.functor.obj X)) :
    S.grading.component (g * h * g⁻¹)
      (e.functor.obj ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj X)) :=
  S.grading.of_iso (e.counitIso.app ((S.action.F g).obj (e.functor.obj X))).symm
    (S.map_component g h _ hX)

variable [MonoidalCategory C₀] [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The pulled back crossed braiding is compatible with the pulled back action: the functor of
`g` carries the crossed braiding of `X` and `Y` to the crossed braiding of their images, once
the two composites of functors are identified with the functor of `g * h` by the isomorphisms
of the action. -/
theorem BraidedGCrossed.pullbackBraiding_action (g h : G) (X : C₀)
    (hX : S.grading.component h (e.functor.obj X))
    (hgX : S.grading.component (g * h * g⁻¹)
      (e.functor.obj ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj X))) (Y : C₀) :
    (e.functor ⋙ S.action.F g ⋙ e.inverse).map
          (BraidedGCrossed.pullbackBraiding e S h X hX Y).hom ≫
        δ (e.functor ⋙ S.action.F g ⋙ e.inverse)
          ((e.functor ⋙ S.action.F h ⋙ e.inverse).obj Y) X ≫
        (GroupAction.pullbackγ e S.action g h).hom.app Y ▷
          (e.functor ⋙ S.action.F g ⋙ e.inverse).obj X =
      δ (e.functor ⋙ S.action.F g ⋙ e.inverse) X Y ≫
        (BraidedGCrossed.pullbackBraiding e S (g * h * g⁻¹)
          ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj X) hgX
          ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y)).hom ≫
        ((GroupAction.pullbackγ e S.action (g * h * g⁻¹) g).hom.app Y ≫
          eqToHom (congrArg (fun m => (e.functor ⋙ S.action.F m ⋙ e.inverse).obj Y)
            (inv_mul_cancel_right (g * h) g))) ▷
            (e.functor ⋙ S.action.F g ⋙ e.inverse).obj X := by
  -- both sides are compared after `e.functor`, the comparison map of `e.functor` and the counit
  apply e.functor.map_injective
  rw [← cancel_mono (δ e.functor _ _ ≫
    (e.counit.app ((S.action.F (g * h)).obj (e.functor.obj Y)) ⊗ₘ
      e.counit.app ((S.action.F g).obj (e.functor.obj X))))]
  have hS := S.braiding_action g h (e.functor.obj X) hX (e.functor.obj Y)
  trans e.counit.app ((S.action.F g).obj (e.functor.obj (X ⊗ Y))) ≫
      (S.action.F g).map (δ e.functor X Y) ≫
      (S.action.F g).map (S.braiding h (e.functor.obj X) hX (e.functor.obj Y)).hom ≫
      δ (S.action.F g) _ _ ≫ (S.action.γ g h).hom.app (e.functor.obj Y) ▷ _
  · -- the left-hand side becomes the left-hand side of the axiom of `S`
    simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc]
    rw [← δ_natural_left_assoc, whiskerRight_comp_tensorHom,
      GroupAction.map_pullbackγ_hom_app_comp_counit, ← tensorHom_comp_whiskerRight,
      e.map_δ_conj_comp_counit_assoc, e.functor_map_inverse_map_comp_counit_assoc,
      BraidedGCrossed.map_pullbackBraiding_hom]
    simp only [Functor.comp_obj, Functor.map_comp, Category.assoc, Functor.id_obj]
    rw [← Functor.map_comp_assoc (S.action.F g) (μ e.functor _ _), Functor.Monoidal.μ_δ,
      CategoryTheory.Functor.map_id, Category.id_comp, ← δ_natural_left_assoc,
      ← comp_whiskerRight, ← Functor.map_comp_assoc (S.action.F g) (e.counitInv.app _),
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  · -- the right-hand side becomes the right-hand side of the axiom of `S`: the crossed braiding
    -- of `S` is moved along the counit by its naturality in both arguments
    rw [hS]
    simp only [Functor.comp_obj, Functor.map_comp, Category.assoc]
    symm
    rw [← δ_natural_left_assoc, whiskerRight_comp_tensorHom, Functor.map_comp, Category.assoc,
      GroupAction.map_eqToHom_pullback_comp_counit e S.action (inv_mul_cancel_right (g * h) g),
      GroupAction.map_pullbackγ_hom_app_comp_counit_assoc,
      BraidedGCrossed.map_pullbackBraiding_hom]
    simp only [Functor.comp_obj, Category.assoc]
    rw [Functor.Monoidal.μ_δ_assoc, whiskerRight_comp_tensorHom, Iso.inv_hom_id_app_assoc,
      ← tensorHom_comp_whiskerRight, tensorHom_def, Category.assoc,
      ← reassoc_of% S.braiding_naturality_right (g * h * g⁻¹) _ hgX
        (e.counit.app ((S.action.F g).obj (e.functor.obj Y))),
      ← reassoc_of% S.braiding_naturality_left (g * h * g⁻¹) hgX (S.map_component g h _ hX)
        (e.counit.app ((S.action.F g).obj (e.functor.obj X)))
        ((S.action.F g).obj (e.functor.obj Y)),
      ← tensorHom_def'_assoc, e.map_δ_conj_comp_counit_assoc]
    rfl

end Braiding

end TensorCat

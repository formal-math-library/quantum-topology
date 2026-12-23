import Canon.Lemmas.TensorCat.QuotientLift
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The quotient by a tensor ideal, characterised

The morphisms of the quotient of a linear monoidal category `C` by a tensor ideal `I` are the
morphisms of `C` modulo `I`.  A linear monoidal functor out of `C` that is bijective on objects and
full and vanishes exactly on `I` is the quotient functor, up to an isomorphism of linear monoidal
categories.

## Main results

* `CategoryTheory.TensorIdeal.exists_linearEquiv`: the spaces of morphisms of the quotient.
* `CategoryTheory.TensorIdeal.exists_isEquivalence_iff`: the characterisation.
-/

universe w v u v' u'

namespace CategoryTheory.TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- The morphisms of the quotient are the morphisms of the category modulo the ideal. -/
theorem exists_linearEquiv (X Y : C) :
    ∃ e : ((X ⟶ Y) ⧸ I.hom X Y) ≃ₗ[k] (I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y),
      ∀ f : X ⟶ Y, e (Submodule.Quotient.mk f) = I.quotientFunctor.map f := by
  let q : (X ⟶ Y) →ₗ[k] (I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y) :=
    I.quotientFunctor.mapLinearMap k
  have hq : LinearMap.ker q = I.hom X Y := by
    ext f
    exact I.quotientFunctor_map_eq_zero_iff f
  exact ⟨(Submodule.quotEquivOfEq _ _ hq.symm).trans
    (q.quotKerEquivOfSurjective (I.quotientFunctor_map_surjective X Y)), fun _ => rfl⟩

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (G : C ⥤ D) [G.Additive] [G.Linear k] [G.Monoidal]

/-- **The quotient by a tensor ideal, characterised.** -/
theorem exists_isEquivalence_iff :
    (Function.Bijective G.obj ∧ G.Full ∧ ∀ {X Y : C} (f : X ⟶ Y), G.map f = 0 ↔ f ∈ I.hom X Y) ↔
      ∃ (F : I.Quotient ⥤ D) (_ : F.Monoidal) (h : I.quotientFunctor ⋙ F = G),
        F.Linear k ∧ F.IsEquivalence ∧ Function.Bijective F.obj ∧
          NatTrans.IsMonoidal (eqToHom h) := by
  refine ⟨fun ⟨hb, hf, h⟩ => ?_, fun ⟨F, _, h, _, _, hF, _⟩ => ?_⟩
  · let _ := I.liftMonoidal G fun f => (h f).2
    refine ⟨I.lift G fun f => (h f).2, inferInstance, I.quotientFunctor_comp_lift G _,
      inferInstance, I.lift_isEquivalence G _ (fun f => (h f).1) (fun g => G.map_surjective g)
        fun Y => ?_, ⟨fun X Y e => ?_, fun Y => ?_⟩, ?_⟩
    · obtain ⟨X, rfl⟩ := hb.2 Y
      exact ⟨X, ⟨Iso.refl _⟩⟩
    · obtain ⟨X, rfl⟩ := I.quotientFunctor_obj_surjective X
      obtain ⟨Y, rfl⟩ := I.quotientFunctor_obj_surjective Y
      exact congrArg I.quotientFunctor.obj (hb.1 e)
    · obtain ⟨X, rfl⟩ := hb.2 Y
      exact ⟨I.quotientFunctor.obj X, rfl⟩
    · refine NatTrans.IsMonoidal.mk ?_ fun X Y => ?_
      · rw [eqToHom_app]
        refine (Category.comp_id _).trans ?_
        rw [Functor.LaxMonoidal.comp_ε]
        exact (congrArg (_ ≫ ·) ((I.lift G _).map_id _)).trans (Category.comp_id _)
      · rw [eqToHom_app, eqToHom_app, eqToHom_app]
        refine (Category.comp_id _).trans ?_
        rw [Functor.LaxMonoidal.comp_μ]
        refine (congrArg (_ ≫ ·) ((I.lift G _).map_id _)).trans ((Category.comp_id _).trans ?_)
        refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _)).symm
        exact (Category.id_comp _).symm
  · subst h
    have hi : Function.Bijective I.quotientFunctor.obj :=
      ⟨fun X Y h => congrArg CategoryTheory.Quotient.as h, I.quotientFunctor_obj_surjective⟩
    have : I.quotientFunctor.Full := ⟨fun f => I.quotientFunctor_map_surjective _ _ f⟩
    refine ⟨hF.comp hi, inferInstance, fun f => ?_⟩
    rw [← I.quotientFunctor_map_eq_zero_iff, Functor.comp_map, F.map_eq_zero_iff]

end CategoryTheory.TensorIdeal

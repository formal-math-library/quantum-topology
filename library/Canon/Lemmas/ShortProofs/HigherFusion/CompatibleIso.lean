/-
Compatible isomorphisms of equivalences over super vector spaces, and the groupoid they present.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PathObject
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Quotient

/-!
# The fundamental groupoid of the category of compatible equivalences

Monoidal isomorphisms compatible with the identifications are a congruence on the category of
compatible equivalences of `sVect`-nondegenerate braided fusion categories, and every equivalence
is invertible up to such an isomorphism.  The quotient is therefore a groupoid, the groupoid that
the category presents: two equivalences have the same image in every groupoid exactly when they
are isomorphic compatibly.

## Main results

* `HigherFusion.SVectNondegenerate.IsIsomorphicCompatibly`: the congruence.
* `HigherFusion.SVectNondegenerate.exists_inverse`: equivalences are invertible up to it.
* `HigherFusion.SVectNondegenerate.forall_map_eq_iff`: it is what groupoids identify.
-/

namespace HigherFusion.SVectNondegenerate

open CategoryTheory MonoidalCategory TensorCat

universe u

variable {v : Type u} [Field v] {A B C : SVectNondegenerate v}

/-- Some monoidal isomorphism between the functors of `f` and `g` commutes with their
compatibilities with the identifications. -/
def IsIsomorphicCompatibly (f g : A ⟶ B) : Prop :=
  ∃ θ : Hom.functor f ≅ Hom.functor g, NatTrans.IsMonoidal θ.hom ∧
    ∀ e, θ.hom.app (A.embedding.obj e) ≫ (Hom.iso g).hom.app e = (Hom.iso f).hom.app e

namespace IsIsomorphicCompatibly

theorem refl (f : A ⟶ B) : IsIsomorphicCompatibly f f :=
  ⟨Iso.refl _, NatTrans.IsMonoidal.id, fun _ => Category.id_comp _⟩

theorem symm {f g : A ⟶ B} (h : IsIsomorphicCompatibly f g) : IsIsomorphicCompatibly g f := by
  obtain ⟨θ, hm, hθ⟩ := h
  refine ⟨θ.symm, inferInstanceAs (NatTrans.IsMonoidal θ.inv), fun e => ?_⟩
  exact (congrArg (θ.inv.app _ ≫ ·) (hθ e).symm).trans (Iso.inv_hom_id_app_assoc θ _ _)

theorem trans {f g h : A ⟶ B} (h₁ : IsIsomorphicCompatibly f g)
    (h₂ : IsIsomorphicCompatibly g h) : IsIsomorphicCompatibly f h := by
  obtain ⟨θ, hm, hθ⟩ := h₁
  obtain ⟨θ', hm', hθ'⟩ := h₂
  refine ⟨θ ≪≫ θ', inferInstanceAs (NatTrans.IsMonoidal (θ.hom ≫ θ'.hom)), fun e => ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (θ.hom.app _ ≫ ·) (hθ' e)).trans (hθ e))

theorem comp_left (f : A ⟶ B) {g g' : B ⟶ C} (h : IsIsomorphicCompatibly g g') :
    IsIsomorphicCompatibly (f ≫ g) (f ≫ g') := by
  obtain ⟨θ, hm, hθ⟩ := h
  refine ⟨Functor.isoWhiskerLeft (Hom.functor f) θ,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft (Hom.functor f) θ.hom)), fun e => ?_⟩
  erw [Hom.comp_iso, Hom.comp_iso]
  change θ.hom.app ((Hom.functor f).obj (A.embedding.obj e)) ≫
    (Hom.functor g').map ((Hom.iso f).hom.app e) ≫ (Hom.iso g').hom.app e = _
  erw [← θ.hom.naturality_assoc, hθ e]

theorem comp_right {f f' : A ⟶ B} (g : B ⟶ C) (h : IsIsomorphicCompatibly f f') :
    IsIsomorphicCompatibly (f ≫ g) (f' ≫ g) := by
  obtain ⟨θ, hm, hθ⟩ := h
  refine ⟨Functor.isoWhiskerRight θ (Hom.functor g),
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight θ.hom (Hom.functor g))), fun e => ?_⟩
  erw [Hom.comp_iso, Hom.comp_iso]
  change (Hom.functor g).map (θ.hom.app (A.embedding.obj e)) ≫
    (Hom.functor g).map ((Hom.iso f').hom.app e) ≫ (Hom.iso g).hom.app e = _
  erw [← Functor.map_comp_assoc, hθ e]

/-- Equivalences isomorphic compatibly have the same image in every groupoid. -/
theorem map_eq {f g : A ⟶ B} (h : IsIsomorphicCompatibly f g) {H : Type*} [Groupoid H]
    (G : SVectNondegenerate v ⥤ H) : G.map f = G.map g := by
  obtain ⟨θ, hm, hθ⟩ := h
  exact map_eq_map_of_iso f g θ hθ G

end IsIsomorphicCompatibly

/-- Every compatible equivalence is invertible up to compatible isomorphism. -/
theorem exists_inverse (f : A ⟶ B) :
    ∃ g : B ⟶ A, IsIsomorphicCompatibly (f ≫ g) (𝟙 A) ∧ IsIsomorphicCompatibly (g ≫ f) (𝟙 B) := by
  obtain ⟨h₁, h₂, h₃⟩ := Hom.equivalence f
  have := Hom.isMonoidal f
  let e := (Hom.functor f).asEquivalence
  let _ : e.functor.Braided := Hom.instBraided f
  let _ := inverseBraided e
  have := isMonoidal_inverseMonoidal e
  have : e.functor.Additive := h₁
  have : e.functor.Linear v := h₂
  let g : B ⟶ A :=
    { functor := e.inverse
      braided := inverseBraided e
      equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
      iso := Functor.isoWhiskerRight (Hom.iso f).symm e.inverse ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft A.embedding e.unitIso.symm ≪≫ A.embedding.rightUnitor
      isMonoidal := by
        change NatTrans.IsMonoidal (Functor.whiskerRight (Hom.iso f).inv e.inverse ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft A.embedding e.unitIso.inv ≫
            A.embedding.rightUnitor.hom)
        have m₁ : NatTrans.IsMonoidal (Functor.whiskerRight (Hom.iso f).inv e.inverse) :=
          inferInstance
        have m₂ : NatTrans.IsMonoidal (Functor.whiskerLeft A.embedding e.unitIso.inv) :=
          inferInstance
        have m₃ : NatTrans.IsMonoidal
            (A.embedding.associator (Hom.functor f) e.inverse).hom := inferInstance
        have m₄ : NatTrans.IsMonoidal A.embedding.rightUnitor.hom := inferInstance
        exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ m₁
          (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ m₃
            (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ m₂ m₄)) }
  have hg : ∀ a, (Hom.iso g).hom.app a =
      e.inverse.map ((Hom.iso f).inv.app a) ≫ e.unitIso.inv.app (A.embedding.obj a) := fun a => by
    simp [g]
    rfl
  refine ⟨g, ⟨e.unitIso.symm, inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv), fun a => ?_⟩,
    ⟨e.counitIso, inferInstanceAs (NatTrans.IsMonoidal e.counitIso.hom), fun a => ?_⟩⟩
  · erw [Hom.comp_iso]
    rw [hg]
    change e.unitIso.inv.app _ ≫ 𝟙 _ =
      e.inverse.map ((Hom.iso f).hom.app a) ≫ e.inverse.map ((Hom.iso f).inv.app a) ≫ _
    erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp
    exact (Category.id_comp _).symm
  · erw [Hom.comp_iso]
    rw [hg]
    change e.counitIso.hom.app _ ≫ 𝟙 _ = e.functor.map _ ≫ (Hom.iso f).hom.app a
    erw [Category.comp_id]
    refine Eq.trans ?_ (congrArg (· ≫ _) (e.functor.map_comp _ _).symm)
    erw [← e.counit_app_functor]
    erw [e.counitIso.hom.naturality ((Hom.iso f).inv.app a)]
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The relation of compatible isomorphism on all hom-sets. -/
def compatibleRel (v : Type u) [Field v] : HomRel (SVectNondegenerate v) :=
  fun {_ _} f g => IsIsomorphicCompatibly f g

instance : Congruence (compatibleRel v) where
  equivalence := ⟨IsIsomorphicCompatibly.refl, fun h => h.symm, fun h h' => h.trans h'⟩
  comp_left f _ _ h := IsIsomorphicCompatibly.comp_left f h
  comp_right g h := IsIsomorphicCompatibly.comp_right g h

/-- The quotient by compatible isomorphism is a groupoid. -/
theorem isIso_functor_map (f : A ⟶ B) :
    IsIso ((CategoryTheory.Quotient.functor (compatibleRel v)).map f) := by
  obtain ⟨g, h₁, h₂⟩ := exists_inverse f
  refine ⟨(CategoryTheory.Quotient.functor (compatibleRel v)).map g, ?_, ?_⟩
  · exact (((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      (CategoryTheory.Quotient.sound _ h₁)).trans
      ((CategoryTheory.Quotient.functor _).map_id _)
  · exact (((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      (CategoryTheory.Quotient.sound _ h₂)).trans
      ((CategoryTheory.Quotient.functor _).map_id _)

/-- **The fundamental groupoid of `BMF1C^ndeg(sVect)`.**  Two compatible equivalences have the same
image in every groupoid if and only if a monoidal isomorphism compatible with the identifications
joins them. -/
theorem forall_map_eq_iff (f g : A ⟶ B) :
    (∀ (H : Type (u + 1)) [Groupoid.{max 1 u} H] (G : SVectNondegenerate v ⥤ H), G.map f = G.map g) ↔
      IsIsomorphicCompatibly f g := by
  refine ⟨fun h => ?_, fun h H _ G => h.map_eq G⟩
  have : IsGroupoid (CategoryTheory.Quotient (compatibleRel v)) := ⟨fun {X Y} q => by
    induction q using Quot.ind with
    | mk a => exact isIso_functor_map a⟩
  let _ : Groupoid.{max 1 u} (CategoryTheory.Quotient (compatibleRel v)) := Groupoid.ofIsGroupoid
  exact (CategoryTheory.Quotient.functor_map_eq_iff (compatibleRel v) f g).1
    (h _ (CategoryTheory.Quotient.functor (compatibleRel v)))

end HigherFusion.SVectNondegenerate

import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Cocontinuous functors are determined on a dense subcategory

Transformations of cocontinuous functors, and of bifunctors cocontinuous in each variable, are
those of their restrictions to small dense subcategories.
-/

open CategoryTheory Limits

namespace Canon

universe w u u₁ u₂ u'

variable {ℬ : Type w} [SmallCategory ℬ] {D : Type u} [Category.{w} D] (j : ℬ ⥤ D) [j.IsDense]
  {L : Type u'} [Category.{w} L]

/-- Transformations out of a cocontinuous functor are those of the restrictions to a small dense
subcategory. -/
theorem whiskerLeft_bijective_of_isDense (F F' : D ⥤ L) [PreservesColimitsOfSize.{w, w} F] :
    Function.Bijective (fun η : F ⟶ F' ↦ Functor.whiskerLeft j η) := by
  let c (Y : D) : Cocone ((CostructuredArrow.proj j Y ⋙ j) ⋙ F) :=
    { pt := F.obj Y
      ι :=
        { app := fun g ↦ F.map g.hom
          naturality := fun g g' φ ↦ by
            change F.map (j.map φ.left) ≫ F.map g'.hom = F.map g.hom ≫ 𝟙 _
            rw [Category.comp_id, ← F.map_comp, CostructuredArrow.w φ] } }
  let h (Y : D) : IsColimit (c Y) :=
    IsColimit.ofIsoColimit (isColimitOfPreserves F (j.denseAt Y)) (Cocone.ext (Iso.refl _) fun g ↦
      (Category.comp_id _).trans (congrArg F.map (Category.id_comp _)))
  refine ⟨fun η θ e ↦ NatTrans.ext (funext fun Y ↦ (h Y).hom_ext fun g ↦ ?_), fun τ ↦ ?_⟩
  · have e' : η.app (j.obj g.left) = θ.app (j.obj g.left) := congr(($e).app g.left)
    change F.map g.hom ≫ η.app Y = F.map g.hom ≫ θ.app Y
    rw [η.naturality, θ.naturality, e']
  · let s (Y : D) : Cocone ((CostructuredArrow.proj j Y ⋙ j) ⋙ F) :=
      { pt := F'.obj Y
        ι :=
          { app := fun g ↦ τ.app g.left ≫ F'.map g.hom
            naturality := fun g g' φ ↦ by
              have hn : F.map (j.map φ.left) ≫ τ.app g'.left = τ.app g.left ≫ F'.map
                  (j.map φ.left) :=
                τ.naturality φ.left
              change F.map (j.map φ.left) ≫ τ.app g'.left ≫ F'.map g'.hom =
                (τ.app g.left ≫ F'.map g.hom) ≫ 𝟙 _
              rw [Category.comp_id, reassoc_of% hn, ← F'.map_comp, CostructuredArrow.w φ] } }
    have hs {Y : D} {b : ℬ} (g : j.obj b ⟶ Y) :
        F.map g ≫ (h Y).desc (s Y) = τ.app b ≫ F'.map g :=
      (h Y).fac (s Y) (CostructuredArrow.mk g)
    refine ⟨{ app := fun Y ↦ (h Y).desc (s Y), naturality := fun Y Y' f ↦ ?_ }, ?_⟩
    · refine (h Y).hom_ext fun g ↦ ?_
      change F.map g.hom ≫ F.map f ≫ (h Y').desc (s Y') =
        F.map g.hom ≫ (h Y).desc (s Y) ≫ F'.map f
      rw [reassoc_of% (hs g.hom), ← Category.assoc, ← F.map_comp, hs, F'.map_comp]
    · refine NatTrans.ext (funext fun b ↦ ?_)
      have := hs (𝟙 (j.obj b))
      rw [F.map_id, F'.map_id, Category.id_comp] at this
      exact this.trans (Category.comp_id _)

variable {𝒜 : Type w} [SmallCategory 𝒜] {C : Type u₁} [Category.{w} C] (i : 𝒜 ⥤ C) [i.IsDense]

/-- Transformations out of a bifunctor cocontinuous in each variable are those of the restrictions
to small dense subcategories in both variables. -/
theorem whiskerLeft₂_bijective_of_isDense (B B' : C ⥤ D ⥤ L)
    [∀ X, PreservesColimitsOfSize.{w, w} (B.obj X)]
    [∀ Y, PreservesColimitsOfSize.{w, w} (B.flip.obj Y)] :
    Function.Bijective (fun η : B ⟶ B' ↦
      Functor.whiskerLeft i (Functor.whiskerRight η ((Functor.whiskeringLeft ℬ D L).obj j))) := by
  let W := (Functor.whiskeringLeft ℬ D L).obj j
  have : PreservesColimitsOfSize.{w, w} (B ⋙ W) :=
    ⟨fun {J} _ ↦ preservesColimitsOfShape_of_evaluation _ J fun b ↦
      inferInstanceAs (PreservesColimitsOfShape J (B.flip.obj (j.obj b)))⟩
  refine (whiskerLeft_bijective_of_isDense i (B ⋙ W) (B' ⋙ W)).comp
    (g := fun η ↦ Functor.whiskerLeft i η) (f := fun η ↦ Functor.whiskerRight η W) ?_
  refine ⟨fun η θ e ↦ NatTrans.ext (funext fun X ↦
    (whiskerLeft_bijective_of_isDense j (B.obj X) (B'.obj X)).1 congr(($e).app X)), fun τ ↦ ?_⟩
  choose η hη using fun X ↦ (whiskerLeft_bijective_of_isDense j (B.obj X) (B'.obj X)).2 (τ.app X)
  refine ⟨{ app := η, naturality := fun X X' f ↦ ?_ }, NatTrans.ext (funext hη)⟩
  refine (whiskerLeft_bijective_of_isDense j (B.obj X) (B'.obj X')).1 ?_
  change Functor.whiskerLeft j (B.map f ≫ η X') = Functor.whiskerLeft j (η X ≫ B'.map f)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
  exact (congrArg (_ ≫ ·) (hη X')).trans ((τ.naturality f).trans (congrArg (· ≫ _) (hη X).symm))

end Canon

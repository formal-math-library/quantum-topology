/-
Normal forms of the morphisms of the presented symmetric category.
-/
import Canon.Lemmas.Tangle.Symmetric.Strands
import Canon.Lemmas.Tangle.Symmetric.Presented
import Canon.Lemmas.Tangle.Symmetric.SymStrands

/-!
# Normal forms in the presented symmetric category

Every morphism of the presented symmetric category is a composite of crossings, cups and caps beside
identities, and so every morphism from the unit is the value of a code.

## Main results

* `TangleB.SymCat.exists_step`: a generator between identities is a step.
* `TangleB.SymCat.isCoded`: composites with morphisms from the unit have codes.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

universe v u

namespace TangleB.SymCat

/-- The object of a sign word. -/
abbrev ofList (u : List Bool) : SymCat := proj.obj (RibbonCat.ofList u)

/-- The product of the letters of a word is the word. -/
noncomputable def objIso : (u : List Bool) → (strands.obj u ≅ ofList u)
  | [] => Iso.refl _
  | s :: u => whiskerLeftIso (pt s) (objIso u)

/-- The class of a planar diagram. -/
noncomputable def diag {u v : List Bool} (f : (Obj.mk u : RibbonCat.Diag) ⟶ Obj.mk v) :
    ofList u ⟶ ofList v :=
  proj.map (RibbonCat.proj.map f)

theorem exch_eq (p s t : Bool) (r : List Bool) :
    SymmetricStrands.exch (pt s) (pt t) (ofList r) =
      (diag (u := s :: t :: r) (v := t :: s :: r)
        (genHom (S := RibbonCat.sig) (.box (p, s, t)) ▷ Obj.mk r) :) := by
  have h : (β_ (pt s) (pt t)).hom = proj.map (RibbonCat.proj.map
      (genHom (S := RibbonCat.sig) (.box (p, s, t)))) := by
    cases p
    · exact (braiding_pt_pt s t).trans (MonoidalQuotient.functor_map_eq (Flip.mk s t))
    · exact braiding_pt_pt s t
  rw [SymmetricStrands.exch, h]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem front_eq (x : Bool) (h : x ≠ !x) (r : List Bool) :
    SymmetricStrands.front (strands.cup h) (ofList r) =
      (diag (u := r) (v := x :: (!x) :: r)
        (genHom (S := RibbonCat.sig) (.cup x) ▷ Obj.mk r) :) := by
  cases x
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans (Category.comp_id _)

theorem close_eq (x : Bool) (h : (!x) ≠ x) (r : List Bool) :
    SymmetricStrands.close (strands.cap h) (ofList r) =
      (diag (u := (!x) :: x :: r) (v := r)
        (genHom (S := RibbonCat.sig) (.cap x) ▷ Obj.mk r) :) := by
  cases x
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans (Category.comp_id _)

/-- A generator beside strands on the right is a step. -/
theorem exists_step_gen (g : Gen RibbonCat.sig) (r : List Bool) :
    ∃ st : SymmetricStrands.Step (g.dom ++ r) (g.cod ++ r),
      strands.ev st ≫ (objIso (g.cod ++ r)).hom =
        (objIso (g.dom ++ r)).hom ≫ diag (genHom g ▷ Obj.mk r) := by
  match g with
  | .box (p, s, t) =>
    refine ⟨.cross s t r, ?_⟩
    have h := SymmetricStrands.whiskerLeft_exch (pt s) (pt t) (objIso r).hom
    rw [exch_eq p] at h
    exact h.symm
  | .cup x =>
    refine ⟨.cup (Bool.self_ne_not x) r, ?_⟩
    have h := SymmetricStrands.front_natural (strands.cup (Bool.self_ne_not x)) (objIso r).hom
    rw [front_eq] at h
    exact h.symm
  | .cap x =>
    refine ⟨.cap (Bool.not_ne_self x) r, ?_⟩
    have h := SymmetricStrands.close_natural (strands.cap (Bool.not_ne_self x)) (objIso r).hom
    rw [close_eq] at h
    exact h

/-- A generator between strands is a step. -/
theorem exists_step (l : List Bool) (g : Gen RibbonCat.sig) (r : List Bool) :
    ∃ st : SymmetricStrands.Step (l ++ (g.dom ++ r)) (l ++ (g.cod ++ r)),
      strands.ev st ≫ (objIso (l ++ (g.cod ++ r))).hom =
        (objIso (l ++ (g.dom ++ r))).hom ≫ diag (u := l ++ (g.dom ++ r)) (v := l ++ (g.cod ++ r))
          (show (Obj.mk l : RibbonCat.Diag) ⊗ (Obj.mk g.dom ⊗ Obj.mk r) ⟶
            Obj.mk l ⊗ (Obj.mk g.cod ⊗ Obj.mk r) from Obj.mk l ◁ genHom g ▷ Obj.mk r) := by
  induction l with
  | nil =>
    obtain ⟨st, h⟩ := exists_step_gen g r
    exact ⟨st, h⟩
  | cons a l ih =>
    obtain ⟨st, h⟩ := ih
    refine ⟨.there a st, ?_⟩
    have h1 := congrArg (fun f => pt a ◁ f) h
    simp only [MonoidalCategory.whiskerLeft_comp] at h1
    exact h1

/-- **Every morphism from the unit has a code.** -/
theorem isCoded {u v : List Bool} (f : ofList u ⟶ ofList v)
    {g : 𝟙_ SymCat ⟶ strands.obj u} (hg : strands.IsCoded g) :
    strands.IsCoded (g ≫ (objIso u).hom ≫ f ≫ (objIso v).inv) := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  suffices h : ∀ {X Y : RibbonCat.Diag} (f : X ⟶ Y) {g : 𝟙_ SymCat ⟶ strands.obj X.as},
      strands.IsCoded g →
      strands.IsCoded (g ≫ (objIso X.as).hom ≫ diag (u := X.as) (v := Y.as) f ≫ (objIso Y.as).inv)
    from h f hg
  intro X Y f
  induction f using hom_induction_gen with
  | id X =>
    intro g hg
    have h : diag (u := X.as) (v := X.as) (𝟙 X) = 𝟙 _ := rfl
    rw [h, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    exact hg
  | slab l b r =>
    intro g hg
    obtain ⟨st, h⟩ := exists_step l b r
    have h1 := hg.ev st
    rw [← Category.comp_id (strands.ev st), ← Iso.hom_inv_id (objIso (l ++ (b.cod ++ r))),
      reassoc_of% h] at h1
    exact h1
  | @comp X Y Z f f' hf hf' =>
    intro g hg
    have h := hf' (hf hg)
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
    have h' : strands.IsCoded (g ≫ (objIso X.as).hom ≫ (diag (u := X.as) (v := Y.as) f ≫
        diag (u := Y.as) (v := Z.as) f') ≫ (objIso Z.as).inv) := by
      rw [Category.assoc]
      exact h
    exact h'

end TangleB.SymCat

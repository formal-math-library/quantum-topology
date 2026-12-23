import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.LinearFunctions.FunctionClasses

/-!
# Universal families of functions

Let `F` be a monoidal functor, for example pullback of sheaves along a map `Z ⟶ Y`.  An arrow
`F A ⟶ 𝟙` is a family of functions on `Z`, linear in `A`.  It is universal for an object `x` when
the families that are linear in `x` are its images along the arrows `x ⟶ A`.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Wikipedia, Universal property; Stacks Project, Tag 0FFJ.

## Main definitions

* `MainEquivalence.FunctionClass.IsUniversalFor a t`: the class `a` of families is universal for the
  objects of class `t`.

## Main results

* `MainEquivalence.isUniversalFor_squareFunction_iff`: squares of fully faithful functors.
* `MainEquivalence.isUniversalFor_functionMul`: products of universal families.
-/

noncomputable section

universe v v' u u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

section Universal

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {F : C ⥤ D}

/-- A class of families of functions is **universal** for the families that are linear in an object
of class `t`. -/
def FunctionClass.IsUniversalFor (a : FunctionClass F) (t : Skeleton C) : Prop :=
  ∀ ⦃A x : C⦄ (w : F.obj A ⟶ 𝟙_ D), functionClass F w = a → toSkeleton x = t →
    Function.Bijective fun y : x ⟶ A => F.map y ≫ w

/-- Classes are universal when one family is. -/
theorem FunctionClass.isUniversalFor_iff {A x : C} {w : F.obj A ⟶ 𝟙_ D} :
    (functionClass F w).IsUniversalFor (toSkeleton x) ↔
      Function.Bijective fun y : x ⟶ A => F.map y ≫ w := by
  refine ⟨fun h => h w rfl rfl, fun h A' x' w' hw hx => ?_⟩
  obtain ⟨i, hi⟩ := functionClass_eq_iff.1 hw
  obtain ⟨j⟩ := toSkeleton_eq_toSkeleton_iff.1 hx
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp
    ((F.mapIso j).homFromEquiv.symm.bijective.comp (h.comp (j.homCongr i).bijective))
  simp [← hi]

/-- The constant `1` is universal when the functor is fully faithful. -/
theorem isUniversalFor_η [MonoidalCategory C] [F.Monoidal] [F.Full] [F.Faithful] (t : Skeleton C) :
    (functionClass F (η F)).IsUniversalFor t := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep t
  exact FunctionClass.isUniversalFor_iff.2 ((Functor.Monoidal.εIso F).symm.homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective)

end Universal

section Squares

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {C₀ : Type u} [Category.{v} C₀] {D₀ : Type u'} [Category.{v'} D₀] [MonoidalCategory D₀]
  {F : C ⥤ D} {F₀ : C₀ ⥤ D₀} {S : C ⥤ C₀} {S' : D ⥤ D₀} [S'.Monoidal] [S.Full] [S.Faithful]
  [S'.Full] [S'.Faithful]

/-- Squares of fully faithful functors keep and reflect universal families. -/
theorem isUniversalFor_squareFunction_iff (e : F ⋙ S' ≅ S ⋙ F₀) {A x : C} {w : F.obj A ⟶ 𝟙_ D} :
    (functionClass F₀ (squareFunction e w)).IsUniversalFor (toSkeleton (S.obj x)) ↔
      (functionClass F w).IsUniversalFor (toSkeleton x) := by
  let E : (F.obj x ⟶ 𝟙_ D) ≃ (F₀.obj (S.obj x) ⟶ 𝟙_ D₀) :=
    (Functor.FullyFaithful.ofFullyFaithful S').homEquiv.trans
      ((e.app x).homCongr (Functor.Monoidal.εIso S').symm)
  have hE (a : F.obj x ⟶ 𝟙_ D) : E a = squareFunction e a := rfl
  rw [FunctionClass.isUniversalFor_iff, FunctionClass.isUniversalFor_iff]
  refine ((Functor.FullyFaithful.ofFullyFaithful S).homEquiv.bijective.of_comp_iff _).symm.trans
    (Iff.trans (Eq.to_iff (congrArg Function.Bijective (funext fun y => ?_)))
      (E.comp_bijective fun y : x ⟶ A => F.map y ≫ w))
  exact (squareFunction_comp e y w).symm

end Squares

section Products

variable {C D E : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]

/-- A family of functions that is universal for the products with the dual of an object gives
universal arrows to the image of the object. -/
theorem bijective_map_comp_whiskerLeft (G : C ⥤ D) [G.Monoidal] {A A' B x : C} [ExactPairing A A']
    {b : G.obj B ⟶ 𝟙_ D} (hb : Function.Bijective fun z : A' ⊗ x ⟶ B => G.map z ≫ b) :
    Function.Bijective fun y : x ⟶ A ⊗ B =>
      G.map y ≫ δ G A B ≫ G.obj A ◁ b ≫ (ρ_ (G.obj A)).hom := by
  let p : ExactPairing (G.obj A) (G.obj A') := Functor.Monoidal.mapExactPairing G A A'
  let E : (G.obj (A' ⊗ x) ⟶ 𝟙_ D) ≃ (G.obj x ⟶ G.obj A) :=
    ((Functor.Monoidal.μIso G A' x).symm.homFromEquiv).trans
      ((tensorLeftHomEquiv (G.obj x) (G.obj A) (G.obj A') (𝟙_ D)).trans
        (ρ_ (G.obj A)).homToEquiv)
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp
    ((E.bijective.comp hb).comp (tensorLeftHomEquiv x A A' B).symm.bijective)
  obtain ⟨z, rfl⟩ := (tensorLeftHomEquiv x A A' B).surjective y
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hη : @ExactPairing.coevaluation D _ _ _ _ p = ε G ≫ G.map (η_ A A') ≫ δ G A A' := rfl
  change ((λ_ (G.obj x)).inv ≫ @ExactPairing.coevaluation D _ _ _ _ p ▷ G.obj x ≫
    (α_ _ _ _).hom ≫ G.obj A ◁ (μ G A' x ≫ G.map z ≫ b)) ≫ (ρ_ (G.obj A)).hom =
      G.map ((λ_ x).inv ≫ η_ A A' ▷ x ≫ (α_ _ _ _).hom ≫ A ◁ z) ≫ δ G A B ≫ G.obj A ◁ b ≫
        (ρ_ (G.obj A)).hom
  rw [hη]
  simp

/-- **Products of universal families of functions** for a composite of two functors. -/
theorem isUniversalFor_functionMul {G : C ⥤ D} [G.Monoidal] {F : D ⥤ E} [F.Monoidal] {H : C ⥤ E}
    [H.Monoidal] (κ : G ⋙ F ≅ H) [NatTrans.IsMonoidal κ.hom] {A A' B x : C} [ExactPairing A A']
    {w : H.obj A ⟶ 𝟙_ E} {b : G.obj B ⟶ 𝟙_ D}
    (hb : (functionClass G b).IsUniversalFor (toSkeleton (A' ⊗ x)))
    (hw : (functionClass F (squareFunction (F := H) (S := G) (F₀ := F) (S' := 𝟭 E) κ.symm
      w)).IsUniversalFor (toSkeleton (G.obj x))) :
    (functionClass H (functionMul H w (squareFunction (F := G) (S := 𝟭 C) (F₀ := H) κ
      b))).IsUniversalFor (toSkeleton x) := by
  have e : squareFunction (F := H) (S := G) (F₀ := F) (S' := 𝟭 E) κ.symm w = κ.hom.app A ≫ w :=
    congrArg (κ.hom.app A ≫ ·) (Category.comp_id w)
  rw [e, FunctionClass.isUniversalFor_iff] at hw
  rw [FunctionClass.isUniversalFor_iff] at hb ⊢
  change Function.Bijective fun y : x ⟶ A ⊗ B =>
    H.map y ≫ functionMul H w (κ.inv.app B ≫ F.map b ≫ η F)
  have h₁ := NatTrans.IsMonoidal.tensor (τ := κ.hom) A B
  have h₂ : μ F (G.obj A) (G.obj B) ≫ F.map (μ G A B) ≫ κ.hom.app (A ⊗ B) =
    (κ.hom.app A ⊗ₘ κ.hom.app B) ≫ μ H A B := by simpa using h₁
  have h₃ : F.map (δ G A B ≫ G.obj A ◁ b ≫ (ρ_ (G.obj A)).hom) ≫ κ.hom.app A ≫ w =
      κ.hom.app (A ⊗ B) ≫ functionMul H w (κ.inv.app B ≫ F.map b ≫ η F) := by
    have h₄ : F.map (μ G A B) ≫ F.map (δ G A B) = 𝟙 _ := by rw [← F.map_comp]; simp
    have h₅ : μ F (G.obj A) (𝟙_ D) ≫ F.map (ρ_ (G.obj A)).hom =
        F.obj (G.obj A) ◁ η F ≫ (ρ_ _).hom := by
      rw [Functor.LaxMonoidal.right_unitality F]
      simp [← whiskerLeft_comp_assoc]
    rw [← cancel_epi (F.map (μ G A B)), ← cancel_epi (μ F (G.obj A) (G.obj B)), reassoc_of% h₂,
      functionMul, F.map_comp, F.map_comp, Category.assoc, Category.assoc, reassoc_of% h₄,
      ← μ_natural_right_assoc, reassoc_of% h₅, Functor.Monoidal.μ_δ_assoc,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc, tensorHom_def', Category.assoc,
      unitors_equal, rightUnitor_naturality, whiskerLeft_comp_assoc]
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp
    ((κ.app x).homFromEquiv.bijective.comp (hw.comp (bijective_map_comp_whiskerLeft G hb)))
  simp only [Function.comp_apply]
  rw [F.map_comp, Category.assoc, h₃]
  have h₅ := κ.hom.naturality y
  simp only [Functor.comp_map] at h₅
  rw [reassoc_of% h₅]
  simp [Iso.homFromEquiv]

end Products

end MainEquivalence

end

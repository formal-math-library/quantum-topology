import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingConjugate
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# 2-morphisms generated in closed form

A 2-morphism between endomorphisms of the unit is generated in closed form by a set of such
2-morphisms when it is built from them and pastings of a class of generators by composition and by
whiskering with endomorphisms of the unit. A 2-morphism is good when every way of closing it up,
tensoring with an identity and whiskering to the unit at both ends, is generated in closed form.
The good 2-morphisms are closed under all operations of the presented bicategory, so as soon as
the generators are good every 2-morphism is.

## Main definitions

* `SymmetricMonoidalPresentation.Free.IsClosedPasting`, `Free.IsGood`.

## Main results

* `SymmetricMonoidalPresentation.Free.isClosedPasting_of_generators`: if the generators are good,
  all 2-morphisms between endomorphisms of the unit are generated in closed form.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe u

variable {P : SymmetricMonoidalPresentation.{u}} (p : GeneratorClass P)
  (Q : ∀ ⦃f g : (unit : Free P) ⟶ unit⦄, (f ⟶ g) → Prop)

/-- The 2-morphisms between endomorphisms of the unit built from the given ones and pastings of
the class by composition and whiskering with endomorphisms of the unit. -/
inductive IsClosedPasting : ∀ {f g : (unit : Free P) ⟶ unit}, (f ⟶ g) → Prop
  /-- A given 2-morphism. -/
  | of {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (h : Q η) : IsClosedPasting η
  /-- A pasting. -/
  | pasting {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (h : IsPastingOf p η) : IsClosedPasting η
  /-- A composite. -/
  | comp {f g h : (unit : Free P) ⟶ unit} {η : f ⟶ g} {θ : g ⟶ h} (hη : IsClosedPasting η)
      (hθ : IsClosedPasting θ) : IsClosedPasting (η ≫ θ)
  /-- Whiskering on the left. -/
  | whiskerLeft (k : (unit : Free P) ⟶ unit) {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g}
      (hη : IsClosedPasting η) : IsClosedPasting (k ◁ η)
  /-- Whiskering on the right. -/
  | whiskerRight {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (hη : IsClosedPasting η)
      (k : (unit : Free P) ⟶ unit) : IsClosedPasting (η ▷ k)

/-- A 2-morphism closed up: tensored with an identity and whiskered to the unit at both ends. -/
abbrev inContext {a b : Free P} (c : Free P) (h : unit ⟶ tensorObj a c)
    (k : tensorObj b c ⟶ unit) {f g : a ⟶ b} (η : f ⟶ g) :
    h ≫ tensorHom f (𝟙 c) ≫ k ⟶ h ≫ tensorHom g (𝟙 c) ≫ k :=
  h ◁ (tensorHom₂ η (𝟙 (𝟙 c)) ▷ k)

/-- A 2-morphism is good when every closing up of it is generated in closed form. -/
def IsGood {a b : Free P} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ∀ (c : Free P) (h : unit ⟶ tensorObj a c) (k : tensorObj b c ⟶ unit),
    IsClosedPasting p Q (inContext c h k η)

variable {p Q}

/-- Conjugates of 2-morphisms generated in closed form are. -/
theorem IsClosedPasting.of_isConjugate {f g f' g' : (unit : Free P) ⟶ unit} {η : f ⟶ g}
    {η' : f' ⟶ g'} (h : IsConjugate p η η') (hη : IsClosedPasting p Q η') :
    IsClosedPasting p Q η := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  have : η = i.hom ≫ η' ≫ j.inv := by rw [← Category.assoc, ← e]; simp
  exact this ▸ .comp (.pasting hi.hom) (.comp hη (.pasting hj.inv))

/-- Conjugates of good 2-morphisms are good. -/
theorem IsGood.of_isConjugate {a b : Free P} {f g f' g' : a ⟶ b} {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : IsConjugate p η η') (hη : IsGood p Q η') : IsGood p Q η := fun c s t =>
  IsClosedPasting.of_isConjugate
    (((h.tensor (IsConjugate.refl _)).whiskerRight t).whiskerLeft s) (hη c s t)

/-- Pastings are good. -/
theorem IsGood.pasting {a b : Free P} {f g : a ⟶ b} {η : f ⟶ g} (h : IsPastingOf p η) :
    IsGood p Q η := fun _ _ _ =>
  .pasting (((h.tensor (.id _)).whiskerRight _).whiskerLeft _)

/-- Composites of good 2-morphisms are good. -/
theorem IsGood.comp {a b : Free P} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} (hη : IsGood p Q η)
    (hθ : IsGood p Q θ) : IsGood p Q (η ≫ θ) := fun c s t => by
  have e : inContext c s t (η ≫ θ) = inContext c s t η ≫ inContext c s t θ := by
    simp only [inContext]
    rw [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, ← HomFunctor.tensorHom₂_comp,
      Category.comp_id]
  exact e ▸ (hη c s t).comp (hθ c s t)

/-- Closing up a whiskering on the left is closing up further out. -/
theorem IsConjugate.inContext_whiskerLeft {a b c : Free P} (k : c ⟶ a) {f g : a ⟶ b} (η : f ⟶ g)
    (x : Free P) (s : unit ⟶ tensorObj c x) (t : tensorObj b x ⟶ unit) :
    IsConjugate p (inContext x s t (k ◁ η)) (inContext x (s ≫ tensorHom k (𝟙 x)) t η) :=
  ((((IsConjugate.tensor_whiskerLeft k η x).whiskerRight t).trans
    (IsConjugate.whisker_assoc _ _ _)).whiskerLeft s).trans
      (IsConjugate.comp_whiskerLeft _ _ _).symm

/-- Closing up a whiskering on the right is closing up further out. -/
theorem IsConjugate.inContext_whiskerRight {a b c : Free P} {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c)
    (x : Free P) (s : unit ⟶ tensorObj a x) (t : tensorObj c x ⟶ unit) :
    IsConjugate p (inContext x s t (η ▷ k)) (inContext x s (tensorHom k (𝟙 x) ≫ t) η) :=
  (((IsConjugate.tensor_whiskerRight η k x).whiskerRight t).trans
    (IsConjugate.whiskerRight_comp _ _ _)).whiskerLeft s

/-- Closing up a 2-morphism beside an identity is closing it up with the product of the objects. -/
theorem IsConjugate.inContext_tensor_id_obj {a b : Free P} {f g : a ⟶ b} (η : f ⟶ g)
    (x y : Free P) (s : unit ⟶ tensorObj (tensorObj a x) y)
    (t : tensorObj (tensorObj b x) y ⟶ unit) :
    IsConjugate p (inContext y s t (tensorHom₂ η (𝟙 (𝟙 x))))
      (inContext (tensorObj x y) (s ≫ (associator a x y).hom) ((associator b x y).inv ≫ t) η) :=
  (((((IsConjugate.tensor_id_id η x y).whiskerRight t).trans
    (IsConjugate.whiskerRight_comp _ _ _)).trans
      (IsConjugate.whisker_assoc _ _ _)).whiskerLeft s).trans
        (IsConjugate.comp_whiskerLeft _ _ _).symm

/-- Whiskering a good 2-morphism on the left gives a good one. -/
theorem IsGood.whiskerLeft {a b c : Free P} (k : c ⟶ a) {f g : a ⟶ b} {η : f ⟶ g}
    (hη : IsGood p Q η) : IsGood p Q (k ◁ η) := fun x s t =>
  IsClosedPasting.of_isConjugate (IsConjugate.inContext_whiskerLeft k η x s t) (hη x _ t)

/-- Whiskering a good 2-morphism on the right gives a good one. -/
theorem IsGood.whiskerRight {a b c : Free P} {f g : a ⟶ b} {η : f ⟶ g} (hη : IsGood p Q η)
    (k : b ⟶ c) : IsGood p Q (η ▷ k) := fun x s t =>
  IsClosedPasting.of_isConjugate (IsConjugate.inContext_whiskerRight η k x s t) (hη x s _)

/-- A good 2-morphism beside an identity is good. -/
theorem IsGood.tensor_id_obj {a b : Free P} {f g : a ⟶ b} {η : f ⟶ g} (hη : IsGood p Q η)
    (x : Free P) : IsGood p Q (tensorHom₂ η (𝟙 (𝟙 x))) := fun y s t =>
  IsClosedPasting.of_isConjugate (IsConjugate.inContext_tensor_id_obj η x y s t) (hη _ _ _)

/-- A good 2-morphism beside a 1-morphism is good. -/
theorem IsGood.tensor_id {a b c d : Free P} {f g : a ⟶ b} {η : f ⟶ g} (hη : IsGood p Q η)
    (k : c ⟶ d) : IsGood p Q (tensorHom₂ η (𝟙 k)) :=
  ((hη.tensor_id_obj c).whiskerRight _).of_isConjugate (IsConjugate.tensor_id η k)

/-- A good 2-morphism in the second factor is good. -/
theorem IsGood.id_tensor {a b c d : Free P} {f g : a ⟶ b} (k : c ⟶ d) {η : f ⟶ g}
    (hη : IsGood p Q η) : IsGood p Q (tensorHom₂ (𝟙 k) η) :=
  (((hη.tensor_id k).whiskerLeft _).whiskerRight _).of_isConjugate (IsConjugate.id_tensor k η)

/-- A tensor product of good 2-morphisms is good. -/
theorem IsGood.tensor {a b c d : Free P} {f g : a ⟶ b} {f' g' : c ⟶ d} {η : f ⟶ g}
    {θ : f' ⟶ g'} (hη : IsGood p Q η) (hθ : IsGood p Q θ) : IsGood p Q (tensorHom₂ η θ) := by
  have e : tensorHom₂ η θ = tensorHom₂ η (𝟙 f') ≫ tensorHom₂ (𝟙 g) θ := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp]
  exact e ▸ (hη.tensor_id f').comp (IsGood.id_tensor g hθ)

/-- A morphism out of the unit into a product with the unit, by its second component. -/
theorem eq_rightUnitor_inv_whiskerLeft {C : Type*} [Category C] [MonoidalCategory C] {X : C}
    (f : MonoidalCategoryStruct.tensorUnit C ⟶
      MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit C) X) :
    f = (MonoidalCategoryStruct.rightUnitor (MonoidalCategoryStruct.tensorUnit C)).inv ≫
      MonoidalCategoryStruct.whiskerLeft (MonoidalCategoryStruct.tensorUnit C)
        (f ≫ (MonoidalCategoryStruct.leftUnitor X).hom) := by
  simp [MonoidalCategory.unitors_equal]

/-- A 2-morphism out of the unit is good if all its whiskerings into the unit are generated in
closed form: closing up slides the rest past it. -/
theorem IsGood.of_unit {y : Free P} {u v : (unit : Free P) ⟶ y} {η : u ⟶ v}
    (h : ∀ q : y ⟶ unit, IsClosedPasting p Q (η ▷ q)) : IsGood p Q η := fun c s t => by
  let C := ClassCategory (Free (restrict p))
  let s₀ : (unit : Free P) ⟶ c := s ≫ (leftUnitor c).hom
  have hs : classOf p s = classOf p ((rightUnitor (unit : Free P)).hom ≫ tensorHom (𝟙 _) s₀) := by
    exact eq_rightUnitor_inv_whiskerLeft (C := C) (X := ⟨Free.mk c.word⟩) (classOf p s)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls hs
  refine IsClosedPasting.of_isConjugate ((IsConjugate.congr_whiskerLeft hi _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).trans ?_)) (h ((rightUnitor y).hom ≫
      tensorHom (𝟙 y) s₀ ≫ t))
  exact ((IsConjugate.whisker_assoc _ _ _).symm.trans
    ((IsConjugate.tensor_id_slide η s₀).whiskerRight t |>.trans
      (IsConjugate.whiskerRight_comp _ _ _))).whiskerLeft _ |>.trans
    ((IsConjugate.whisker_assoc _ _ _).symm.trans
      ((IsConjugate.rightUnitor_whiskerRight η).symm.whiskerRight _ |>.trans
        (IsConjugate.whiskerRight_comp _ _ _)))

/-- A 2-morphism between endomorphisms of the unit is closed up by unitors. -/
theorem IsConjugate.closed_inContext {f g : (unit : Free P) ⟶ unit} (η : f ⟶ g) :
    ∃ (s : (unit : Free P) ⟶ tensorObj unit unit) (t : tensorObj (unit : Free P) unit ⟶ unit),
      IsConjugate p η (inContext unit s t η) :=
  ⟨_, _, (IsConjugate.of_cancel η (isPastingIso_cohIso (.rightUnitorUnit _))).trans
    ((IsConjugate.rightUnitor_whiskerRight η).whiskerRight _ |>.trans
      (IsConjugate.whisker_assoc _ _ _))⟩

/-- A good 2-morphism between endomorphisms of the unit is generated in closed form. -/
theorem IsGood.isClosedPasting {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (hη : IsGood p Q η) :
    IsClosedPasting p Q η :=
  let ⟨_, _, h⟩ := IsConjugate.closed_inContext η
  IsClosedPasting.of_isConjugate h (hη unit _ _)

/-- If the generators are good, the class of every paragraph is. -/
theorem isGood_cellMk
    (h : ∀ {a b : Free P} {f g : a ⟶ b} (η : P.Hom₂ f g), IsGood p Q (ofHom₂ η))
    {a b : Word P.Obj} {f g : Sentence P.Hom a b}
    (η : P.toSymmetricMonoidalComputad.Paragraph f g) :
    IsGood p Q (cellMk (a := Free.mk a) (b := Free.mk b) (f := f) (g := g) η) := by
  induction η with
  | of η => exact h η
  | id f => exact .pasting (.id _)
  | coh c => exact .pasting (.coh _)
  | cohInv c => exact .pasting (.cohInv _)
  | comp η θ ihη ihθ => exact ihη.comp ihθ
  | whiskerLeft f η ih => exact ih.whiskerLeft _
  | whiskerRight η h' ih => exact ih.whiskerRight _
  | tensor η θ ihη ihθ => exact ihη.tensor ihθ

/-- If the generators are good, every 2-morphism is. -/
theorem isGood_of_generators
    (h : ∀ {a b : Free P} {f g : a ⟶ b} (η : P.Hom₂ f g), IsGood p Q (ofHom₂ η))
    {a b : Free P} {f g : a ⟶ b} (η : f ⟶ g) : IsGood p Q η :=
  Quotient.inductionOn η fun θ => isGood_cellMk h θ

/-- If the generators are good, every 2-morphism between endomorphisms of the unit is generated in
closed form. -/
theorem isClosedPasting_of_generators
    (h : ∀ {a b : Free P} {f g : a ⟶ b} (η : P.Hom₂ f g), IsGood p Q (ofHom₂ η))
    {f g : (unit : Free P) ⟶ unit} (η : f ⟶ g) : IsClosedPasting p Q η :=
  (isGood_of_generators h η).isClosedPasting

end Canon.SymmetricMonoidalPresentation.Free

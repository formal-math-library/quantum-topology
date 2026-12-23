/-
Morphisms of the category of coloured ribbon graphs up to the brackets of their rows.
-/
import Canon.Lemmas.RibbonDiagram.GraphCategory
import Canon.Lemmas.RibbonDiagram.SplitFigure

/-!
# Ribbon graphs up to the brackets of their rows

The rows of the category `RibbonDiagramB.Row C` carry brackets.  Two rows with the same ends are
joined by exactly one rebracketing, and two morphisms agree when they differ by rebracketings of
their rows.  This relation is compatible with composition and with the tensor product.
-/

universe v u

namespace RibbonDiagramB.Row

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' Z' X'' Y'' W : Row C}

/-- The entries of two rows side by side. -/
theorem ends_tensor (X Y : Row C) : ends (X ⊗ Y : Row C) = ends X ++ ends Y :=
  rfl

/-- The morphism `f` only changes the brackets of a row. -/
class IsRebracketing (f : X ⟶ Y) : Prop where
  /-- The morphism is the class of a rebracketing. -/
  exists_ofStruct : ∃ u : @Quiver.Hom (FreeMonoidalCategory (C × Bool)) _ X Y, f = ofStruct u

/-- There is at most one rebracketing from a row to another. -/
theorem IsRebracketing.eq (f g : X ⟶ Y) [hf : IsRebracketing f] [hg : IsRebracketing g] :
    f = g := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  exact congrArg ofStruct ((FreeMonoidalCategory.subsingleton_hom
    (X : FreeMonoidalCategory (C × Bool)) Y).elim u v)

instance (X : Row C) : IsRebracketing (𝟙 X) := ⟨_, (ofStruct_id X).symm⟩

instance (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsRebracketing f] [hg : IsRebracketing g] :
    IsRebracketing (f ≫ g) := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  exact ⟨_, (ofStruct_comp u v).symm⟩

instance (f : X ⟶ Y) (g : X' ⟶ Y') [hf : IsRebracketing f] [hg : IsRebracketing g] :
    IsRebracketing (f ⊗ₘ g) := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  exact ⟨_, (ofStruct_tensor u v).symm⟩

instance (X : Row C) (f : Y ⟶ Z) [IsRebracketing f] : IsRebracketing (X ◁ f) := by
  rw [← id_tensorHom]
  infer_instance

instance (f : Y ⟶ Z) [IsRebracketing f] (X : Row C) : IsRebracketing (f ▷ X) := by
  rw [← tensorHom_id]
  infer_instance

instance (X Y Z : Row C) : IsRebracketing (α_ X Y Z).hom := ⟨_, rfl⟩

instance (X Y Z : Row C) : IsRebracketing (α_ X Y Z).inv := ⟨_, rfl⟩

instance (X : Row C) : IsRebracketing (λ_ X).hom := ⟨_, rfl⟩

instance (X : Row C) : IsRebracketing (λ_ X).inv := ⟨_, rfl⟩

instance (X : Row C) : IsRebracketing (ρ_ X).hom := ⟨_, rfl⟩

instance (X : Row C) : IsRebracketing (ρ_ X).inv := ⟨_, rfl⟩

/-- The rebracketing between two rows with the same ends. -/
noncomputable def rebracket (h : ends X = ends Y) : X ⟶ Y :=
  ofStruct (nonempty_hom_of_ends_eq h).some

instance (h : ends X = ends Y) : IsRebracketing (rebracket h) := ⟨_, rfl⟩

/-- A rebracketing keeps the ends of a row. -/
theorem IsRebracketing.ends_eq (f : X ⟶ Y) [hf : IsRebracketing f] : ends X = ends Y := by
  obtain ⟨u, -⟩ := hf
  exact ends_eq_of_hom u

/-- Two morphisms agree up to the brackets of their rows. -/
def Agree (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ (a : X ⟶ X') (b : Y ⟶ Y'), IsRebracketing a ∧ IsRebracketing b ∧ f ≫ b = a ≫ g

namespace Agree

variable {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''}

theorem refl (f : X ⟶ Y) : Agree f f :=
  ⟨𝟙 X, 𝟙 Y, inferInstance, inferInstance, by simp⟩

theorem of_eq {f g : X ⟶ Y} (h : f = g) : Agree f g :=
  h ▸ refl f

theorem symm (h : Agree f g) : Agree g f := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨rebracket (IsRebracketing.ends_eq a).symm, rebracket (IsRebracketing.ends_eq b).symm,
    inferInstance, inferInstance, ?_⟩
  have h1 : a ≫ rebracket (IsRebracketing.ends_eq a).symm = 𝟙 X := IsRebracketing.eq _ _
  have h2 : rebracket (IsRebracketing.ends_eq a).symm ≫ a = 𝟙 X' := IsRebracketing.eq _ _
  have h3 : b ≫ rebracket (IsRebracketing.ends_eq b).symm = 𝟙 Y := IsRebracketing.eq _ _
  calc g ≫ rebracket (IsRebracketing.ends_eq b).symm
      = rebracket (IsRebracketing.ends_eq a).symm ≫ (a ≫ g) ≫
          rebracket (IsRebracketing.ends_eq b).symm := by
        rw [Category.assoc, ← Category.assoc, h2, Category.id_comp]
    _ = _ := by rw [← h, Category.assoc, h3, Category.comp_id]

theorem trans (h₁ : Agree f g) (h₂ : Agree g h) : Agree f h := by
  obtain ⟨a, b, ha, hb, h₁⟩ := h₁
  obtain ⟨a', b', ha', hb', h₂⟩ := h₂
  exact ⟨a ≫ a', b ≫ b', inferInstance, inferInstance, by
    rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]⟩

/-- Morphisms between the same rows that agree up to brackets are equal. -/
theorem eq {f g : X ⟶ Y} (h : Agree f g) : f = g := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  rw [IsRebracketing.eq a (𝟙 X), IsRebracketing.eq b (𝟙 Y), Category.comp_id,
    Category.id_comp] at h
  exact h

/-- A rebracketing below a morphism is not seen. -/
theorem of_comp_left (a : X' ⟶ X) [ha : IsRebracketing a] (f : X ⟶ Y) : Agree (a ≫ f) f :=
  ⟨a, 𝟙 Y, ha, inferInstance, Category.comp_id _⟩

/-- A rebracketing above a morphism is not seen. -/
theorem of_comp_right (f : X ⟶ Y) (b : Y ⟶ Y') [hb : IsRebracketing b] : Agree (f ≫ b) f :=
  Agree.symm ⟨𝟙 X, b, inferInstance, hb, (Category.id_comp _).symm⟩

/-- Rebracketings of rows with the same ends agree. -/
theorem of_isRebracketing (f : X ⟶ Y) (g : X' ⟶ Y') [IsRebracketing f] [IsRebracketing g]
    (h : ends X = ends X') : Agree f g :=
  ⟨rebracket h, rebracket (((IsRebracketing.ends_eq f).symm.trans h).trans
    (IsRebracketing.ends_eq g)), inferInstance, inferInstance, IsRebracketing.eq _ _⟩

/-- Composites of morphisms that agree. -/
theorem comp {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g₁ : X' ⟶ Y'} {g₂ : Y' ⟶ Z'} (h₁ : Agree f₁ g₁)
    (h₂ : Agree f₂ g₂) : Agree (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  obtain ⟨a, b, ha, hb, h₁⟩ := h₁
  obtain ⟨b', c, hb', hc, h₂⟩ := h₂
  obtain rfl := IsRebracketing.eq b b'
  exact ⟨a, c, ha, hc, by rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]⟩

/-- Tensor products of morphisms that agree. -/
theorem tensor {f₁ : X ⟶ Y} {f₂ : X' ⟶ Y'} {A B A' B' : Row C} {g₁ : A ⟶ B} {g₂ : A' ⟶ B'}
    (h₁ : Agree f₁ g₁) (h₂ : Agree f₂ g₂) : Agree (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  obtain ⟨a, b, ha, hb, h₁⟩ := h₁
  obtain ⟨a', b', ha', hb', h₂⟩ := h₂
  exact ⟨a ⊗ₘ a', b ⊗ₘ b', inferInstance, inferInstance, by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, h₂]⟩

/-- Morphisms that agree, beside rows with the same ends on the left. -/
theorem whiskerLeft {P P' : Row C} (hP : ends P = ends P') (h : Agree f g) :
    Agree (P ◁ f) (P' ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (of_isRebracketing _ _ hP).tensor h

/-- Morphisms that agree, beside rows with the same ends on the right. -/
theorem whiskerRight {Q Q' : Row C} (h : Agree f g) (hQ : ends Q = ends Q') :
    Agree (f ▷ Q) (g ▷ Q') := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact h.tensor (of_isRebracketing _ _ hQ)

/-- Two rows on the left of a morphism. -/
theorem whiskerLeft_whiskerLeft (P Q : Row C) (f : X ⟶ Y) : Agree (P ◁ Q ◁ f) ((P ⊗ Q) ◁ f) :=
  ⟨(α_ P Q X).inv, (α_ P Q Y).inv, inferInstance, inferInstance, by simp⟩

/-- Two rows on the right of a morphism. -/
theorem whiskerRight_whiskerRight (f : X ⟶ Y) (P Q : Row C) : Agree (f ▷ P ▷ Q) (f ▷ (P ⊗ Q)) :=
  ⟨(α_ X P Q).hom, (α_ Y P Q).hom, inferInstance, inferInstance, by simp⟩

/-- Rows on both sides of a morphism. -/
theorem whiskerLeft_whiskerRight (P : Row C) (f : X ⟶ Y) (Q : Row C) :
    Agree ((P ◁ f) ▷ Q) (P ◁ (f ▷ Q)) :=
  ⟨(α_ P X Q).hom, (α_ P Y Q).hom, inferInstance, inferInstance, by simp⟩

/-- The empty row on the left of a morphism. -/
theorem unit_whiskerLeft (f : X ⟶ Y) : Agree (𝟙_ (Row C) ◁ f) f :=
  ⟨(λ_ X).hom, (λ_ Y).hom, inferInstance, inferInstance, by simp⟩

/-- The empty row on the right of a morphism. -/
theorem whiskerRight_unit (f : X ⟶ Y) : Agree (f ▷ 𝟙_ (Row C)) f :=
  ⟨(ρ_ X).hom, (ρ_ Y).hom, inferInstance, inferInstance, by simp⟩

end Agree

end RibbonDiagramB.Row

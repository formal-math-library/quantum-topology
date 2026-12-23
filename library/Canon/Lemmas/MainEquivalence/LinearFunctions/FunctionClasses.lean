import Canon.Lemmas.MainEquivalence.LinearFunctions.Multiplication
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Classes of functions

Let `F` be a braided monoidal functor, for example pullback of sheaves along a map `Z ⟶ Y`.  An
arrow `F X ⟶ 𝟙` is a family of functions on `Z`, linear in `X`.  Such families up to isomorphisms of
`X` are a commutative monoid.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Selinger, A survey of graphical languages for monoidal categories, arXiv:0908.3347,
Sections 3.1 and 3.3; Heunen, Vicary, Categorical Quantum Mechanics: An Introduction (lecture
notes), Definition 1.28.

## Main definitions

* `MainEquivalence.FunctionClass F`: the classes, with `MainEquivalence.functionClass`.
* `MainEquivalence.FunctionClass.object`: the classes of the objects.
* `MainEquivalence.FunctionClass.map`: images in squares of monoidal functors.
-/

noncomputable section

universe v v' u u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

/-- Isomorphisms of functors that are identities of objects have such inverses. -/
theorem exists_inv_app_eq_eqToHom {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {P Q : A ⥤ B} (i : P ≅ Q) {X : A} (h : ∃ p, i.hom.app X = eqToHom p) :
    ∃ p, i.inv.app X = eqToHom p := by
  obtain ⟨p, h⟩ := h
  refine ⟨p.symm, ?_⟩
  rw [← cancel_epi (i.hom.app X), Iso.hom_inv_id_app, h]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D]

/-- Linear families of functions are isomorphic when an isomorphism of the objects takes one to the
other. -/
def functionSetoid (F : C ⥤ D) : Setoid (Σ X : C, F.obj X ⟶ 𝟙_ D) where
  r a b := ∃ i : a.1 ≅ b.1, F.map i.hom ≫ b.2 = a.2
  iseqv := ⟨fun a => ⟨Iso.refl _, by simp⟩, fun ⟨i, h⟩ => ⟨i.symm, by simp [← h]⟩,
    fun ⟨i, h⟩ ⟨j, h'⟩ => ⟨i ≪≫ j, by simp [← h, ← h']⟩⟩

/-- **Linear families of functions** up to isomorphism. -/
def FunctionClass (F : C ⥤ D) : Type (max u v') :=
  Quotient (functionSetoid F)

/-- The class of a family. -/
def functionClass (F : C ⥤ D) {X : C} (a : F.obj X ⟶ 𝟙_ D) : FunctionClass F :=
  Quotient.mk (functionSetoid F) ⟨X, a⟩

omit [MonoidalCategory C] in
/-- Families have one class exactly when they are isomorphic. -/
theorem functionClass_eq_iff {F : C ⥤ D} {X Y : C} {a : F.obj X ⟶ 𝟙_ D} {b : F.obj Y ⟶ 𝟙_ D} :
    functionClass F a = functionClass F b ↔ ∃ i : X ≅ Y, F.map i.hom ≫ b = a :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Products of functions are natural. -/
theorem map_tensorHom_comp_functionMul {F : C ⥤ D} [F.Monoidal] {X X' Y Y' : C} (p : X' ⟶ X)
    (q : Y' ⟶ Y) (a : F.obj X ⟶ 𝟙_ D) (b : F.obj Y ⟶ 𝟙_ D) :
    F.map (p ⊗ₘ q) ≫ functionMul F a b = functionMul F (F.map p ≫ a) (F.map q ≫ b) := by
  rw [tensorHom_def, F.map_comp, Category.assoc, map_whiskerLeft_comp_functionMul,
    map_whiskerRight_comp_functionMul]

section Braided

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- Products of functions commute. -/
theorem map_braiding_comp_functionMul {X Y : C} (a : F.obj X ⟶ 𝟙_ D) (b : F.obj Y ⟶ 𝟙_ D) :
    F.map (β_ X Y).hom ≫ functionMul F b a = functionMul F a b := by
  have h : F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ _ _).hom := by
    simp
  rw [functionMul, reassoc_of% h, ← BraidedCategory.braiding_naturality_assoc, functionMul,
    braiding_leftUnitor, unitors_equal]

instance : CommMonoid (FunctionClass F) where
  mul := Quotient.map₂ (fun a b => ⟨a.1 ⊗ b.1, functionMul F a.2 b.2⟩) fun _ _ ⟨i, h⟩ _ _ ⟨j, h'⟩ =>
    ⟨i ⊗ᵢ j, (map_tensorHom_comp_functionMul _ _ _ _).trans (congrArg₂ _ h h')⟩
  one := functionClass F (η F)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact functionClass_eq_iff.2 ⟨α_ _ _ _, map_associator_comp_functionMul⟩
  one_mul := by
    rintro ⟨a⟩
    exact functionClass_eq_iff.2 ⟨λ_ _, functionMul_η_left.symm⟩
  mul_one := by
    rintro ⟨a⟩
    exact functionClass_eq_iff.2 ⟨ρ_ _, functionMul_η_right.symm⟩
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact functionClass_eq_iff.2 ⟨β_ _ _, map_braiding_comp_functionMul F _ _⟩

/-- The product of two families. -/
theorem functionClass_mul {X Y : C} (a : F.obj X ⟶ 𝟙_ D) (b : F.obj Y ⟶ 𝟙_ D) :
    functionClass F a * functionClass F b = functionClass F (functionMul F a b) :=
  rfl

/-- The class of the object of a family. -/
def FunctionClass.object : FunctionClass F →* Skeleton C where
  toFun := Quotient.map Sigma.fst fun _ _ ⟨i, _⟩ => ⟨i⟩
  map_one' := rfl
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    exact Skeleton.toSkeleton_tensorObj a.1 b.1

/-- The class of the object of a family `F X ⟶ 𝟙` is the class of `X`. -/
theorem FunctionClass.object_functionClass {X : C} (a : F.obj X ⟶ 𝟙_ D) :
    FunctionClass.object F (functionClass F a) = toSkeleton X :=
  rfl

end Braided

section Squares

variable {C₀ : Type u} [Category.{v} C₀] {D₀ : Type u'} [Category.{v'} D₀] [MonoidalCategory D₀]
  {F : C ⥤ D} {F₀ : C₀ ⥤ D₀} {S : C ⥤ C₀} {S' : D ⥤ D₀} [S'.Monoidal] (e : F ⋙ S' ≅ S ⋙ F₀)

/-- The image of a family in a square of functors. -/
def squareFunction {X : C} (a : F.obj X ⟶ 𝟙_ D) : F₀.obj (S.obj X) ⟶ 𝟙_ D₀ :=
  e.inv.app X ≫ S'.map a ≫ η S'

omit [MonoidalCategory C] in
/-- Images of families are natural. -/
theorem squareFunction_comp {X Y : C} (x : X ⟶ Y) (b : F.obj Y ⟶ 𝟙_ D) :
    squareFunction e (F.map x ≫ b) = F₀.map (S.map x) ≫ squareFunction e b := by
  have h := e.inv.naturality x
  simp only [Functor.comp_map] at h
  simp [squareFunction, reassoc_of% h]

variable [MonoidalCategory C₀] [S.Monoidal]

section

variable [F.Monoidal] [F₀.Monoidal] [NatTrans.IsMonoidal e.hom]

/-- The image of the constant `1`. -/
theorem squareFunction_η : squareFunction e (η F) = F₀.map (η S) ≫ η F₀ := by
  have h := NatTrans.IsMonoidal.unit (τ := e.hom)
  simp only [comp_ε, Functor.comp_obj, Category.assoc] at h
  rw [← cancel_epi (ε F₀ ≫ F₀.map (ε S)), ← h]
  have h₁ : F₀.map (ε S) ≫ F₀.map (η S) = 𝟙 _ := by rw [← F₀.map_comp]; simp
  have h₂ : S'.map (ε F) ≫ S'.map (η F) = 𝟙 _ := by rw [← S'.map_comp]; simp
  simp only [Category.assoc, squareFunction, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% h, reassoc_of% h₁, reassoc_of% h₂]
  simp

/-- The image of a product. -/
theorem squareFunction_mul {X Y : C} (a : F.obj X ⟶ 𝟙_ D) (b : F.obj Y ⟶ 𝟙_ D) :
    squareFunction e (functionMul F a b) =
      F₀.map (δ S X Y) ≫ functionMul F₀ (squareFunction e a) (squareFunction e b) := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  simp only [comp_μ, Functor.comp_obj, Category.assoc] at h
  have h₁ : F₀.map (μ S X Y) ≫ F₀.map (δ S X Y) = 𝟙 _ := by rw [← F₀.map_comp]; simp
  have h₂ : S'.map (μ F X Y) ≫ S'.map (functionMul F a b) = S'.map ((a ⊗ₘ b) ≫ (λ_ _).hom) := by
    rw [← S'.map_comp]
    simp [functionMul]
  have h₃ (X : C) (a : F.obj X ⟶ 𝟙_ D) : e.hom.app X ≫ squareFunction e a = S'.map a ≫ η S' := by
    simp [squareFunction]
  have h₄ : μ S' (𝟙_ D) (𝟙_ D) ≫ S'.map (λ_ (𝟙_ D)).hom ≫ η S' = (η S' ⊗ₘ η S') ≫ (λ_ _).hom := by
    rw [← cancel_epi (ε S' ▷ S'.obj (𝟙_ D))]
    simp [tensorHom_def]
  rw [← cancel_epi (μ S' (F.obj X) (F.obj Y) ≫ S'.map (μ F X Y) ≫ e.hom.app (X ⊗ Y))]
  simp only [Category.assoc]
  rw [h₃, reassoc_of% h₂, reassoc_of% h, reassoc_of% h₁, functionMul, S'.map_comp, Category.assoc,
    ← μ_natural_assoc, h₄]
  simp [tensorHom_comp_tensorHom_assoc, h₃]

end

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory C₀] [BraidedCategory D₀]
  [F.Braided] [F₀.Braided] [NatTrans.IsMonoidal e.hom]

/-- **Images of classes** in a square of monoidal functors. -/
def FunctionClass.map : FunctionClass F →* FunctionClass F₀ where
  toFun := Quotient.map (fun a => ⟨S.obj a.1, squareFunction e a.2⟩) fun a b ⟨i, h⟩ =>
    ⟨S.mapIso i, (squareFunction_comp e i.hom b.2).symm.trans (congrArg _ h)⟩
  map_one' := functionClass_eq_iff.2 ⟨(Functor.Monoidal.εIso S).symm, (squareFunction_η e).symm⟩
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    exact functionClass_eq_iff.2 ⟨(Functor.Monoidal.μIso S _ _).symm,
      (squareFunction_mul e a.2 b.2).symm⟩

/-- The image of the class of a family. -/
theorem FunctionClass.map_functionClass {X : C} (a : F.obj X ⟶ 𝟙_ D) :
    FunctionClass.map e (functionClass F a) = functionClass F₀ (squareFunction e a) :=
  rfl

end Squares

section Composites

variable {C₀ C₁ : Type u} [Category.{v} C₀] [Category.{v} C₁] {D₀ D₁ : Type u'} [Category.{v'} D₀]
  [Category.{v'} D₁] [MonoidalCategory D₀] [MonoidalCategory D₁] {F : C ⥤ D} {F₀ : C₀ ⥤ D₀}
  {F₁ : C₁ ⥤ D₁} {S : C ⥤ C₀} {S₁ : C₀ ⥤ C₁} {S₂ : C ⥤ C₁} {G : D ⥤ D₀} {G₁ : D₀ ⥤ D₁} {G₂ : D ⥤ D₁}
  [G.Monoidal] [G₁.Monoidal] [G₂.Monoidal] (e : F ⋙ G ≅ S ⋙ F₀) (e₁ : F₀ ⋙ G₁ ≅ S₁ ⋙ F₁)
  (e₂ : F ⋙ G₂ ≅ S₂ ⋙ F₁) (κ : S ⋙ S₁ ≅ S₂) (ν : G ⋙ G₁ ≅ G₂) [NatTrans.IsMonoidal ν.hom]

omit [MonoidalCategory C] in
/-- Images in strict squares compose. -/
theorem functionClass_squareFunction_squareFunction {X : C} (a : F.obj X ⟶ 𝟙_ D)
    (he : ∃ p, e.hom.app X = eqToHom p) (he₁ : ∃ p, e₁.hom.app (S.obj X) = eqToHom p)
    (he₂ : ∃ p, e₂.hom.app X = eqToHom p) (hκ : ∃ p, κ.hom.app X = eqToHom p)
    (hν : ∃ p, ν.hom.app (F.obj X) = eqToHom p) :
    functionClass F₁ (squareFunction e₁ (squareFunction e a)) =
      functionClass F₁ (squareFunction e₂ a) := by
  obtain ⟨p, he⟩ := exists_inv_app_eq_eqToHom e he
  obtain ⟨p₁, he₁⟩ := exists_inv_app_eq_eqToHom e₁ he₁
  obtain ⟨p₂, he₂⟩ := exists_inv_app_eq_eqToHom e₂ he₂
  obtain ⟨q, hκ⟩ := hκ
  obtain ⟨r, hν'⟩ := hν
  refine functionClass_eq_iff.2 ⟨κ.app X, ?_⟩
  have hn := ν.hom.naturality a
  have hη : ν.hom.app (𝟙_ D) ≫ η G₂ = G₁.map (η G) ≫ η G₁ := by
    have hu := NatTrans.IsMonoidal.unit (τ := ν.hom)
    rw [← cancel_epi (ε G₁ ≫ G₁.map (ε G))]
    simp only [comp_ε, Category.assoc] at hu
    simp only [Category.assoc]
    rw [reassoc_of% hu]
    simp [← Functor.map_comp_assoc]
  simp only [squareFunction, he, he₁, he₂, Iso.app_hom, hκ, eqToHom_map, Functor.map_comp,
    Category.assoc, ← hη]
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, hν']
  simp

end Composites

end MainEquivalence

end

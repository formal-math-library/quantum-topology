import Canon.Other.Proofs.Lemmas.Category.Monoidal.Descent

/-!
# Monoidal descent along middle isomorphisms

For a monoidal functor with morphisms `θ i : Φ (l i) ⟶ Φ (r i)` that cross every object through
fixed morphisms of the source, the morphisms `Φ z ◁ θ i` absorb tensor products with values of
`Φ` on either side. So a functor that respects them extends monoidally in the sense of
`Canon.ExtendsAlong`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v₁ v₂ u u₁ u₂ w

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {ι : Type w} {l r : ι → X}

section

variable (Φ : X ⥤ P) [Φ.Monoidal] (θ : ∀ i, Φ.obj (l i) ⟶ Φ.obj (r i))

/-- A middle morphism with an object tensored on the left, between values of the functor. -/
def whiskeredMiddle (z : X) (i : ι) : Φ.obj (z ⊗ l i) ⟶ Φ.obj (z ⊗ r i) :=
  δ Φ z (l i) ≫ Φ.obj z ◁ θ i ≫ μ Φ z (r i)

/-- The whiskered middle morphisms, as a family of morphisms between values of the functor. -/
inductive IsWhiskeredMiddle : ∀ ⦃x y : X⦄, (Φ.obj x ⟶ Φ.obj y) → Prop
  /-- A whiskered middle morphism is one. -/
  | mk (z : X) (i : ι) : IsWhiskeredMiddle (whiskeredMiddle Φ θ z i)

/-- Whiskered middle morphisms are natural in the whiskering object. -/
@[reassoc]
theorem whiskeredMiddle_naturality {z z' : X} (h : z ⟶ z') (i : ι) :
    Φ.map (h ▷ l i) ≫ whiskeredMiddle Φ θ z' i =
      whiskeredMiddle Φ θ z i ≫ Φ.map (h ▷ r i) := by
  simp only [whiskeredMiddle, Category.assoc]
  rw [← δ_natural_left_assoc, ← whisker_exchange_assoc, μ_natural_left]

/-- The middle morphism tensored with the unit is the middle morphism, up to the unitors. -/
theorem whiskeredMiddle_unit (i : ι) :
    whiskeredMiddle Φ θ (𝟙_ X) i = Φ.map (λ_ (l i)).hom ≫ θ i ≫ Φ.map (λ_ (r i)).inv := by
  have h₁ : δ Φ (𝟙_ X) (l i) = Φ.map (λ_ (l i)).hom ≫ (λ_ _).inv ≫ ε Φ ▷ Φ.obj (l i) := by
    rw [Functor.Monoidal.map_leftUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.Monoidal.whiskerRight_η_ε,
      Category.comp_id]
  have h₂ : ε Φ ▷ Φ.obj (r i) ≫ μ Φ (𝟙_ X) (r i) = (λ_ _).hom ≫ Φ.map (λ_ (r i)).inv := by
    simp
  rw [whiskeredMiddle, h₁]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, h₂, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- Tensoring a whiskered middle morphism on the left gives one. -/
theorem whiskerLeft_whiskeredMiddle (y z : X) (i : ι) :
    δ Φ y (z ⊗ l i) ≫ Φ.obj y ◁ whiskeredMiddle Φ θ z i ≫ μ Φ y (z ⊗ r i) =
      Φ.map (α_ y z (l i)).inv ≫ whiskeredMiddle Φ θ (y ⊗ z) i ≫ Φ.map (α_ y z (r i)).hom := by
  have h₁ : δ Φ y (z ⊗ l i) ≫ Φ.obj y ◁ δ Φ z (l i) = Φ.map (α_ y z (l i)).inv ≫
      δ Φ (y ⊗ z) (l i) ≫ δ Φ y z ▷ Φ.obj (l i) ≫ (α_ _ _ _).hom := by simp
  have h₂ : Φ.obj y ◁ μ Φ z (r i) ≫ μ Φ y (z ⊗ r i) = (α_ _ _ _).inv ≫
      μ Φ y z ▷ Φ.obj (r i) ≫ μ Φ (y ⊗ z) (r i) ≫ Φ.map (α_ y z (r i)).hom := by simp
  simp only [whiskeredMiddle, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₁, h₂, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    ← whisker_exchange_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc]

variable {Φ θ} {κ : ∀ i y, l i ⊗ y ⟶ y ⊗ l i} {κ' : ∀ i y, y ⊗ r i ⟶ r i ⊗ y}

/-- Tensoring a whiskered middle morphism on the right gives one, when the middle morphisms cross
objects. -/
theorem whiskerRight_whiskeredMiddle
    (hκ : ∀ i y, δ Φ (l i) y ≫ θ i ▷ Φ.obj y ≫ μ Φ (r i) y =
      Φ.map (κ i y) ≫ whiskeredMiddle Φ θ y i ≫ Φ.map (κ' i y))
    (z : X) (i : ι) (y : X) :
    δ Φ (z ⊗ l i) y ≫ whiskeredMiddle Φ θ z i ▷ Φ.obj y ≫ μ Φ (z ⊗ r i) y =
      Φ.map ((α_ z (l i) y).hom ≫ z ◁ κ i y ≫ (α_ z y (l i)).inv) ≫
        whiskeredMiddle Φ θ (z ⊗ y) i ≫
          Φ.map ((α_ z y (r i)).hom ≫ z ◁ κ' i y ≫ (α_ z (r i) y).inv) := by
  have h₁ : δ Φ (z ⊗ l i) y ≫ whiskeredMiddle Φ θ z i ▷ Φ.obj y ≫ μ Φ (z ⊗ r i) y =
      Φ.map (α_ z (l i) y).hom ≫ δ Φ z (l i ⊗ y) ≫
        Φ.obj z ◁ (δ Φ (l i) y ≫ θ i ▷ Φ.obj y ≫ μ Φ (r i) y) ≫ μ Φ z (r i ⊗ y) ≫
          Φ.map (α_ z (r i) y).inv := by
    have e₁ : δ Φ (z ⊗ l i) y ≫ δ Φ z (l i) ▷ Φ.obj y = Φ.map (α_ z (l i) y).hom ≫
        δ Φ z (l i ⊗ y) ≫ Φ.obj z ◁ δ Φ (l i) y ≫ (α_ _ _ _).inv := by simp
    have e₂ : μ Φ z (r i) ▷ Φ.obj y ≫ μ Φ (z ⊗ r i) y = (α_ _ _ _).hom ≫
        Φ.obj z ◁ μ Φ (r i) y ≫ μ Φ z (r i ⊗ y) ≫ Φ.map (α_ z (r i) y).inv := by simp
    simp only [whiskeredMiddle, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% e₁, e₂, associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]
  rw [h₁, hκ]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.map_comp]
  rw [δ_natural_right_assoc, μ_natural_right_assoc]
  have h₂ := whiskerLeft_whiskeredMiddle Φ θ z y i
  rw [reassoc_of% h₂]

end

variable {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  {box : X ⥤ P} [box.Monoidal] {mid : ∀ i, box.obj (l i) ⟶ box.obj (r i)}
  {F : X ⥤ E} [F.Monoidal] {θ : ∀ i, F.obj (l i) ⟶ F.obj (r i)}
  {κ : ∀ i y, l i ⊗ y ⟶ y ⊗ l i} {κ' : ∀ i y, y ⊗ r i ⟶ r i ⊗ y}
  {S : ObjectProperty (P ⥤ E)}

section

variable {G : P ⥤ E} (α : box ⋙ G ≅ F)

omit [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory E] [box.Monoidal] [F.Monoidal] in
/-- Morphisms between values that correspond stay corresponding when composed with images. -/
theorem map_conj_comp {x x' y y' : X} (f : x ⟶ x') {g : box.obj x' ⟶ box.obj y}
    {g' : F.obj x' ⟶ F.obj y} (hg : G.map g ≫ α.hom.app y = α.hom.app x' ≫ g') (f' : y ⟶ y') :
    G.map (box.map f ≫ g ≫ box.map f') ≫ α.hom.app y' =
      α.hom.app x ≫ F.map f ≫ g' ≫ F.map f' := by
  have h₁ : G.map (box.map f') ≫ α.hom.app y' = α.hom.app y ≫ F.map f' := α.hom.naturality f'
  have h₂ : G.map (box.map f) ≫ α.hom.app x' = α.hom.app x ≫ F.map f := α.hom.naturality f
  simp only [G.map_comp, Category.assoc]
  rw [h₁, reassoc_of% hg, reassoc_of% h₂]

omit [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory E] [box.Monoidal] [F.Monoidal] in
/-- Morphisms between values that correspond after composition with images of isomorphisms
correspond. -/
theorem map_conj_cancel {x x' y y' : X} (f : x ⟶ x') (f' : y ⟶ y') [IsIso f] [IsIso f']
    (g : box.obj x' ⟶ box.obj y) (g' : F.obj x' ⟶ F.obj y)
    (h : G.map (box.map f ≫ g ≫ box.map f') ≫ α.hom.app y' =
      α.hom.app x ≫ F.map f ≫ g' ≫ F.map f') :
    G.map g ≫ α.hom.app y = α.hom.app x' ≫ g' := by
  have h₁ : G.map (box.map f') ≫ α.hom.app y' = α.hom.app y ≫ F.map f' := α.hom.naturality f'
  have h₂ : α.hom.app x ≫ F.map f = G.map (box.map f) ≫ α.hom.app x' :=
    (α.hom.naturality f).symm
  rw [← cancel_epi (G.map (box.map f)), ← cancel_mono (F.map f')]
  simp only [G.map_comp, Category.assoc] at h ⊢
  rw [← h₁, h, reassoc_of% h₂]

variable (hα : ∀ z i, G.map (whiskeredMiddle box mid z i) ≫ α.hom.app (z ⊗ r i) =
  α.hom.app (z ⊗ l i) ≫ whiskeredMiddle F θ z i)

include hα

/-- Corresponding whiskered middle morphisms correspond after tensoring on the right. -/
theorem map_whiskerRight_middle
    (hb : ∀ i y, δ box (l i) y ≫ mid i ▷ box.obj y ≫ μ box (r i) y =
      box.map (κ i y) ≫ whiskeredMiddle box mid y i ≫ box.map (κ' i y))
    (hF : ∀ i y, δ F (l i) y ≫ θ i ▷ F.obj y ≫ μ F (r i) y =
      F.map (κ i y) ≫ whiskeredMiddle F θ y i ≫ F.map (κ' i y))
    ⦃x x' : X⦄ (f : box.obj x ⟶ box.obj x') (y : X) (hf : IsWhiskeredMiddle box mid f) :
    G.map (δ box x y ≫ f ▷ box.obj y ≫ μ box x' y) ≫ α.hom.app (x' ⊗ y) =
      α.hom.app (x ⊗ y) ≫ δ F x y ≫
        (α.inv.app x ≫ G.map f ≫ α.hom.app x') ▷ F.obj y ≫ μ F x' y := by
  obtain ⟨z, i⟩ := hf
  rw [whiskerRight_whiskeredMiddle hb, map_conj_comp α _ (hα _ i), hα, α.inv_hom_id_app_assoc,
    whiskerRight_whiskeredMiddle hF]

/-- Corresponding whiskered middle morphisms correspond after tensoring on the left. -/
theorem map_whiskerLeft_middle ⦃x x' : X⦄ (f : box.obj x ⟶ box.obj x') (y : X)
    (hf : IsWhiskeredMiddle box mid f) :
    G.map (δ box y x ≫ box.obj y ◁ f ≫ μ box y x') ≫ α.hom.app (y ⊗ x') =
      α.hom.app (y ⊗ x) ≫ δ F y x ≫
        F.obj y ◁ (α.inv.app x ≫ G.map f ≫ α.hom.app x') ≫ μ F y x' := by
  obtain ⟨z, i⟩ := hf
  rw [whiskerLeft_whiskeredMiddle, map_conj_comp α _ (hα _ i), hα, α.inv_hom_id_app_assoc,
    whiskerLeft_whiskeredMiddle]

end

/-- A functor that respects whiskered middle morphisms and restricts to a monoidal functor is
monoidal, compatibly with the restriction. -/
theorem ExtendsAlong.exists_monoidal_middle (hS : ExtendsAlong box (IsWhiskeredMiddle box mid) S)
    (hb : ∀ i y, δ box (l i) y ≫ mid i ▷ box.obj y ≫ μ box (r i) y =
      box.map (κ i y) ≫ whiskeredMiddle box mid y i ≫ box.map (κ' i y))
    (hF : ∀ i y, δ F (l i) y ≫ θ i ▷ F.obj y ≫ μ F (r i) y =
      F.map (κ i y) ≫ whiskeredMiddle F θ y i ≫ F.map (κ' i y))
    {G : P ⥤ E} (hG : S G) (α : box ⋙ G ≅ F)
    (hα : ∀ z i, G.map (whiskeredMiddle box mid z i) ≫ α.hom.app (z ⊗ r i) =
      α.hom.app (z ⊗ l i) ≫ whiskeredMiddle F θ z i) :
    ∃ _ : G.Monoidal,
      (∀ x y, μ G (box.obj x) (box.obj y) ≫ G.map (μ box x y) ≫ α.hom.app (x ⊗ y) =
        (α.hom.app x ⊗ₘ α.hom.app y) ≫ μ F x y) ∧
      ε G ≫ G.map (ε box) ≫ α.hom.app (𝟙_ X) = ε F :=
  hS.exists_monoidal hG α (map_whiskerRight_middle α hα hb hF) (map_whiskerLeft_middle α hα)

end Canon

import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Associator
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings extended along a base

If the source of a base is braided and tensoring with an object of the target is admissible, the
target is braided, the base carrying one braiding to the other.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] [BraidedCategory E]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] {Adm : (P ⥤ P) → Prop}
  (b : E ⥤ P) [b.Monoidal]

/-- The braiding of the source, on values of a monoidal functor. -/
def braidingOfBase (x y : E) : b.obj x ⊗ b.obj y ≅ b.obj y ⊗ b.obj x :=
  Functor.Monoidal.μIso b x y ≪≫ b.mapIso (β_ x y) ≪≫ (Functor.Monoidal.μIso b y x).symm

variable {b}

/-- The braiding on values is natural in the first variable. -/
theorem braidingOfBase_left {x x' : E} (f : x ⟶ x') (y : E) :
    b.map f ▷ b.obj y ≫ (braidingOfBase b x' y).hom =
      (braidingOfBase b x y).hom ≫ b.obj y ◁ b.map f := by
  simp only [braidingOfBase, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [μ_natural_left_assoc, ← b.map_comp_assoc, BraidedCategory.braiding_naturality_left,
    b.map_comp_assoc, δ_natural_right]

/-- The braiding on values is natural in the second variable. -/
theorem braidingOfBase_right (x : E) {y y' : E} (g : y ⟶ y') :
    b.obj x ◁ b.map g ≫ (braidingOfBase b x y').hom =
      (braidingOfBase b x y).hom ≫ b.map g ▷ b.obj x := by
  simp only [braidingOfBase, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [μ_natural_right_assoc, ← b.map_comp_assoc, BraidedCategory.braiding_naturality_right,
    b.map_comp_assoc, δ_natural_left]

variable (hb : IsTensorBase Adm b fun _ _ _ ↦ False) (hl : ∀ A : P, Adm (tensorLeft A))
  (hr : ∀ A : P, Adm (tensorRight A))
include hb hl hr

/-- The braiding of the source extends to the target, naturally in both variables. -/
theorem exists_braiding : ∃ c : ∀ A B : P, A ⊗ B ≅ B ⊗ A,
    (∀ {A A'} (f : A ⟶ A') B, f ▷ B ≫ (c A' B).hom = (c A B).hom ≫ B ◁ f) ∧
    (∀ A {B B'} (g : B ⟶ B'), A ◁ g ≫ (c A B').hom = (c A B).hom ≫ g ▷ A) ∧
    ∀ x y, (c (b.obj x) (b.obj y)).hom = (braidingOfBase b x y).hom := by
  choose η hη using fun y ↦ hb.exists_natIso (hr (b.obj y)) (hl (b.obj y))
    (NatIso.ofComponents (fun x ↦ braidingOfBase b x y) fun f ↦ braidingOfBase_left f y)
    fun _ _ _ h ↦ h.elim
  have hηnat : ∀ {y y'} (g : y ⟶ y'),
      (tensoringRight P).map (b.map g) ≫ (η y').hom = (η y).hom ≫ (tensoringLeft P).map (b.map g) :=
    fun g ↦ hb.natTrans_ext (hr _) (hl _) fun x ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη, hη]
      exact braidingOfBase_right x g
  choose θ hθ using fun A ↦ hb.exists_natIso (hl A) (hr A)
    (NatIso.ofComponents (fun y ↦ (η y).app A) fun g ↦ congr_app (hηnat g) A)
    fun _ _ _ h ↦ h.elim
  have hθnat : ∀ {A A'} (f : A ⟶ A'),
      (tensoringLeft P).map f ≫ (θ A').hom = (θ A).hom ≫ (tensoringRight P).map f :=
    fun f ↦ hb.natTrans_ext (hl _) (hr _) fun y ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hθ, hθ]
      exact (η y).hom.naturality f
  refine ⟨fun A B ↦ (θ A).app B, fun f B ↦ congr_app (hθnat f) B,
    fun A _ _ g ↦ (θ A).hom.naturality g, fun x y ↦ ?_⟩
  exact (hθ (b.obj x) y).trans (hη y x)

/-- The target of a base is braided, compatibly with the base. -/
theorem exists_braidedCategory : ∃ _ : BraidedCategory P,
    ∀ x y, μ b x y ≫ b.map (β_ x y).hom = (β_ (b.obj x) (b.obj y)).hom ≫ μ b y x := by
  obtain ⟨c, cl, cr, cb⟩ := exists_braiding hb hl hr
  have hμ : ∀ x y, μ b x y ≫ b.map (β_ x y).hom = (c (b.obj x) (b.obj y)).hom ≫ μ b y x :=
    fun x y ↦ by simp [cb, braidingOfBase]
  let F : P → P → P → Prop := fun A B C ↦ (α_ A B C).hom ≫ (c A (B ⊗ C)).hom ≫ (α_ B C A).hom =
    (c A B).hom ▷ C ≫ (α_ B A C).hom ≫ B ◁ (c A C).hom
  let R : P → P → P → Prop := fun A B C ↦
    (α_ A B C).inv ≫ (c (A ⊗ B) C).hom ≫ (α_ C A B).inv =
      A ◁ (c B C).hom ≫ (α_ A C B).inv ≫ (c A C).hom ▷ B
  have hF₀ : ∀ x y z, F (b.obj x) (b.obj y) (b.obj z) := fun x y z ↦ by
    have h : (c (b.obj x) (b.obj y ⊗ b.obj z)).hom = b.obj x ◁ μ b y z ≫
        (c (b.obj x) (b.obj (y ⊗ z))).hom ≫ δ b y z ▷ b.obj x := by
      rw [reassoc_of% cr (b.obj x) (μ b y z), ← comp_whiskerRight, Functor.Monoidal.μ_δ,
        id_whiskerRight, Category.comp_id]
    simp only [F]
    rw [h, cb, cb, cb]
    simp only [braidingOfBase, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    rw [← cancel_epi (δ b x y ▷ b.obj z), ← cancel_epi (δ b (x ⊗ y) z),
      ← cancel_mono (b.obj y ◁ μ b z x), ← cancel_mono (μ b y (z ⊗ x))]
    simp only [Category.assoc]
    simp
  have hR₀ : ∀ x y z, R (b.obj x) (b.obj y) (b.obj z) := fun x y z ↦ by
    have h : (c (b.obj x ⊗ b.obj y) (b.obj z)).hom = μ b x y ▷ b.obj z ≫
        (c (b.obj (x ⊗ y)) (b.obj z)).hom ≫ b.obj z ◁ δ b x y := by
      rw [reassoc_of% cl (μ b x y) (b.obj z), ← MonoidalCategory.whiskerLeft_comp,
        Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    simp only [R]
    rw [h, cb, cb, cb]
    simp only [braidingOfBase, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    rw [← cancel_epi (b.obj x ◁ δ b y z), ← cancel_epi (δ b x (y ⊗ z)),
      ← cancel_mono (μ b z x ▷ b.obj y), ← cancel_mono (μ b (z ⊗ x) y)]
    simp only [Category.assoc]
    simp
  have hF : ∀ A B C, F A B C := by
    have h₁ : ∀ A y z, F A (b.obj y) (b.obj z) := fun A y z ↦ hb.app_eq
      (hb.comp (hr (b.obj y)) (hr (b.obj z))) (hb.comp (hl (b.obj z)) (hl (b.obj y)))
      (fun A ↦ (α_ A (b.obj y) (b.obj z)).hom ≫ (c A _).hom ≫ (α_ _ _ A).hom)
      (fun A ↦ (c A _).hom ▷ b.obj z ≫ (α_ _ A _).hom ≫ b.obj y ◁ (c A _).hom)
      (fun u ↦ by
        dsimp
        rw [associator_naturality_left_assoc, reassoc_of% cl, associator_naturality_right,
          Category.assoc, Category.assoc])
      (fun u ↦ by
        dsimp
        rw [← comp_whiskerRight_assoc, cl, comp_whiskerRight_assoc,
          associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, cl,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc])
      (fun x ↦ hF₀ x y z) A
    have h₂ : ∀ A B z, F A B (b.obj z) := fun A B z ↦ hb.app_eq
      (hb.comp (hl A) (hr (b.obj z))) (hr (b.obj z ⊗ A))
      (fun B ↦ (α_ A B (b.obj z)).hom ≫ (c A _).hom ≫ (α_ _ _ A).hom)
      (fun B ↦ (c A B).hom ▷ b.obj z ≫ (α_ _ A _).hom ≫ B ◁ (c A _).hom)
      (fun u ↦ by dsimp; simp [reassoc_of% cr])
      (fun u ↦ by
        dsimp
        rw [← comp_whiskerRight_assoc, cr, comp_whiskerRight_assoc,
          associator_naturality_left_assoc, ← whisker_exchange, Category.assoc, Category.assoc])
      (fun y ↦ h₁ A y z) B
    exact fun A B C ↦ hb.app_eq
      (hl (A ⊗ B)) (hb.comp (hr A) (hl B))
      (fun C ↦ (α_ A B C).hom ≫ (c A _).hom ≫ (α_ _ _ A).hom)
      (fun C ↦ (c A B).hom ▷ C ≫ (α_ _ A _).hom ≫ B ◁ (c A _).hom)
      (fun u ↦ by dsimp; simp [reassoc_of% cr])
      (fun u ↦ by
        dsimp
        rw [whisker_exchange_assoc, associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp, cr, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, Category.assoc])
      (fun z ↦ h₂ A B z) C
  have hR : ∀ A B C, R A B C := by
    have h₁ : ∀ A y z, R A (b.obj y) (b.obj z) := fun A y z ↦ hb.app_eq
      (hr (b.obj y ⊗ b.obj z)) (hb.comp (hl (b.obj z)) (hr (b.obj y)))
      (fun A ↦ (α_ A (b.obj y) (b.obj z)).inv ≫ (c _ _).hom ≫ (α_ _ A _).inv)
      (fun A ↦ A ◁ (c _ _).hom ≫ (α_ A _ _).inv ≫ (c A _).hom ▷ b.obj y)
      (fun u ↦ by dsimp; simp [reassoc_of% cl])
      (fun u ↦ by
        dsimp
        rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight, cl, comp_whiskerRight, Category.assoc, Category.assoc])
      (fun x ↦ hR₀ x y z) A
    have h₂ : ∀ A B z, R A B (b.obj z) := fun A B z ↦ hb.app_eq
      (hb.comp (hr (b.obj z)) (hl A)) (hl (b.obj z ⊗ A))
      (fun B ↦ (α_ A B (b.obj z)).inv ≫ (c _ _).hom ≫ (α_ _ A B).inv)
      (fun B ↦ A ◁ (c B _).hom ≫ (α_ A _ _).inv ≫ (c A _).hom ▷ B)
      (fun u ↦ by
        dsimp
        rw [associator_inv_naturality_middle_assoc, reassoc_of% cl,
          associator_inv_naturality_right, Category.assoc, Category.assoc])
      (fun u ↦ by
        dsimp
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, cl,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          whisker_exchange, Category.assoc, Category.assoc])
      (fun y ↦ h₁ A y z) B
    exact fun A B C ↦ hb.app_eq
      (hb.comp (hl B) (hl A)) (hb.comp (hr A) (hr B))
      (fun C ↦ (α_ A B C).inv ≫ (c _ _).hom ≫ (α_ _ A B).inv)
      (fun C ↦ A ◁ (c B _).hom ≫ (α_ A _ _).inv ≫ (c A _).hom ▷ B)
      (fun u ↦ by
        dsimp
        rw [associator_inv_naturality_right_assoc, reassoc_of% cr,
          associator_inv_naturality_left, Category.assoc, Category.assoc])
      (fun u ↦ by
        dsimp
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, cr,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight, cr, comp_whiskerRight, Category.assoc, Category.assoc])
      (fun z ↦ h₂ A B z) C
  exact ⟨{ braiding := c
           braiding_naturality_right := fun A _ _ g ↦ cr A g
           braiding_naturality_left := fun f B ↦ cl f B
           hexagon_forward := fun A B C ↦ hF A B C
           hexagon_reverse := fun A B C ↦ hR A B C }, hμ⟩

end Canon

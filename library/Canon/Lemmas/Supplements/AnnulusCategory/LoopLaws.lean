/-
The loop of a disc, as an automorphism of a tensor functor.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Basic
import Canon.Lemmas.Supplements.AnnulusCategory.LoopTensor

/-!
# The laws of a loop

The discs with loops obey the laws (3.4) and (3.5).

* `Supplements.Loops.discLoop x`: the disc `x` goes once round the annulus.
* `Supplements.Loops.isAnnulusAutomorphism_loopIso`: the two laws.
-/

open CategoryTheory MonoidalCategory

namespace Supplements.Loops

universe v u

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] [BraidedCategory X]

/-- The functor from `X` to the discs with loops is monoidal. -/
instance : (universal X).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f y =>
        (Category.comp_id _).trans ((mulRight_disc f y).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun x g =>
        (Category.comp_id _).trans ((mulLeft_disc x g).trans (Category.id_comp _).symm)
      associativity := fun x y z => by
        change mulRight (𝟙 (point (x ⊗ y))) z ≫ 𝟙 _ ≫ disc (α_ x y z).hom =
          disc (α_ x y z).hom ≫ mulLeft x (𝟙 (point (y ⊗ z))) ≫ 𝟙 _
        simp
      left_unitality := fun x => by
        change disc (λ_ x).hom = mulRight (𝟙 (point (𝟙_ X))) x ≫ 𝟙 _ ≫ disc (λ_ x).hom
        simp
      right_unitality := fun x => by
        change disc (ρ_ x).hom = mulLeft x (𝟙 (point (𝟙_ X))) ≫ 𝟙 _ ≫ disc (ρ_ x).hom
        simp }

/-- The disc `x` goes once round the annulus. -/
def discLoop (x : X) : point x ≅ point x :=
  (universal X).functor.mapIso (λ_ x).symm ≪≫ (universal X).loop (𝟙_ X) x ≪≫
    (universal X).functor.mapIso (λ_ x)

theorem discLoop_hom (x : X) :
    (discLoop x).hom = disc (λ_ x).inv ≫ loop (𝟙_ X) x ≫ disc (λ_ x).hom := rfl

theorem discLoop_naturality {x y : X} (f : x ⟶ y) :
    disc f ≫ (discLoop y).hom = (discLoop x).hom ≫ disc f := by
  rw [discLoop_hom, discLoop_hom, ← disc_comp_assoc, leftUnitor_inv_naturality, disc_comp_assoc,
    loop_right_assoc, ← disc_comp, MonoidalCategory.leftUnitor_naturality]
  simp only [disc_comp, Category.assoc]

theorem mulLeft_discLoop (x y : X) : mulLeft x (discLoop y).hom = loop x y := by
  have h₁ : x ◁ (λ_ y).inv ≫ (α_ x (𝟙_ X) y).inv = (ρ_ x).inv ▷ y := by monoidal
  have h₂ : (ρ_ x).inv ▷ y ≫ (α_ x (𝟙_ X) y).hom ≫ x ◁ (λ_ y).hom = 𝟙 _ := by monoidal
  have e₁ := congrArg disc h₁
  have e₂ := congrArg disc h₂
  rw [discLoop_hom, mulLeft_comp, mulLeft_comp, mulLeft_disc, mulLeft_disc, mulLeft_loop]
  simp only [disc_comp, disc_id, Category.assoc] at e₁ e₂ ⊢
  rw [reassoc_of% e₁, loop_left_assoc, e₂, Category.comp_id]

theorem mulRight_discLoop (x y : X) :
    mulRight (discLoop x).hom y = disc (β_ x y).hom ≫ loop y x ≫ disc (β_ y x).hom := by
  have h₁ : (λ_ x).inv ▷ y ≫ (cross (𝟙_ X) x y).hom = (β_ x y).hom ≫ (λ_ y).inv ▷ x := by
    simp [cross_hom]
  have h₂ : (λ_ y).inv ▷ x ≫ (cross (𝟙_ X) y x).hom ≫ (λ_ x).hom ▷ y = (β_ y x).hom := by
    simp [cross_hom]
  have e₁ := congrArg disc h₁
  have e₂ := congrArg disc h₂
  rw [discLoop_hom, mulRight_comp, mulRight_comp, mulRight_disc, mulRight_disc, mulRight_loop]
  simp only [disc_comp, Category.assoc] at e₁ e₂ ⊢
  rw [reassoc_of% e₁, loop_left_assoc, e₂]

theorem discLoop_tensor (x y : X) : (discLoop (x ⊗ y)).hom = disc ((β_ x y).hom ≫ (β_ y x).hom) ≫
    mulRight (discLoop x).hom y ≫ mulLeft x (discLoop y).hom := by
  let c := (β_ x y).hom ≫ (β_ y x).hom
  have h₁ : (λ_ (x ⊗ y)).inv ≫ (α_ (𝟙_ X) x y).inv = (λ_ x).inv ▷ y := by monoidal
  have h₂ : (λ_ x).inv ▷ y ≫ (cross (𝟙_ X) x y).hom = (β_ x y).hom ≫ (λ_ y).inv ▷ x := by
    simp [cross_hom]
  have h₃ : (λ_ y).inv ▷ x ≫ (cross (𝟙_ X) y x).hom ≫ (α_ (𝟙_ X) x y).hom ≫ 𝟙_ X ◁ c ≫
      (λ_ (x ⊗ y)).hom = (β_ y x).hom ≫ c := by
    simp [cross_hom, c]
  have e₁ := congrArg disc h₁
  have e₂ := congrArg disc h₂
  have e₃ := congrArg disc h₃
  have h : mulLeft x (discLoop y).hom ≫ mulRight (discLoop x).hom y =
    mulRight (discLoop x).hom y ≫ mulLeft x (discLoop y).hom := exchange _ _
  have h' : loop (𝟙_ X) (x ⊗ y) = disc (α_ (𝟙_ X) x y).inv ≫ loop (𝟙_ X ⊗ x) y ≫
      disc (cross (𝟙_ X) x y).hom ≫ loop (𝟙_ X ⊗ y) x ≫ disc ((cross (𝟙_ X) y x).hom ≫
        (α_ (𝟙_ X) x y).hom ≫ 𝟙_ X ◁ c) := (universal X).loop_tensor (𝟙_ X) x y
  have k : (discLoop (x ⊗ y)).hom =
      mulRight (discLoop x).hom y ≫ mulLeft x (discLoop y).hom ≫ disc c := by
    simp only [disc_comp] at e₁ e₂ e₃ h'
    rw [← reassoc_of% h, mulLeft_discLoop, mulRight_discLoop, discLoop_hom, h']
    simp only [Category.assoc]
    rw [reassoc_of% e₁, loop_left_assoc, reassoc_of% e₂, loop_left_assoc, e₃]
  have : IsIso (disc c) := inferInstanceAs (IsIso ((universal X).functor.map c))
  rw [← cancel_mono (disc c), ← discLoop_naturality, k]
  simp only [Category.assoc, c]

variable (X) in
/-- The loops of the discs are natural. -/
def loopIso : (universal X).functor ≅ (universal X).functor :=
  NatIso.ofComponents discLoop discLoop_naturality

/-- The loops of the discs obey the laws (3.4) and (3.5). -/
theorem isAnnulusAutomorphism_loopIso :
    AnnulusTensor.IsAnnulusAutomorphism (universal X).functor (loopIso X) where
  id_tensor x y := by
    have h (x y : X) : disc (β_ x y).inv ≫ disc (β_ x y).hom = 𝟙 _ := by
      rw [← disc_comp, Iso.inv_hom_id, disc_id]
    have h' (x y : X) : disc (β_ x y).hom ≫ disc (β_ x y).inv = 𝟙 _ := by
      rw [← disc_comp, Iso.hom_inv_id, disc_id]
    have e : mulLeft x (discLoop y).hom = 𝟙 _ ≫ disc (β_ y x).inv ≫ 𝟙 _ ≫
        mulRight (discLoop y).hom x ≫ 𝟙 _ ≫ disc (β_ x y).inv ≫ 𝟙 _ := by
      simp only [Category.id_comp, Category.comp_id]
      rw [mulLeft_discLoop, mulRight_discLoop, Category.assoc, Category.assoc, reassoc_of% h, h',
        Category.comp_id]
    exact e
  tensor x y := by
    have e : (discLoop (x ⊗ y)).hom = disc (β_ x y).hom ≫ disc (β_ y x).hom ≫ 𝟙 _ ≫
        (mulRight (discLoop x).hom y ≫ mulLeft x (discLoop y).hom) ≫ 𝟙 _ := by
      simp only [Category.id_comp, Category.comp_id]
      rw [discLoop_tensor, disc_comp_assoc]
    exact e

end Supplements.Loops

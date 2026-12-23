import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Products on the two feet of a roof

Let two spaces be joined by a roof, with objects on both that agree on the roof.  Products of such
objects on the two spaces can be compared there.  Where pullback to the roof is bijective on maps,
each product on one space agrees with exactly one on the other, and associativity on one gives it on
the other.

## Main definitions and results

* `SatakeTheory.Roof`, `SatakeTheory.Roof.Agree`: roofs, and products that agree on one.
* `SatakeTheory.Roof.existsUnique_agree`: existence and uniqueness.
* `SatakeTheory.Roof.assoc_of_agree`: associativity.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal Limits

noncomputable section

namespace SatakeTheory

/-- The pullback of the zero product. -/
theorem PullbackComp.pullMul_zero {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂}
    [∀ X, Category.{v₂} (𝒞 X)] [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)]
    {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X} [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal]
    [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive] (κ : PullbackComp pull) {X X' Y₁ Y₂ Y₃ : ℬ}
    {φ : X' ⟶ X} {f : X ⟶ Y₁} {g : X ⟶ Y₂} {h : X ⟶ Y₃} {f' : X' ⟶ Y₁} {g' : X' ⟶ Y₂}
    {h' : X' ⟶ Y₃} (w₁ : φ ≫ f = f') (w₂ : φ ≫ g = g') (w₃ : φ ≫ h = h') {A : 𝒞 Y₁} {B : 𝒞 Y₂}
    {C : 𝒞 Y₃} : κ.pullMul w₁ w₂ w₃ (0 : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) = 0 := by
  simp [pullMul]

/-- Two maps from one object. -/
structure Roof (ℬ : Type u₁) [Category.{v₁} ℬ] where
  /-- The roof. -/
  top : ℬ
  /-- The left foot. -/
  left : ℬ
  /-- The right foot. -/
  right : ℬ
  /-- The map to the left foot. -/
  fst : top ⟶ left
  /-- The map to the right foot. -/
  snd : top ⟶ right

namespace Roof

variable {ℬ : Type u₁} [Category.{v₁} ℬ]

/-- Maps of roofs. -/
@[ext]
structure Hom (R S : Roof ℬ) where
  /-- On the roofs. -/
  top : R.top ⟶ S.top
  /-- On the left feet. -/
  left : R.left ⟶ S.left
  /-- On the right feet. -/
  right : R.right ⟶ S.right
  fst : R.fst ≫ left = top ≫ S.fst
  snd : R.snd ≫ right = top ≫ S.snd

instance : Category (Roof ℬ) where
  Hom := Hom
  id R := ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.top ≫ g.top, f.left ≫ g.left, f.right ≫ g.right,
    by simp [reassoc_of% f.fst, g.fst], by simp [reassoc_of% f.snd, g.snd]⟩

variable {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]

/-- Objects on the feet that agree on the roof. -/
@[reducible] def Objects (pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X) (R : Roof ℬ) :=
  CategoricalPullback (pull R.fst) (pull R.snd)

variable [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)

section Objects

variable {R S : Roof ℬ}

/-- The pullback of objects to another roof. -/
@[simps]
def pullObject (f : R ⟶ S) (X : S.Objects pull) : R.Objects pull where
  fst := (pull f.left).obj X.fst
  snd := (pull f.right).obj X.snd
  iso := κ.iso f.fst X.fst ≪≫ (κ.iso rfl X.fst).symm ≪≫ (pull f.top).mapIso X.iso ≪≫
    κ.iso rfl X.snd ≪≫ (κ.iso f.snd X.snd).symm

/-- The product of objects on a roof. -/
@[simps]
def tensorObject (X Y : R.Objects pull) : R.Objects pull where
  fst := X.fst ⊗ Y.fst
  snd := X.snd ⊗ Y.snd
  iso := (μIso (pull R.fst) _ _).symm ≪≫ (X.iso ⊗ᵢ Y.iso) ≪≫ μIso (pull R.snd) _ _

end Objects

section Product

variable {R R' S₁ S₂ S₃ : Roof ℬ} {X₁ X₁' : S₁.Objects pull} {X₂ X₂' : S₂.Objects pull}
  {X₃ X₃' : S₃.Objects pull} (f₁ : R ⟶ S₁) (f₂ : R ⟶ S₂) (f₃ : R ⟶ S₃)

/-- Products on the feet of a roof that agree there. -/
def Agree (x : (pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶
      (pull f₃.left).obj X₃.fst)
    (y : (pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd ⟶
      (pull f₃.right).obj X₃.snd) : Prop :=
  κ.pullMul f₁.fst f₂.fst f₃.fst x ≫ κ.pullHom rfl rfl X₃.iso.hom =
    (κ.pullHom rfl rfl X₁.iso.hom ⊗ₘ κ.pullHom rfl rfl X₂.iso.hom) ≫
      κ.pullMul f₁.snd f₂.snd f₃.snd y

variable {κ} {f₁ f₂ f₃} {x : (pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶
      (pull f₃.left).obj X₃.fst}
    {y : (pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd ⟶
      (pull f₃.right).obj X₃.snd}

/-- Products that agree on a roof do so on roofs above it. -/
theorem Agree.pullMul (h : Agree κ f₁ f₂ f₃ x y) {g : R' ⟶ R} {g₁ : R' ⟶ S₁} {g₂ : R' ⟶ S₂}
    {g₃ : R' ⟶ S₃} (e₁ : g ≫ f₁ = g₁) (e₂ : g ≫ f₂ = g₂) (e₃ : g ≫ f₃ = g₃) :
    Agree κ g₁ g₂ g₃
      (κ.pullMul (congrArg Hom.left e₁) (congrArg Hom.left e₂) (congrArg Hom.left e₃) x)
      (κ.pullMul (congrArg Hom.right e₁) (congrArg Hom.right e₂) (congrArg Hom.right e₃) y) := by
  subst e₁ e₂ e₃
  have a {S : Roof ℬ} (f : R ⟶ S) : g.top ≫ f.top ≫ S.fst = (g ≫ f).top ≫ S.fst :=
    (Category.assoc _ _ _).symm
  have b {S : Roof ℬ} (f : R ⟶ S) : g.top ≫ f.top ≫ S.snd = (g ≫ f).top ≫ S.snd :=
    (Category.assoc _ _ _).symm
  have h' := congrArg (κ.pullMul (a f₁) (a f₂) (b f₃)) h
  rw [κ.pullMul_comp (a f₁) (a f₂) (a f₃), κ.tensor_comp_pullMul (b f₁) (b f₂) (b f₃),
    κ.pullMul_square _ _ _ _ _ _ _ _ _ (g ≫ f₁).fst (g ≫ f₂).fst (g ≫ f₃).fst g.fst.symm,
    κ.pullMul_square _ _ _ _ _ _ _ _ _ (g ≫ f₁).snd (g ≫ f₂).snd (g ≫ f₃).snd g.snd.symm,
    κ.pullHom_pullHom _ _ _ _ rfl rfl rfl, κ.pullHom_pullHom _ _ _ _ rfl rfl rfl,
    κ.pullHom_pullHom _ _ _ _ rfl rfl rfl] at h'
  exact h'

variable (κ) in
/-- Maps of objects on a roof agree on roofs above it. -/
@[reassoc]
theorem map_comp_iso (f : R ⟶ S₁) (a : X₁ ⟶ X₁') :
    (pull (f.top ≫ S₁.fst)).map a.fst ≫ κ.pullHom rfl rfl X₁'.iso.hom =
      κ.pullHom rfl rfl X₁.iso.hom ≫ (pull (f.top ≫ S₁.snd)).map a.snd := by
  rw [← κ.pullHom_map rfl, ← κ.pullHom_map rfl, κ.pullHom_comp, κ.pullHom_comp, a.w]

/-- Maps of objects on a roof keep products that agree. -/
theorem Agree.comp_map (h : Agree κ f₁ f₂ f₃ x y) (a₁ : X₁' ⟶ X₁) (a₂ : X₂' ⟶ X₂) (a₃ : X₃ ⟶ X₃') :
    Agree κ f₁ f₂ f₃
      (((pull f₁.left).map a₁.fst ⊗ₘ (pull f₂.left).map a₂.fst) ≫ x ≫ (pull f₃.left).map a₃.fst)
      (((pull f₁.right).map a₁.snd ⊗ₘ (pull f₂.right).map a₂.snd) ≫ y ≫
        (pull f₃.right).map a₃.snd) := by
  have e : _ ≫ _ = _ := h
  rw [Agree, κ.pullHom_comp_pullMul f₁.fst f₂.fst f₃.fst f₁.fst f₂.fst f₃.fst,
    κ.pullHom_comp_pullMul f₁.snd f₂.snd f₃.snd f₁.snd f₂.snd f₃.snd]
  simp only [κ.pullHom_map, Category.assoc, map_comp_iso, reassoc_of% e,
    tensorHom_comp_tensorHom_assoc]

/-- **Products on one foot are products on the other**, where pullback to the roof is bijective on
maps. -/
theorem existsUnique_agree (hR : Function.Bijective ((pull R.fst).map :
      ((pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶ (pull f₃.left).obj X₃.fst) → _))
    (y : (pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd ⟶
      (pull f₃.right).obj X₃.snd) : ∃! x, Agree κ f₁ f₂ f₃ x y := by
  obtain ⟨x, hx, h⟩ := (κ.bijective_pullMul f₁.fst f₂.fst f₃.fst hR).existsUnique
    (((κ.pullHom rfl rfl X₁.iso.hom ⊗ₘ κ.pullHom rfl rfl X₂.iso.hom) ≫
      κ.pullMul f₁.snd f₂.snd f₃.snd y) ≫ inv (κ.pullHom (φ := f₃.top) rfl rfl X₃.iso.hom))
  exact ⟨x, (IsIso.eq_comp_inv _).1 hx, fun x' h' => h x' ((IsIso.eq_comp_inv _).2 h')⟩

variable [∀ X, Preadditive (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]

/-- Sums of products that agree. -/
theorem Agree.add {x' : (pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶
      (pull f₃.left).obj X₃.fst}
    {y' : (pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd ⟶ (pull f₃.right).obj X₃.snd}
    (h : Agree κ f₁ f₂ f₃ x y) (h' : Agree κ f₁ f₂ f₃ x' y') :
    Agree κ f₁ f₂ f₃ (x + x') (y + y') := by
  simpa [Agree, PullbackComp.pullMul] using congrArg₂ (· + ·) h h'

/-- **Additive families of products on one foot are families on the other.** -/
theorem exists_addMonoidHom_agree (hR : Function.Bijective ((pull R.fst).map :
      ((pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶ (pull f₃.left).obj X₃.fst) → _))
    {V : Type*} [AddCommGroup V] (φ : V →+ ((pull f₁.right).obj X₁.snd ⊗
      (pull f₂.right).obj X₂.snd ⟶ (pull f₃.right).obj X₃.snd)) :
    ∃ ψ : V →+ ((pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶
      (pull f₃.left).obj X₃.fst), ∀ v, Agree κ f₁ f₂ f₃ (ψ v) (φ v) := by
  choose x hx h using fun v => existsUnique_agree (κ := κ) hR (φ v)
  refine ⟨AddMonoidHom.mk' x fun v w => (h _ _ ?_).symm, hx⟩
  rw [map_add]
  exact (hx v).add (hx w)

end Product

section Triple

variable {R S₁ S₂ S₃ S₄ S₁₂ S₂₃ : Roof ℬ} {X₁ : S₁.Objects pull} {X₂ : S₂.Objects pull}
  {X₃ : S₃.Objects pull} {X₄ : S₄.Objects pull} {X₁₂ : S₁₂.Objects pull} {X₂₃ : S₂₃.Objects pull}
  (f₁ : R ⟶ S₁) (f₂ : R ⟶ S₂) (f₃ : R ⟶ S₃) (f₄ : R ⟶ S₄) {f₁₂ : R ⟶ S₁₂} {f₂₃ : R ⟶ S₂₃}

/-- Products of three factors on the feet of a roof that agree there. -/
def AgreeTriple (x : ((pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst) ⊗
      (pull f₃.left).obj X₃.fst ⟶ (pull f₄.left).obj X₄.fst)
    (y : ((pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd) ⊗
      (pull f₃.right).obj X₃.snd ⟶ (pull f₄.right).obj X₄.snd) : Prop :=
  κ.pullTriple f₁.fst f₂.fst f₃.fst f₄.fst x ≫ κ.pullHom rfl rfl X₄.iso.hom =
    ((κ.pullHom rfl rfl X₁.iso.hom ⊗ₘ κ.pullHom rfl rfl X₂.iso.hom) ⊗ₘ
      κ.pullHom rfl rfl X₃.iso.hom) ≫ κ.pullTriple f₁.snd f₂.snd f₃.snd f₄.snd y

variable {κ} {f₁ f₂ f₃ f₄}

/-- Products that begin with the first two factors. -/
theorem AgreeTriple.left {x : (pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶
      (pull f₁₂.left).obj X₁₂.fst}
    {y : (pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd ⟶
      (pull f₁₂.right).obj X₁₂.snd}
    {x' : (pull f₁₂.left).obj X₁₂.fst ⊗ (pull f₃.left).obj X₃.fst ⟶ (pull f₄.left).obj X₄.fst}
    {y' : (pull f₁₂.right).obj X₁₂.snd ⊗ (pull f₃.right).obj X₃.snd ⟶
      (pull f₄.right).obj X₄.snd}
    (h : Agree κ f₁ f₂ f₁₂ x y) (h' : Agree κ f₁₂ f₃ f₄ x' y') :
    AgreeTriple κ f₁ f₂ f₃ f₄ (x ▷ _ ≫ x') (y ▷ _ ≫ y') := by
  have e : _ ≫ _ = _ := h
  have e' : _ ≫ _ = _ := h'
  rw [AgreeTriple, κ.pullTriple_left f₁.fst f₂.fst f₃.fst f₁₂.fst f₄.fst,
    κ.pullTriple_left f₁.snd f₂.snd f₃.snd f₁₂.snd f₄.snd, Category.assoc, e', ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, e,
    Category.id_comp, Category.comp_id]

/-- Products that begin with the last two factors. -/
theorem AgreeTriple.right {x : (pull f₂.left).obj X₂.fst ⊗ (pull f₃.left).obj X₃.fst ⟶
      (pull f₂₃.left).obj X₂₃.fst}
    {y : (pull f₂.right).obj X₂.snd ⊗ (pull f₃.right).obj X₃.snd ⟶
      (pull f₂₃.right).obj X₂₃.snd}
    {x' : (pull f₁.left).obj X₁.fst ⊗ (pull f₂₃.left).obj X₂₃.fst ⟶ (pull f₄.left).obj X₄.fst}
    {y' : (pull f₁.right).obj X₁.snd ⊗ (pull f₂₃.right).obj X₂₃.snd ⟶
      (pull f₄.right).obj X₄.snd}
    (h : Agree κ f₂ f₃ f₂₃ x y) (h' : Agree κ f₁ f₂₃ f₄ x' y') :
    AgreeTriple κ f₁ f₂ f₃ f₄ ((α_ _ _ _).hom ≫ _ ◁ x ≫ x') ((α_ _ _ _).hom ≫ _ ◁ y ≫ y') := by
  have e : _ ≫ _ = _ := h
  have e' : _ ≫ _ = _ := h'
  rw [AgreeTriple, κ.pullTriple_right f₁.fst f₂.fst f₃.fst f₂₃.fst f₄.fst,
    κ.pullTriple_right f₁.snd f₂.snd f₃.snd f₂₃.snd f₄.snd, Category.assoc, Category.assoc, e',
    associator_naturality_assoc, ← id_tensorHom,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, e,
    Category.id_comp, Category.comp_id]

variable [∀ X, Preadditive (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]

/-- Sums of products of three factors that agree. -/
theorem AgreeTriple.sum {J : Type*} [Fintype J]
    {x : J → (((pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst) ⊗
      (pull f₃.left).obj X₃.fst ⟶ (pull f₄.left).obj X₄.fst)}
    {y : J → (((pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd) ⊗
      (pull f₃.right).obj X₃.snd ⟶ (pull f₄.right).obj X₄.snd)}
    (h : ∀ j, AgreeTriple κ f₁ f₂ f₃ f₄ (x j) (y j)) :
    AgreeTriple κ f₁ f₂ f₃ f₄ (∑ j, x j) (∑ j, y j) := by
  have e := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h j
  simpa [AgreeTriple, PullbackComp.pullTriple, Functor.map_sum, Preadditive.comp_sum,
    Preadditive.sum_comp] using e

/-- **Associativity on one foot gives it on the other**, where pullback to the roof is injective on
maps. -/
theorem assoc_of_agree {J J' : Type*} [Fintype J] [Fintype J'] {X₁₂ : J → S₁₂.Objects pull}
    {X₂₃ : J' → S₂₃.Objects pull}
    {x : ∀ j, (pull f₁.left).obj X₁.fst ⊗ (pull f₂.left).obj X₂.fst ⟶
      (pull f₁₂.left).obj (X₁₂ j).fst}
    {y : ∀ j, (pull f₁.right).obj X₁.snd ⊗ (pull f₂.right).obj X₂.snd ⟶
      (pull f₁₂.right).obj (X₁₂ j).snd}
    {x' : ∀ j, (pull f₁₂.left).obj (X₁₂ j).fst ⊗ (pull f₃.left).obj X₃.fst ⟶
      (pull f₄.left).obj X₄.fst}
    {y' : ∀ j, (pull f₁₂.right).obj (X₁₂ j).snd ⊗ (pull f₃.right).obj X₃.snd ⟶
      (pull f₄.right).obj X₄.snd}
    {u : ∀ j, (pull f₂.left).obj X₂.fst ⊗ (pull f₃.left).obj X₃.fst ⟶
      (pull f₂₃.left).obj (X₂₃ j).fst}
    {v : ∀ j, (pull f₂.right).obj X₂.snd ⊗ (pull f₃.right).obj X₃.snd ⟶
      (pull f₂₃.right).obj (X₂₃ j).snd}
    {u' : ∀ j, (pull f₁.left).obj X₁.fst ⊗ (pull f₂₃.left).obj (X₂₃ j).fst ⟶
      (pull f₄.left).obj X₄.fst}
    {v' : ∀ j, (pull f₁.right).obj X₁.snd ⊗ (pull f₂₃.right).obj (X₂₃ j).snd ⟶
      (pull f₄.right).obj X₄.snd}
    (hx : ∀ j, Agree κ f₁ f₂ f₁₂ (x j) (y j)) (hx' : ∀ j, Agree κ f₁₂ f₃ f₄ (x' j) (y' j))
    (hu : ∀ j, Agree κ f₂ f₃ f₂₃ (u j) (v j)) (hu' : ∀ j, Agree κ f₁ f₂₃ f₄ (u' j) (v' j))
    (hR : Function.Injective ((pull R.fst).map : (((pull f₁.left).obj X₁.fst ⊗
      (pull f₂.left).obj X₂.fst) ⊗ (pull f₃.left).obj X₃.fst ⟶ (pull f₄.left).obj X₄.fst) → _))
    (h : ∑ j, y j ▷ _ ≫ y' j = ∑ j, (α_ _ _ _).hom ≫ _ ◁ v j ≫ v' j) :
    ∑ j, x j ▷ _ ≫ x' j = ∑ j, (α_ _ _ _).hom ≫ _ ◁ u j ≫ u' j := by
  have e₁ := AgreeTriple.sum fun j => AgreeTriple.left (hx j) (hx' j)
  have e₂ := AgreeTriple.sum fun j => AgreeTriple.right (hu j) (hu' j)
  rw [h] at e₁
  exact κ.injective_pullTriple f₁.fst f₂.fst f₃.fst f₄.fst hR
    ((cancel_mono _).1 (Eq.trans e₁ (Eq.symm e₂)))

end Triple

end Roof

end SatakeTheory

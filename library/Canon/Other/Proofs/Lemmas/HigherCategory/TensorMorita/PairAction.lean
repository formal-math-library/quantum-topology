import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The action of pairs on a bimodule category

On a `C`-`D`-bimodule category, pairs of an object of `C` and one of `D` with reversed tensor
product act from the left by `(c, d) ⊙ m = (c ⊙ₗ m) ⊙ᵣ d`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.4.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type w) [CommRing k]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

variable {k C D M}

/-- The comparison of acting by two pairs in turn with acting by their tensor product. -/
def pairAssocIso (c c' : C) (d' d : D) (m : M) :
    ((c ⊗ c') ⊙ₗ m) ⊙ᵣ (d' ⊗ d) ≅ (c ⊙ₗ ((c' ⊙ₗ m) ⊙ᵣ d')) ⊙ᵣ d :=
  MonoidalRightAction.actionAssocIso ((c ⊗ c') ⊙ₗ m) d' d ≪≫
    (MonoidalRightAction.actionRight M d).mapIso
      ((MonoidalRightAction.actionRight M d').mapIso
          (MonoidalLeftAction.actionAssocIso c c' m) ≪≫
        BimoduleCategory.middle k c (c' ⊙ₗ m) d')

theorem pairAssocIso_hom (c c' : C) (d' d : D) (m : M) :
    (pairAssocIso (k := k) c c' d' d m).hom = (αᵣ ((c ⊗ c') ⊙ₗ m) d' d).hom ≫
      ((αₗ c c' m).hom ⊵ᵣ d' ≫ (BimoduleCategory.middle k c (c' ⊙ₗ m) d').hom) ⊵ᵣ d :=
  rfl

/-- The comparison is natural in the object acted on. -/
theorem pairAssocIso_naturality (c c' : C) (d' d : D) {m m' : M} (h : m ⟶ m') :
    ((c ⊗ c') ⊴ₗ h) ⊵ᵣ (d' ⊗ d) ≫ (pairAssocIso (k := k) c c' d' d m').hom =
      (pairAssocIso (k := k) c c' d' d m).hom ≫ (c ⊴ₗ ((c' ⊴ₗ h) ⊵ᵣ d')) ⊵ᵣ d := by
  simp only [pairAssocIso_hom, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← BimoduleCategory.middle_naturality]
  rw [MonoidalRightAction.actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
    MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison is natural in the first object of `C`. -/
theorem pairAssocIso_left₁ {c₁ c₂ : C} (f : c₁ ⟶ c₂) (c' : C) (d' d : D) (m : M) :
    ((f ▷ c') ⊵ₗ m) ⊵ᵣ (d' ⊗ d) ≫ (pairAssocIso (k := k) c₂ c' d' d m).hom =
      (pairAssocIso (k := k) c₁ c' d' d m).hom ≫ (f ⊵ₗ ((c' ⊙ₗ m) ⊙ᵣ d')) ⊵ᵣ d := by
  simp only [pairAssocIso_hom, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← BimoduleCategory.middle_naturality_left]
  rw [MonoidalRightAction.actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
    MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The comparison is natural in the second object of `C`. -/
theorem pairAssocIso_left₂ (c : C) {c₁ c₂ : C} (g : c₁ ⟶ c₂) (d' d : D) (m : M) :
    ((c ◁ g) ⊵ₗ m) ⊵ᵣ (d' ⊗ d) ≫ (pairAssocIso (k := k) c c₂ d' d m).hom =
      (pairAssocIso (k := k) c c₁ d' d m).hom ≫ (c ⊴ₗ ((g ⊵ₗ m) ⊵ᵣ d')) ⊵ᵣ d := by
  simp only [pairAssocIso_hom, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← BimoduleCategory.middle_naturality]
  rw [MonoidalRightAction.actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The comparison is natural in the first object of `D`. -/
theorem pairAssocIso_right₁ (c c' : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) (d : D) (m : M) :
    ((c ⊗ c') ⊙ₗ m) ⊴ᵣ (g ▷ d) ≫ (pairAssocIso (k := k) c c' d₂ d m).hom =
      (pairAssocIso (k := k) c c' d₁ d m).hom ≫ (c ⊴ₗ ((c' ⊙ₗ m) ⊴ᵣ g)) ⊵ᵣ d := by
  simp only [pairAssocIso_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
  simp only [← MonoidalRightAction.comp_actionHomLeft]
  rw [← BimoduleCategory.middle_naturality_right,
    MonoidalRightAction.action_exchange_assoc]

/-- The comparison is natural in the second object of `D`. -/
theorem pairAssocIso_right₂ (c c' : C) (d' : D) {d₁ d₂ : D} (f : d₁ ⟶ d₂) (m : M) :
    ((c ⊗ c') ⊙ₗ m) ⊴ᵣ (d' ◁ f) ≫ (pairAssocIso (k := k) c c' d' d₂ m).hom =
      (pairAssocIso (k := k) c c' d' d₁ m).hom ≫ (c ⊙ₗ ((c' ⊙ₗ m) ⊙ᵣ d')) ⊴ᵣ f := by
  simp only [pairAssocIso_hom, Category.assoc, MonoidalRightAction.whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc]
  rw [MonoidalRightAction.action_exchange]

/-- The comparison satisfies the pentagon. -/
theorem pairAssocIso_pentagon (a b c : C) (p q r : D) (m : M) :
    (((α_ a b c).hom ⊵ₗ m) ⊵ᵣ (p ⊗ q ⊗ r) ≫ ((a ⊗ b ⊗ c) ⊙ₗ m) ⊴ᵣ (α_ p q r).inv) ≫
        (pairAssocIso (k := k) a (b ⊗ c) (p ⊗ q) r m).hom ≫
          (a ⊴ₗ (pairAssocIso (k := k) b c p q m).hom) ⊵ᵣ r =
      (pairAssocIso (k := k) (a ⊗ b) c p (q ⊗ r) m).hom ≫
        (pairAssocIso (k := k) a b q r ((c ⊙ₗ m) ⊙ᵣ p)).hom := by
  have hr : ((a ⊗ b ⊗ c) ⊙ₗ m) ⊴ᵣ (α_ p q r).inv ≫ (αᵣ _ (p ⊗ q) r).hom ≫
      (αᵣ _ p q).hom ⊵ᵣ r = (αᵣ ((a ⊗ b ⊗ c) ⊙ₗ m) p (q ⊗ r)).hom ≫ (αᵣ _ q r).hom := by
    rw [← MonoidalRightAction.actionHom_associator,
        MonoidalRightAction.actionHomRight_inv_hom_assoc]
  simp only [pairAssocIso_hom, MonoidalRightAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  have h₁ := congrArg (· ⊵ᵣ r) (BimoduleCategory.pentagon_right (k := k) a ((b ⊗ c) ⊙ₗ m) p q)
  simp only [MonoidalRightAction.comp_actionHomLeft] at h₁
  rw [reassoc_of% h₁, MonoidalRightAction.actionHomLeft_tensor (αₗ a (b ⊗ c) m).hom p q]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.inv_hom_actionHomLeft_assoc]
  rw [reassoc_of% hr]
  simp only [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  simp only [← MonoidalRightAction.comp_actionHomLeft]
  refine congrArg (· ⊵ᵣ r) ?_
  rw [← reassoc_of% BimoduleCategory.middle_naturality (k := k) a ((αₗ b c m).hom ⊵ᵣ p) q,
    ← BimoduleCategory.middle_naturality (k := k) a (BimoduleCategory.middle k b (c ⊙ₗ m) p).hom q]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc]
  refine congrArg (fun t ↦ t ⊵ᵣ q ≫ _) ?_
  rw [← reassoc_of% BimoduleCategory.middle_naturality (k := k) a (αₗ b c m).hom p,
    BimoduleCategory.pentagon_left]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc]
  rw [MonoidalLeftAction.associator_actionHom]

variable (k C D M)

/-- Pairs act on a bimodule category from the left. -/
@[implicit_reducible]
def pairLeftAction : MonoidalLeftAction (C × Dᴹᵒᵖ) M where
  actionObj x m := (x.1 ⊙ₗ m) ⊙ᵣ x.2.unmop
  actionHomLeft {x x'} f m := (f.1 ⊵ₗ m) ⊵ᵣ x.2.unmop ≫ (x'.1 ⊙ₗ m) ⊴ᵣ f.2.unmop
  actionHomRight x _ _ h := (x.1 ⊴ₗ h) ⊵ᵣ x.2.unmop
  actionHom {x x'} {m m'} f h := ((f.1 ⊵ₗ m) ⊵ᵣ x.2.unmop ≫ (x'.1 ⊙ₗ m) ⊴ᵣ f.2.unmop) ≫
    (x'.1 ⊴ₗ h) ⊵ᵣ x'.2.unmop
  actionAssocIso x y m := pairAssocIso (k := k) x.1 y.1 y.2.unmop x.2.unmop m
  actionUnitIso m := MonoidalRightAction.actionUnitIso _ ≪≫ MonoidalLeftAction.actionUnitIso m
  actionHom_comp {x x' x''} {m m' m''} f f' g g' := by
    simp only [prod_comp, unmop_comp, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.actionHomRight_comp, Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc (x'.1 ⊴ₗ g) (f'.1 ⊵ₗ m'),
      MonoidalLeftAction.action_exchange, MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.action_exchange_assoc (f'.1 ⊵ₗ m) f.2.unmop,
      MonoidalRightAction.action_exchange_assoc (x''.1 ⊴ₗ g) f'.2.unmop]
  actionAssocIso_hom_naturality {x₁ x₂ y₁ y₂} {m₁ m₂} f g h := by
    simp only [tensorHom_def]
    change ((((f.1 ▷ y₁.1 ≫ x₂.1 ◁ g.1) ⊵ₗ m₁) ⊵ᵣ (y₁.2.unmop ⊗ x₁.2.unmop) ≫
        ((x₂.1 ⊗ y₂.1) ⊙ₗ m₁) ⊴ᵣ (y₁.2.unmop ◁ f.2.unmop ≫ g.2.unmop ▷ x₂.2.unmop)) ≫
        ((x₂.1 ⊗ y₂.1) ⊴ₗ h) ⊵ᵣ (y₂.2.unmop ⊗ x₂.2.unmop)) ≫ _ = _
    simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [pairAssocIso_naturality, reassoc_of% pairAssocIso_right₁,
      reassoc_of% pairAssocIso_right₂, reassoc_of% pairAssocIso_left₂,
      reassoc_of% pairAssocIso_left₁, MonoidalRightAction.action_exchange_assoc,
      MonoidalRightAction.action_exchange_assoc,
      MonoidalRightAction.action_exchange_assoc (x₂.1 ⊴ₗ (y₂.1 ⊙ₗ m₁) ⊴ᵣ g.2.unmop)]
  actionUnitIso_hom_naturality {m m'} h := by
    change ((ρᵣ _).hom ≫ (λₗ m).hom) ≫ h = ((𝟙_ C) ⊴ₗ h) ⊵ᵣ (𝟙_ D) ≫ (ρᵣ _).hom ≫ (λₗ m').hom
    rw [Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
  whiskerLeft_actionHomLeft x {y y'} g m := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    change (((x.1 ◁ g.1) ⊵ₗ m) ⊵ᵣ (y.2.unmop ⊗ x.2.unmop) ≫
        ((x.1 ⊗ y'.1) ⊙ₗ m) ⊴ᵣ (g.2.unmop ▷ x.2.unmop)) ≫ _ = _
    rw [Category.assoc, pairAssocIso_right₁, reassoc_of% pairAssocIso_left₂,
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalLeftAction.actionHomRight_comp]
  whiskerRight_actionHomLeft {x x'} y f m := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    change (((f.1 ▷ y.1) ⊵ₗ m) ⊵ᵣ (y.2.unmop ⊗ x.2.unmop) ≫
        ((x'.1 ⊗ y.1) ⊙ₗ m) ⊴ᵣ (y.2.unmop ◁ f.2.unmop)) ≫ _ = _
    rw [Category.assoc, pairAssocIso_right₂, reassoc_of% pairAssocIso_left₁]
  associator_actionHom x y z m :=
    pairAssocIso_pentagon x.1 y.1 z.1 z.2.unmop y.2.unmop x.2.unmop m
  leftUnitor_actionHom x m := by
    change ((λ_ x.1).hom ⊵ₗ m) ⊵ᵣ (x.2.unmop ⊗ 𝟙_ D) ≫
        (x.1 ⊙ₗ m) ⊴ᵣ (ρ_ x.2.unmop).hom =
      (pairAssocIso (k := k) (𝟙_ C) x.1 x.2.unmop (𝟙_ D) m).hom ≫ (ρᵣ _).hom ≫ (λₗ _).hom
    rw [pairAssocIso_hom, Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      Category.assoc, BimoduleCategory.triangle_left, ← MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalRightAction.action_exchange,
      MonoidalRightAction.actionHom_rightUnitor, Category.assoc]
  rightUnitor_actionHom x m := by
    change ((ρ_ x.1).hom ⊵ₗ m) ⊵ᵣ (𝟙_ D ⊗ x.2.unmop) ≫
        (x.1 ⊙ₗ m) ⊴ᵣ (λ_ x.2.unmop).hom =
      (pairAssocIso (k := k) x.1 (𝟙_ C) (𝟙_ D) x.2.unmop m).hom ≫
        (x.1 ⊴ₗ ((ρᵣ _).hom ≫ (λₗ m).hom)) ⊵ᵣ x.2.unmop
    rw [pairAssocIso_hom, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      reassoc_of% BimoduleCategory.triangle_right,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      ← MonoidalLeftAction.rightUnitor_actionHom, MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalRightAction.action_exchange, MonoidalRightAction.actionHom_leftUnitor,
      Category.assoc]

end Canon

import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Bimodule categories from bimodules on bases

Let `b : E ⥤ P`, `p : T ⥤ X` and `b' : E' ⥤ Q` be extension bases and let `P` and `Q` act on `X`
from the two sides, right exact linearly in each variable and compatibly with commuting actions of
`E` and `E'` on `T`. Then the middle isomorphisms of `T` extend uniquely to `X`, which is thereby a
bimodule category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [Field k]
  {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
  {T : Type u₃} [Category.{v₃} T]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  {Q : Type (w + 1)} [Category.{w} Q] [Abelian Q] [Linear k Q] [MonoidalCategory Q]
  {X : Type (w + 1)} [Category.{w} X] [Abelian X] [Linear k X]
  [MonoidalLeftAction P X] [MonoidalRightAction Q X]
  {b : E ⥤ P} {p : T ⥤ X} {b' : E' ⥤ Q}
  (hb : IsExtensionBase k b) (hp : IsExtensionBase k p) (hb' : IsExtensionBase k b')
  (hP₁ : ∀ a : P, IsRightExactLinear k (MonoidalLeftAction.actionLeft X a))
  (hP₂ : ∀ Z : X, IsRightExactLinear k (MonoidalLeftAction.actionRight P Z))
  (hQ₁ : ∀ d : Q, IsRightExactLinear k (MonoidalRightAction.actionRight X d))
  (hQ₂ : ∀ Z : X, IsRightExactLinear k (MonoidalRightAction.actionLeft Q Z))
  (φ : ∀ x t y, (b.obj x ⊙ₗ p.obj t) ⊙ᵣ b'.obj y ≅ b.obj x ⊙ₗ (p.obj t ⊙ᵣ b'.obj y))

include hb hp hb' hP₁ hP₂ hQ₁ hQ₂ in
/-- A natural isomorphism commuting two actions on bases extends to the targets. -/
theorem exists_middle_extension
    (h₁ : ∀ {x x'} (f : x ⟶ x') t y, (b.map f ⊵ₗ p.obj t) ⊵ᵣ b'.obj y ≫ (φ x' t y).hom =
      (φ x t y).hom ≫ b.map f ⊵ₗ (p.obj t ⊙ᵣ b'.obj y))
    (h₂ : ∀ x {t t'} (g : t ⟶ t') y, (b.obj x ⊴ₗ p.map g) ⊵ᵣ b'.obj y ≫ (φ x t' y).hom =
      (φ x t y).hom ≫ b.obj x ⊴ₗ (p.map g ⊵ᵣ b'.obj y))
    (h₃ : ∀ x t {y y'} (h : y ⟶ y'), (b.obj x ⊙ₗ p.obj t) ⊴ᵣ b'.map h ≫ (φ x t y').hom =
      (φ x t y).hom ≫ b.obj x ⊴ₗ (p.obj t ⊴ᵣ b'.map h)) :
    ∃ m : ∀ (a : P) (Z : X) (d : Q), (a ⊙ₗ Z) ⊙ᵣ d ≅ a ⊙ₗ (Z ⊙ᵣ d),
      (∀ {a a'} (f : a ⟶ a') Z d,
        (f ⊵ₗ Z) ⊵ᵣ d ≫ (m a' Z d).hom = (m a Z d).hom ≫ f ⊵ₗ (Z ⊙ᵣ d)) ∧
      (∀ a {Z Z'} (g : Z ⟶ Z') d,
        (a ⊴ₗ g) ⊵ᵣ d ≫ (m a Z' d).hom = (m a Z d).hom ≫ a ⊴ₗ (g ⊵ᵣ d)) ∧
      (∀ a Z {d d'} (h : d ⟶ d'),
        (a ⊙ₗ Z) ⊴ᵣ h ≫ (m a Z d').hom = (m a Z d).hom ≫ a ⊴ₗ (Z ⊴ᵣ h)) ∧
      ∀ x t y, (m (b.obj x) (p.obj t) (b'.obj y)).hom = (φ x t y).hom := by
  -- the middle variable
  choose m₁ hm₁ using fun x y => hp.exists_natIso
    ((hP₁ (b.obj x)).comp (hQ₁ (b'.obj y))) ((hQ₁ (b'.obj y)).comp (hP₁ (b.obj x)))
    (NatIso.ofComponents (fun t => φ x t y) fun g => h₂ x g y)
  let μ₁ : ∀ x Z y, (b.obj x ⊙ₗ Z) ⊙ᵣ b'.obj y ≅ b.obj x ⊙ₗ (Z ⊙ᵣ b'.obj y) :=
    fun x Z y => (m₁ x y).app Z
  have hμ₁ : ∀ x t y, (μ₁ x (p.obj t) y).hom = (φ x t y).hom := fun x t y => hm₁ x y t
  have n₁ : ∀ x {Z Z' : X} (g : Z ⟶ Z') y,
      (b.obj x ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (μ₁ x Z' y).hom =
        (μ₁ x Z y).hom ≫ b.obj x ⊴ₗ (g ⊵ᵣ b'.obj y) := fun x _ _ g y =>
    (m₁ x y).hom.naturality g
  have n₁₁ : ∀ {x x'} (f : x ⟶ x') Z y, (b.map f ⊵ₗ Z) ⊵ᵣ b'.obj y ≫ (μ₁ x' Z y).hom =
      (μ₁ x Z y).hom ≫ b.map f ⊵ₗ (Z ⊙ᵣ b'.obj y) := fun {x x'} f Z y =>
    hp.app_eq ((hP₁ (b.obj x)).comp (hQ₁ (b'.obj y))) ((hQ₁ (b'.obj y)).comp (hP₁ (b.obj x')))
      (fun Z => (b.map f ⊵ₗ Z) ⊵ᵣ b'.obj y ≫ (μ₁ x' Z y).hom)
      (fun Z => (μ₁ x Z y).hom ≫ b.map f ⊵ₗ (Z ⊙ᵣ b'.obj y))
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalLeftAction.action_exchange,
          MonoidalRightAction.comp_actionHomLeft_assoc, n₁, Category.assoc])
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₁ x g y), MonoidalLeftAction.action_exchange, Category.assoc])
      (fun t => by
        rw [hμ₁, hμ₁]
        exact h₁ f t y) Z
  have n₁₃ : ∀ x Z {y y'} (h : y ⟶ y'),
      (b.obj x ⊙ₗ Z) ⊴ᵣ b'.map h ≫ (μ₁ x Z y').hom =
        (μ₁ x Z y).hom ≫ b.obj x ⊴ₗ (Z ⊴ᵣ b'.map h) := fun x Z {y y'} h =>
    hp.app_eq ((hP₁ (b.obj x)).comp (hQ₁ (b'.obj y))) ((hQ₁ (b'.obj y')).comp (hP₁ (b.obj x)))
      (fun Z => (b.obj x ⊙ₗ Z) ⊴ᵣ b'.map h ≫ (μ₁ x Z y').hom)
      (fun Z => (μ₁ x Z y).hom ≫ b.obj x ⊴ₗ (Z ⊴ᵣ b'.map h))
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← MonoidalRightAction.action_exchange_assoc, n₁, Category.assoc])
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₁ x g y), ← MonoidalLeftAction.actionHomRight_comp,
          ← MonoidalRightAction.action_exchange, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc])
      (fun t => by
        rw [hμ₁, hμ₁]
        exact h₃ x t h) Z
  -- the variable of the left action
  choose m₂ hm₂ using fun Z y => hb.exists_natIso
    ((hP₂ Z).comp (hQ₁ (b'.obj y))) (hP₂ (Z ⊙ᵣ b'.obj y))
    (NatIso.ofComponents (fun x => μ₁ x Z y) fun f => n₁₁ f Z y)
  let μ₂ : ∀ a Z y, (a ⊙ₗ Z) ⊙ᵣ b'.obj y ≅ a ⊙ₗ (Z ⊙ᵣ b'.obj y) :=
    fun a Z y => (m₂ Z y).app a
  have hμ₂ : ∀ x Z y, (μ₂ (b.obj x) Z y).hom = (μ₁ x Z y).hom := fun x Z y => hm₂ Z y x
  have n₂ : ∀ {a a'} (f : a ⟶ a') Z y, (f ⊵ₗ Z) ⊵ᵣ b'.obj y ≫ (μ₂ a' Z y).hom =
      (μ₂ a Z y).hom ≫ f ⊵ₗ (Z ⊙ᵣ b'.obj y) := fun f Z y => (m₂ Z y).hom.naturality f
  have n₂₂ : ∀ a {Z Z' : X} (g : Z ⟶ Z') y, (a ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (μ₂ a Z' y).hom =
      (μ₂ a Z y).hom ≫ a ⊴ₗ (g ⊵ᵣ b'.obj y) := fun a {Z Z'} g y =>
    hb.app_eq ((hP₂ Z).comp (hQ₁ (b'.obj y))) (hP₂ (Z' ⊙ᵣ b'.obj y))
      (fun a => (a ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (μ₂ a Z' y).hom)
      (fun a => (μ₂ a Z y).hom ≫ a ⊴ₗ (g ⊵ᵣ b'.obj y))
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.action_exchange,
          MonoidalRightAction.comp_actionHomLeft_assoc, n₂, Category.assoc])
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₂ f Z y), ← MonoidalLeftAction.action_exchange, Category.assoc])
      (fun x => by
        rw [hμ₂, hμ₂]
        exact n₁ x g y) a
  have n₂₃ : ∀ a Z {y y'} (h : y ⟶ y'), (a ⊙ₗ Z) ⊴ᵣ b'.map h ≫ (μ₂ a Z y').hom =
      (μ₂ a Z y).hom ≫ a ⊴ₗ (Z ⊴ᵣ b'.map h) := fun a Z {y y'} h =>
    hb.app_eq ((hP₂ Z).comp (hQ₁ (b'.obj y))) (hP₂ (Z ⊙ᵣ b'.obj y'))
      (fun a => (a ⊙ₗ Z) ⊴ᵣ b'.map h ≫ (μ₂ a Z y').hom)
      (fun a => (μ₂ a Z y).hom ≫ a ⊴ₗ (Z ⊴ᵣ b'.map h))
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← MonoidalRightAction.action_exchange_assoc, n₂, Category.assoc])
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₂ f Z y), ← MonoidalLeftAction.action_exchange, Category.assoc])
      (fun x => by
        rw [hμ₂, hμ₂]
        exact n₁₃ x Z h) a
  -- the variable of the right action
  choose m₃ hm₃ using fun (a : P) (Z : X) => hb'.exists_natIso
    (hQ₂ (a ⊙ₗ Z)) ((hQ₂ Z).comp (hP₁ a))
    (NatIso.ofComponents (fun y => μ₂ a Z y) fun h => n₂₃ a Z h)
  let μ₃ : ∀ a Z d, (a ⊙ₗ Z) ⊙ᵣ d ≅ a ⊙ₗ (Z ⊙ᵣ d) := fun a Z d => (m₃ a Z).app d
  have hμ₃ : ∀ a Z y, (μ₃ a Z (b'.obj y)).hom = (μ₂ a Z y).hom := fun a Z y => hm₃ a Z y
  have n₃ : ∀ a Z {d d'} (h : d ⟶ d'), (a ⊙ₗ Z) ⊴ᵣ h ≫ (μ₃ a Z d').hom =
      (μ₃ a Z d).hom ≫ a ⊴ₗ (Z ⊴ᵣ h) := fun a Z _ _ h => (m₃ a Z).hom.naturality h
  refine ⟨μ₃, fun {a a'} f Z d => ?_, fun a {Z Z'} g d => ?_, n₃,
    fun x t y => (hμ₃ _ _ y).trans ((hμ₂ x _ y).trans (hμ₁ x t y))⟩
  · exact hb'.app_eq (hQ₂ (a ⊙ₗ Z)) ((hQ₂ Z).comp (hP₁ a'))
      (fun d => (f ⊵ₗ Z) ⊵ᵣ d ≫ (μ₃ a' Z d).hom)
      (fun d => (μ₃ a Z d).hom ≫ f ⊵ₗ (Z ⊙ᵣ d))
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [MonoidalRightAction.action_exchange_assoc, n₃, Category.assoc])
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₃ a Z h), MonoidalLeftAction.action_exchange, Category.assoc])
      (fun y => by
        rw [hμ₃, hμ₃]
        exact n₂ f Z y) d
  · exact hb'.app_eq (hQ₂ (a ⊙ₗ Z)) ((hQ₂ Z').comp (hP₁ a))
      (fun d => (a ⊴ₗ g) ⊵ᵣ d ≫ (μ₃ a Z' d).hom)
      (fun d => (μ₃ a Z d).hom ≫ a ⊴ₗ (g ⊵ᵣ d))
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [MonoidalRightAction.action_exchange_assoc, n₃, Category.assoc])
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₃ a Z h), ← MonoidalLeftAction.actionHomRight_comp,
          MonoidalRightAction.action_exchange, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc])
      (fun y => by
        rw [hμ₃, hμ₃]
        exact n₂₂ a g y) d

section Axioms

variable (hPl : ∀ a : P, IsRightExactLinear k (tensorLeft a))
  (hPr : ∀ a : P, IsRightExactLinear k (tensorRight a))
  (hQl : ∀ d : Q, IsRightExactLinear k (tensorLeft d))
  (hQr : ∀ d : Q, IsRightExactLinear k (tensorRight d))
  (m : ∀ (a : P) (Z : X) (d : Q), (a ⊙ₗ Z) ⊙ᵣ d ≅ a ⊙ₗ (Z ⊙ᵣ d))
  (n₁ : ∀ {a a'} (f : a ⟶ a') Z d,
    (f ⊵ₗ Z) ⊵ᵣ d ≫ (m a' Z d).hom = (m a Z d).hom ≫ f ⊵ₗ (Z ⊙ᵣ d))
  (n₂ : ∀ a {Z Z'} (g : Z ⟶ Z') d,
    (a ⊴ₗ g) ⊵ᵣ d ≫ (m a Z' d).hom = (m a Z d).hom ≫ a ⊴ₗ (g ⊵ᵣ d))
  (n₃ : ∀ a Z {d d'} (h : d ⟶ d'),
    (a ⊙ₗ Z) ⊴ᵣ h ≫ (m a Z d').hom = (m a Z d).hom ≫ a ⊴ₗ (Z ⊴ᵣ h))

include hb hp hb' hP₁ hP₂ hQ₁ hQ₂ n₁ n₂ n₃

include hPl hPr in
/-- The pentagon with two objects of the left category holds if it does on the bases. -/
theorem middle_pentagon_left
    (H : ∀ x x' t y, (m (b.obj x ⊗ b.obj x') (p.obj t) (b'.obj y)).hom ≫
        (αₗ (b.obj x) (b.obj x') (p.obj t ⊙ᵣ b'.obj y)).hom =
      (αₗ (b.obj x) (b.obj x') (p.obj t)).hom ⊵ᵣ b'.obj y ≫
        (m (b.obj x) (b.obj x' ⊙ₗ p.obj t) (b'.obj y)).hom ≫
          b.obj x ⊴ₗ (m (b.obj x') (p.obj t) (b'.obj y)).hom)
    (a a' : P) (Z : X) (d : Q) :
    (m (a ⊗ a') Z d).hom ≫ (αₗ a a' (Z ⊙ᵣ d)).hom =
      (αₗ a a' Z).hom ⊵ᵣ d ≫ (m a (a' ⊙ₗ Z) d).hom ≫ a ⊴ₗ (m a' Z d).hom := by
  refine hb'.app_eq (hQ₂ ((a ⊗ a') ⊙ₗ Z)) (((hQ₂ Z).comp (hP₁ a')).comp (hP₁ a))
    (fun d => (m (a ⊗ a') Z d).hom ≫ (αₗ a a' (Z ⊙ᵣ d)).hom)
    (fun d => (αₗ a a' Z).hom ⊵ᵣ d ≫ (m a (a' ⊙ₗ Z) d).hom ≫ a ⊴ₗ (m a' Z d).hom)
    (fun h => ?_) (fun h => ?_) (fun y => ?_) d
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp [reassoc_of% n₃]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [MonoidalRightAction.action_exchange_assoc, reassoc_of% n₃,
      ← MonoidalLeftAction.actionHomRight_comp, n₃, MonoidalLeftAction.actionHomRight_comp]
    simp
  refine hp.app_eq ((hP₁ (a ⊗ a')).comp (hQ₁ (b'.obj y)))
    ((((hQ₁ (b'.obj y))).comp (hP₁ a')).comp (hP₁ a))
    (fun Z => (m (a ⊗ a') Z (b'.obj y)).hom ≫ (αₗ a a' (Z ⊙ᵣ b'.obj y)).hom)
    (fun Z => (αₗ a a' Z).hom ⊵ᵣ b'.obj y ≫ (m a (a' ⊙ₗ Z) (b'.obj y)).hom ≫
      a ⊴ₗ (m a' Z (b'.obj y)).hom)
    (fun g => ?_) (fun g => ?_) (fun t => ?_) Z
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₂]
    simp
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalLeftAction.tensor_actionHomRight]
    simp [reassoc_of% n₂, ← MonoidalLeftAction.actionHomRight_comp, n₂]
  refine hb.app_eq (((hPl a).comp (hP₂ (p.obj t))).comp (hQ₁ (b'.obj y)))
    ((hP₂ (p.obj t ⊙ᵣ b'.obj y)).comp (hP₁ a))
    (fun a' => (m (a ⊗ a') (p.obj t) (b'.obj y)).hom ≫ (αₗ a a' _).hom)
    (fun a' => (αₗ a a' (p.obj t)).hom ⊵ᵣ b'.obj y ≫ (m a (a' ⊙ₗ p.obj t) (b'.obj y)).hom ≫
      a ⊴ₗ (m a' (p.obj t) (b'.obj y)).hom)
    (fun f => ?_) (fun f => ?_) (fun x' => ?_) a'
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₁]
    simp [MonoidalLeftAction.whiskerLeft_actionHomLeft]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp [reassoc_of% n₂, ← MonoidalLeftAction.actionHomRight_comp, n₁,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
  refine hb.app_eq (((hPr (b.obj x')).comp (hP₂ (p.obj t))).comp (hQ₁ (b'.obj y)))
    (hP₂ (b.obj x' ⊙ₗ (p.obj t ⊙ᵣ b'.obj y)))
    (fun a => (m (a ⊗ b.obj x') (p.obj t) (b'.obj y)).hom ≫ (αₗ a (b.obj x') _).hom)
    (fun a => (αₗ a (b.obj x') (p.obj t)).hom ⊵ᵣ b'.obj y ≫
      (m a (b.obj x' ⊙ₗ p.obj t) (b'.obj y)).hom ≫
        a ⊴ₗ (m (b.obj x') (p.obj t) (b'.obj y)).hom)
    (fun f => ?_) (fun f => ?_) (fun x => H x x' t y) a
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₁, MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp [-MonoidalLeftAction.actionHomLeft_action]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% n₁, MonoidalLeftAction.action_exchange]

include hQl hQr in
/-- The pentagon with two objects of the right category holds if it does on the bases. -/
theorem middle_pentagon_right
    (H : ∀ x t y y', (m (b.obj x) (p.obj t) (b'.obj y ⊗ b'.obj y')).hom ≫
        b.obj x ⊴ₗ (αᵣ (p.obj t) (b'.obj y) (b'.obj y')).hom =
      (αᵣ (b.obj x ⊙ₗ p.obj t) (b'.obj y) (b'.obj y')).hom ≫
        (m (b.obj x) (p.obj t) (b'.obj y)).hom ⊵ᵣ b'.obj y' ≫
          (m (b.obj x) (p.obj t ⊙ᵣ b'.obj y) (b'.obj y')).hom)
    (a : P) (Z : X) (d d' : Q) :
    (m a Z (d ⊗ d')).hom ≫ a ⊴ₗ (αᵣ Z d d').hom =
      (αᵣ (a ⊙ₗ Z) d d').hom ≫ (m a Z d).hom ⊵ᵣ d' ≫ (m a (Z ⊙ᵣ d) d').hom := by
  refine hb.app_eq ((hP₂ Z).comp (hQ₁ (d ⊗ d'))) (hP₂ ((Z ⊙ᵣ d) ⊙ᵣ d'))
    (fun a => (m a Z (d ⊗ d')).hom ≫ a ⊴ₗ (αᵣ Z d d').hom)
    (fun a => (αᵣ (a ⊙ₗ Z) d d').hom ≫ (m a Z d).hom ⊵ᵣ d' ≫ (m a (Z ⊙ᵣ d) d').hom)
    (fun f => ?_) (fun f => ?_) (fun x => ?_) a
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₁, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc, n₁]
  refine hp.app_eq ((hP₁ (b.obj x)).comp (hQ₁ (d ⊗ d')))
    (((hQ₁ d).comp (hQ₁ d')).comp (hP₁ (b.obj x)))
    (fun Z => (m (b.obj x) Z (d ⊗ d')).hom ≫ b.obj x ⊴ₗ (αᵣ Z d d').hom)
    (fun Z => (αᵣ (b.obj x ⊙ₗ Z) d d').hom ≫ (m (b.obj x) Z d).hom ⊵ᵣ d' ≫
      (m (b.obj x) (Z ⊙ᵣ d) d').hom)
    (fun g => ?_) (fun g => ?_) (fun t => ?_) Z
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₂]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc, n₂]
  refine hb'.app_eq ((hQr d').comp (hQ₂ (b.obj x ⊙ₗ p.obj t)))
    (((hQ₂ (p.obj t)).comp (hQ₁ d')).comp (hP₁ (b.obj x)))
    (fun d => (m (b.obj x) (p.obj t) (d ⊗ d')).hom ≫ b.obj x ⊴ₗ (αᵣ _ d d').hom)
    (fun d => (αᵣ (b.obj x ⊙ₗ p.obj t) d d').hom ≫ (m (b.obj x) (p.obj t) d).hom ⊵ᵣ d' ≫
      (m (b.obj x) (p.obj t ⊙ᵣ d) d').hom)
    (fun h => ?_) (fun h => ?_) (fun y => ?_) d
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₃, MonoidalRightAction.actionHomRight_whiskerRight]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc, n₃,
      MonoidalRightAction.comp_actionHomLeft_assoc, n₂]
    simp
  refine hb'.app_eq ((hQl (b'.obj y)).comp (hQ₂ (b.obj x ⊙ₗ p.obj t)))
    ((hQ₂ (p.obj t ⊙ᵣ b'.obj y)).comp (hP₁ (b.obj x)))
    (fun d' => (m (b.obj x) (p.obj t) (b'.obj y ⊗ d')).hom ≫ b.obj x ⊴ₗ (αᵣ _ _ d').hom)
    (fun d' => (αᵣ (b.obj x ⊙ₗ p.obj t) (b'.obj y) d').hom ≫
      (m (b.obj x) (p.obj t) (b'.obj y)).hom ⊵ᵣ d' ≫
        (m (b.obj x) (p.obj t ⊙ᵣ b'.obj y) d').hom)
    (fun h => ?_) (fun h => ?_) (fun y' => H x t y y') d'
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₃, MonoidalRightAction.whiskerRight_actionHomLeft]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp [MonoidalRightAction.whiskerRight_actionHomLeft,
      MonoidalRightAction.action_exchange_assoc, n₃, -MonoidalRightAction.action_actionHomRight]

omit [Abelian P] [Linear k P] hb hP₂ n₁ in
/-- The triangle for the unit of the left category holds if it does on the bases. -/
theorem middle_triangle_left
    (H : ∀ t y, (m (𝟙_ P) (p.obj t) (b'.obj y)).hom ≫ (λₗ (p.obj t ⊙ᵣ b'.obj y)).hom =
      (λₗ (p.obj t)).hom ⊵ᵣ b'.obj y) (Z : X) (d : Q) :
    (m (𝟙_ P) Z d).hom ≫ (λₗ (Z ⊙ᵣ d)).hom = (λₗ Z).hom ⊵ᵣ d := by
  refine hb'.app_eq (hQ₂ (𝟙_ P ⊙ₗ Z)) (hQ₂ Z)
    (fun d => (m (𝟙_ P) Z d).hom ≫ (λₗ (Z ⊙ᵣ d)).hom) (fun d => (λₗ Z).hom ⊵ᵣ d)
    (fun h => ?_) (fun h => ?_) (fun y => ?_) d
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₃]
    simp
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [MonoidalRightAction.action_exchange]
  refine hp.app_eq ((hP₁ (𝟙_ P)).comp (hQ₁ (b'.obj y))) (hQ₁ (b'.obj y))
    (fun Z => (m (𝟙_ P) Z (b'.obj y)).hom ≫ (λₗ _).hom) (fun Z => (λₗ Z).hom ⊵ᵣ b'.obj y)
    (fun g => ?_) (fun g => ?_) (fun t => H t y) Z
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₂]
    simp
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp [← MonoidalRightAction.comp_actionHomLeft]

omit [Abelian Q] [Linear k Q] hb' hQ₂ n₃ in
/-- The triangle for the unit of the right category holds if it does on the bases. -/
theorem middle_triangle_right
    (H : ∀ x t, (m (b.obj x) (p.obj t) (𝟙_ Q)).hom ≫ b.obj x ⊴ₗ (ρᵣ (p.obj t)).hom =
      (ρᵣ (b.obj x ⊙ₗ p.obj t)).hom) (a : P) (Z : X) :
    (m a Z (𝟙_ Q)).hom ≫ a ⊴ₗ (ρᵣ Z).hom = (ρᵣ (a ⊙ₗ Z)).hom := by
  refine hb.app_eq ((hP₂ Z).comp (hQ₁ (𝟙_ Q))) (hP₂ Z)
    (fun a => (m a Z (𝟙_ Q)).hom ≫ a ⊴ₗ (ρᵣ Z).hom) (fun a => (ρᵣ (a ⊙ₗ Z)).hom)
    (fun f => ?_) (fun f => ?_) (fun x => ?_) a
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₁, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp
  refine hp.app_eq ((hP₁ (b.obj x)).comp (hQ₁ (𝟙_ Q))) (hP₁ (b.obj x))
    (fun Z => (m (b.obj x) Z (𝟙_ Q)).hom ≫ b.obj x ⊴ₗ (ρᵣ Z).hom)
    (fun Z => (ρᵣ (b.obj x ⊙ₗ Z)).hom)
    (fun g => ?_) (fun g => ?_) (fun t => H x t) Z
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% n₂]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    simp

end Axioms

section Bimodule

variable [MonoidalCategory E] [MonoidalCategory E']
  [MonoidalLeftAction E T] [MonoidalRightAction E' T]

set_option maxHeartbeats 400000 in
include hb hp hb' hP₁ hP₂ hQ₁ hQ₂ in
/-- Two actions that extend commuting actions on bases make a bimodule category. -/
theorem exists_bimodule_along [b.Monoidal] [b'.Monoidal]
    (hPl : ∀ a : P, IsRightExactLinear k (tensorLeft a))
    (hPr : ∀ a : P, IsRightExactLinear k (tensorRight a))
    (hQl : ∀ d : Q, IsRightExactLinear k (tensorLeft d))
    (hQr : ∀ d : Q, IsRightExactLinear k (tensorRight d))
    (l : ∀ (x : E) (t : T), b.obj x ⊙ₗ p.obj t ≅ p.obj (x ⊙ₗ t))
    (hl : ∀ {x x' : E} (f : x ⟶ x') {t t' : T} (g : t ⟶ t'),
      (b.map f ⊙ₗₘ p.map g) ≫ (l x' t').hom = (l x t).hom ≫ p.map (f ⊙ₗₘ g))
    (hlα : ∀ (x x' : E) (t : T),
      Functor.LaxMonoidal.μ b x x' ⊵ₗ p.obj t ≫ (l (x ⊗ x') t).hom ≫ p.map (αₗ x x' t).hom =
        (αₗ (b.obj x) (b.obj x') (p.obj t)).hom ≫ b.obj x ⊴ₗ (l x' t).hom ≫ (l x (x' ⊙ₗ t)).hom)
    (hlu : ∀ t : T, Functor.LaxMonoidal.ε b ⊵ₗ p.obj t ≫ (l (𝟙_ E) t).hom ≫ p.map (λₗ t).hom =
      (λₗ (p.obj t)).hom)
    (r : ∀ (t : T) (y : E'), p.obj t ⊙ᵣ b'.obj y ≅ p.obj (t ⊙ᵣ y))
    (hr : ∀ {t t' : T} (g : t ⟶ t') {y y' : E'} (h : y ⟶ y'),
      (p.map g ⊙ᵣₘ b'.map h) ≫ (r t' y').hom = (r t y).hom ≫ p.map (g ⊙ᵣₘ h))
    (hrα : ∀ (t : T) (y y' : E'),
      p.obj t ⊴ᵣ Functor.LaxMonoidal.μ b' y y' ≫ (r t (y ⊗ y')).hom ≫ p.map (αᵣ t y y').hom =
        (αᵣ (p.obj t) (b'.obj y) (b'.obj y')).hom ≫ (r t y).hom ⊵ᵣ b'.obj y' ≫
          (r (t ⊙ᵣ y) y').hom)
    (hru : ∀ t : T, p.obj t ⊴ᵣ Functor.LaxMonoidal.ε b' ≫ (r t (𝟙_ E')).hom ≫
      p.map (ρᵣ t).hom = (ρᵣ (p.obj t)).hom)
    (ν : ∀ (x : E) (t : T) (y : E'), (x ⊙ₗ t) ⊙ᵣ y ≅ x ⊙ₗ (t ⊙ᵣ y))
    (hν₁ : ∀ {x x'} (f : x ⟶ x') t y,
      (f ⊵ₗ t) ⊵ᵣ y ≫ (ν x' t y).hom = (ν x t y).hom ≫ f ⊵ₗ (t ⊙ᵣ y))
    (hν₂ : ∀ x {t t'} (g : t ⟶ t') y,
      (x ⊴ₗ g) ⊵ᵣ y ≫ (ν x t' y).hom = (ν x t y).hom ≫ x ⊴ₗ (g ⊵ᵣ y))
    (hν₃ : ∀ x t {y y'} (h : y ⟶ y'),
      (x ⊙ₗ t) ⊴ᵣ h ≫ (ν x t y').hom = (ν x t y).hom ≫ x ⊴ₗ (t ⊴ᵣ h))
    (hνl : ∀ x x' t y, (ν (x ⊗ x') t y).hom ≫ (αₗ x x' (t ⊙ᵣ y)).hom =
      (αₗ x x' t).hom ⊵ᵣ y ≫ (ν x (x' ⊙ₗ t) y).hom ≫ x ⊴ₗ (ν x' t y).hom)
    (hνr : ∀ x t y y', (ν x t (y ⊗ y')).hom ≫ x ⊴ₗ (αᵣ t y y').hom =
      (αᵣ (x ⊙ₗ t) y y').hom ≫ (ν x t y).hom ⊵ᵣ y' ≫ (ν x (t ⊙ᵣ y) y').hom)
    (hνlu : ∀ t y, (ν (𝟙_ E) t y).hom ≫ (λₗ (t ⊙ᵣ y)).hom = (λₗ t).hom ⊵ᵣ y)
    (hνru : ∀ x t, (ν x t (𝟙_ E')).hom ≫ x ⊴ₗ (ρᵣ t).hom = (ρᵣ (x ⊙ₗ t)).hom) :
    ∃ _ : BimoduleCategory k P Q X, ∀ x t y,
      (l x t).hom ⊵ᵣ b'.obj y ≫ (r (x ⊙ₗ t) y).hom ≫ p.map (ν x t y).hom =
        (BimoduleCategory.middle k (b.obj x) (p.obj t) (b'.obj y)).hom ≫
          b.obj x ⊴ₗ (r t y).hom ≫ (l x (t ⊙ᵣ y)).hom := by
  have lf : ∀ {x x' : E} (f : x ⟶ x') (t : T),
      b.map f ⊵ₗ p.obj t ≫ (l x' t).hom = (l x t).hom ≫ p.map (f ⊵ₗ t) := fun f t => by
    simpa [MonoidalLeftAction.actionHom_def] using hl f (𝟙 t)
  have lg : ∀ (x : E) {t t' : T} (g : t ⟶ t'),
      b.obj x ⊴ₗ p.map g ≫ (l x t').hom = (l x t).hom ≫ p.map (x ⊴ₗ g) := fun x _ _ g => by
    simpa [MonoidalLeftAction.actionHom_def] using hl (𝟙 x) g
  have rg : ∀ {t t' : T} (g : t ⟶ t') (y : E'),
      p.map g ⊵ᵣ b'.obj y ≫ (r t' y).hom = (r t y).hom ≫ p.map (g ⊵ᵣ y) := fun g y => by
    simpa [MonoidalRightAction.actionHom_def] using hr g (𝟙 y)
  have rh : ∀ (t : T) {y y' : E'} (h : y ⟶ y'),
      p.obj t ⊴ᵣ b'.map h ≫ (r t y').hom = (r t y).hom ≫ p.map (t ⊴ᵣ h) := fun t _ _ h => by
    simpa [MonoidalRightAction.actionHom_def] using hr (𝟙 t) h
  let φ : ∀ x t y, (b.obj x ⊙ₗ p.obj t) ⊙ᵣ b'.obj y ≅ b.obj x ⊙ₗ (p.obj t ⊙ᵣ b'.obj y) :=
    fun x t y => (MonoidalRightAction.actionRight X (b'.obj y)).mapIso (l x t) ≪≫ r (x ⊙ₗ t) y ≪≫
      p.mapIso (ν x t y) ≪≫ (l x (t ⊙ᵣ y)).symm ≪≫
        (MonoidalLeftAction.actionLeft X (b.obj x)).mapIso (r t y).symm
  have key : ∀ x t y, (φ x t y).hom ≫ b.obj x ⊴ₗ (r t y).hom ≫ (l x (t ⊙ᵣ y)).hom =
      (l x t).hom ⊵ᵣ b'.obj y ≫ (r (x ⊙ₗ t) y).hom ≫ p.map (ν x t y).hom := fun x t y => by
    change ((l x t).hom ⊵ᵣ b'.obj y ≫ (r (x ⊙ₗ t) y).hom ≫ p.map (ν x t y).hom ≫
      (l x (t ⊙ᵣ y)).inv ≫ b.obj x ⊴ₗ (r t y).inv) ≫ _ = _
    simp
  obtain ⟨m, n₁, n₂, n₃, hm⟩ := exists_middle_extension hb hp hb' hP₁ hP₂ hQ₁ hQ₂ φ
    (fun {x x'} f t y => by
      rw [← cancel_mono (b.obj x' ⊴ₗ (r t y).hom ≫ (l x' (t ⊙ᵣ y)).hom)]
      simp only [Category.assoc]
      rw [key, ← MonoidalRightAction.comp_actionHomLeft_assoc, lf,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% rg, ← p.map_comp, hν₁,
        p.map_comp, ← MonoidalLeftAction.action_exchange_assoc, lf, reassoc_of% key])
    (fun x {t t'} g y => by
      rw [← cancel_mono (b.obj x ⊴ₗ (r t' y).hom ≫ (l x (t' ⊙ᵣ y)).hom)]
      simp only [Category.assoc]
      rw [key, ← MonoidalRightAction.comp_actionHomLeft_assoc, lg,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% rg, ← p.map_comp, hν₂,
        p.map_comp, ← MonoidalLeftAction.actionHomRight_comp_assoc, rg,
        MonoidalLeftAction.actionHomRight_comp_assoc, lg, reassoc_of% key])
    (fun x t {y y'} h => by
      rw [← cancel_mono (b.obj x ⊴ₗ (r t y').hom ≫ (l x (t ⊙ᵣ y')).hom)]
      simp only [Category.assoc]
      rw [key, MonoidalRightAction.action_exchange_assoc, reassoc_of% rh, ← p.map_comp, hν₃,
        p.map_comp, ← MonoidalLeftAction.actionHomRight_comp_assoc, rh,
        MonoidalLeftAction.actionHomRight_comp_assoc, lg, reassoc_of% key])
  have key' : ∀ x t y, (m (b.obj x) (p.obj t) (b'.obj y)).hom ≫ b.obj x ⊴ₗ (r t y).hom ≫
      (l x (t ⊙ᵣ y)).hom =
        (l x t).hom ⊵ᵣ b'.obj y ≫ (r (x ⊙ₗ t) y).hom ≫ p.map (ν x t y).hom := fun x t y => by
    rw [hm]
    exact key x t y
  refine ⟨
    { left_actionLeft := hP₁
      left_actionRight := hP₂
      right_actionRight := hQ₁
      right_actionLeft := hQ₂
      middle := m
      middle_naturality_left := n₁
      middle_naturality := n₂
      middle_naturality_right := n₃
      pentagon_left := middle_pentagon_left hb hp hb' hP₁ hP₂ hQ₁ hQ₂ hPl hPr m n₁ n₂ n₃ ?_
      pentagon_right := middle_pentagon_right hb hp hb' hP₁ hP₂ hQ₁ hQ₂ hQl hQr m n₁ n₂ n₃ ?_
      triangle_left := middle_triangle_left hp hb' hP₁ hQ₁ hQ₂ m n₂ n₃ ?_
      triangle_right := middle_triangle_right hb hp hP₁ hP₂ hQ₁ m n₁ n₂ ?_ },
    fun x t y => (key' x t y).symm⟩
  · intro x x' t y
    rw [← cancel_mono (b.obj x ⊴ₗ (b.obj x' ⊴ₗ (r t y).hom ≫ (l x' (t ⊙ᵣ y)).hom) ≫
      (l x (x' ⊙ₗ (t ⊙ᵣ y))).hom)]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    calc _ = (m (b.obj x ⊗ b.obj x') (p.obj t) (b'.obj y)).hom ≫
          Functor.LaxMonoidal.μ b x x' ⊵ₗ (p.obj t ⊙ᵣ b'.obj y) ≫
            b.obj (x ⊗ x') ⊴ₗ (r t y).hom ≫ (l (x ⊗ x') (t ⊙ᵣ y)).hom ≫
              p.map (αₗ x x' (t ⊙ᵣ y)).hom := by
            rw [← MonoidalLeftAction.action_exchange_assoc, hlα]
            simp
      _ = (Functor.LaxMonoidal.μ b x x' ⊵ₗ p.obj t) ⊵ᵣ b'.obj y ≫
          (l (x ⊗ x') t).hom ⊵ᵣ b'.obj y ≫ (r ((x ⊗ x') ⊙ₗ t) y).hom ≫
            p.map ((αₗ x x' t).hom ⊵ᵣ y) ≫ p.map (ν x (x' ⊙ₗ t) y).hom ≫
              p.map (x ⊴ₗ (ν x' t y).hom) := by
            rw [← reassoc_of% n₁, reassoc_of% key', ← p.map_comp, hνl, p.map_comp, p.map_comp]
      _ = _ := by
            rw [← reassoc_of% rg, ← MonoidalRightAction.comp_actionHomLeft_assoc,
              ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, hlα,
              MonoidalRightAction.comp_actionHomLeft_assoc,
              MonoidalRightAction.comp_actionHomLeft_assoc, ← reassoc_of% key', ← lg,
              ← MonoidalLeftAction.actionHomRight_comp_assoc (b.obj x) (r (x' ⊙ₗ t) y).hom,
              ← MonoidalLeftAction.actionHomRight_comp_assoc (b.obj x) (m _ _ _).hom]
            rw [reassoc_of% n₂]
            simp only [← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc]
            rw [key']
  · intro x t y y'
    rw [← cancel_mono (b.obj x ⊴ₗ ((r t y).hom ⊵ᵣ b'.obj y' ≫ (r (t ⊙ᵣ y) y').hom) ≫
      (l x ((t ⊙ᵣ y) ⊙ᵣ y')).hom)]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    calc _ = (m (b.obj x) (p.obj t) (b'.obj y ⊗ b'.obj y')).hom ≫
          b.obj x ⊴ₗ (p.obj t ⊴ᵣ Functor.LaxMonoidal.μ b' y y') ≫
            b.obj x ⊴ₗ (r t (y ⊗ y')).hom ≫ b.obj x ⊴ₗ p.map (αᵣ t y y').hom ≫
              (l x ((t ⊙ᵣ y) ⊙ᵣ y')).hom := by
            simp only [← MonoidalLeftAction.actionHomRight_comp_assoc]
            rw [hrα]
      _ = (b.obj x ⊙ₗ p.obj t) ⊴ᵣ Functor.LaxMonoidal.μ b' y y' ≫
          (l x t).hom ⊵ᵣ b'.obj (y ⊗ y') ≫ (r (x ⊙ₗ t) (y ⊗ y')).hom ≫
            p.map (αᵣ (x ⊙ₗ t) y y').hom ≫ p.map ((ν x t y).hom ⊵ᵣ y') ≫
              p.map (ν x (t ⊙ᵣ y) y').hom := by
            rw [← reassoc_of% n₃, lg, reassoc_of% key', ← p.map_comp, hνr, p.map_comp, p.map_comp]
      _ = (αᵣ (b.obj x ⊙ₗ p.obj t) (b'.obj y) (b'.obj y')).hom ≫
          (m (b.obj x) (p.obj t) (b'.obj y)).hom ⊵ᵣ b'.obj y' ≫
            (b.obj x ⊴ₗ (r t y).hom) ⊵ᵣ b'.obj y' ≫ (l x (t ⊙ᵣ y)).hom ⊵ᵣ b'.obj y' ≫
              (r (x ⊙ₗ (t ⊙ᵣ y)) y').hom ≫ p.map (ν x (t ⊙ᵣ y) y').hom := by
            rw [MonoidalRightAction.action_exchange_assoc, reassoc_of% hrα, ← reassoc_of% rg]
            simp only [← MonoidalRightAction.comp_actionHomLeft_assoc]
            rw [key']
            simp
      _ = _ := by
            rw [← key', reassoc_of% n₂]
  · intro t y
    rw [← cancel_mono (r t y).hom, Category.assoc]
    calc _ = (m (𝟙_ P) (p.obj t) (b'.obj y)).hom ≫
          𝟙_ P ⊴ₗ (r t y).hom ≫ (λₗ (p.obj (t ⊙ᵣ y))).hom := by simp
      _ = (Functor.LaxMonoidal.ε b ⊵ₗ p.obj t) ⊵ᵣ b'.obj y ≫
          (l (𝟙_ E) t).hom ⊵ᵣ b'.obj y ≫ (r (𝟙_ E ⊙ₗ t) y).hom ≫
            p.map ((λₗ t).hom ⊵ᵣ y) := by
            rw [← hlu, MonoidalLeftAction.action_exchange_assoc, ← reassoc_of% n₁,
              reassoc_of% key', ← p.map_comp, hνlu]
      _ = _ := by
            rw [← rg, ← hlu]
            simp
  · intro x t
    rw [← cancel_mono (l x t).hom, Category.assoc]
    calc _ = (m (b.obj x) (p.obj t) (𝟙_ Q)).hom ≫
          b.obj x ⊴ₗ (p.obj t ⊴ᵣ Functor.LaxMonoidal.ε b') ≫ b.obj x ⊴ₗ (r t (𝟙_ E')).hom ≫
            b.obj x ⊴ₗ p.map (ρᵣ t).hom ≫ (l x t).hom := by
            simp only [← MonoidalLeftAction.actionHomRight_comp_assoc]
            rw [hru]
      _ = (b.obj x ⊙ₗ p.obj t) ⊴ᵣ Functor.LaxMonoidal.ε b' ≫
          (l x t).hom ⊵ᵣ b'.obj (𝟙_ E') ≫ (r (x ⊙ₗ t) (𝟙_ E')).hom ≫
            p.map (ρᵣ (x ⊙ₗ t)).hom := by
            rw [← reassoc_of% n₃, lg, reassoc_of% key', ← p.map_comp, hνru]
      _ = _ := by
            rw [MonoidalRightAction.action_exchange_assoc, hru]
            simp

end Bimodule

end Canon

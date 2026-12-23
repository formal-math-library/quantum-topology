/-
A bimodule category structure from a middle associator given on generators.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Bimodule categories determined on generators

Let `A` and `B` be monoidal categories acting on a category `P` on the left and on the
right. Let `Y` be a bimodule category over monoidal categories `X₁` and `X₂`, let
`U₁ : X₁ ⥤ A` and `U₂ : X₂ ⥤ B` be monoidal functors and `V : Y ⥤ P` a functor that is a
module functor over `U₁` and over `U₂`: there are isomorphisms `U₁ x ⊙ₗ V y ≅ V (x ⊙ₗ y)`
and `V y ⊙ᵣ U₂ z ≅ V (y ⊙ᵣ z)` compatible with the associativity and unit isomorphisms of
the four actions. Suppose that the objects `U₁ x`, `U₂ z` and `V y` generate `A`, `B` and
`P` under quotients and that the tensor products and the actions preserve epimorphisms in
each variable. Then a natural isomorphism `(a ⊙ₗ p) ⊙ᵣ b ≅ a ⊙ₗ (p ⊙ᵣ b)` whose components
at the objects `U₁ x`, `V y`, `U₂ z` are the images under `V` of the middle associator of
`Y` (`TensorCat.DenseBimoduleData U₁ U₂ V`) is the middle associator of a bimodule category
structure on `P` (`TensorCat.DenseBimoduleData.bimoduleCategory`): its two pentagon and two
triangle identities hold on the generators because they hold in `Y`, and on all objects
because both sides are natural.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal

universe v₁ u₁ v u

section Naturality

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {P : Type u₁} [Category.{v₁} P]

section Left

variable [MonoidalLeftAction A P]

/-- The associativity isomorphism of a left action is natural in the first acting object. -/
@[reassoc]
theorem leftActionAssoc_naturality₁ {a a' : A} (f : a ⟶ a') (b : A) (p : P) :
    (f ▷ b) ⊵ₗ p ≫ (αₗ a' b p).hom = (αₗ a b p).hom ≫ f ⊵ₗ (b ⊙ₗ p) := by
  rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The associativity isomorphism of a left action is natural in the second acting
object. -/
@[reassoc]
theorem leftActionAssoc_naturality₂ (a : A) {b b' : A} (g : b ⟶ b') (p : P) :
    (a ◁ g) ⊵ₗ p ≫ (αₗ a b' p).hom = (αₗ a b p).hom ≫ a ⊴ₗ (g ⊵ₗ p) := by
  rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The associativity isomorphism of a left action is natural in the object acted on. -/
@[reassoc]
theorem leftActionAssoc_naturality₃ (a b : A) {p q : P} (h : p ⟶ q) :
    (a ⊗ b) ⊴ₗ h ≫ (αₗ a b q).hom = (αₗ a b p).hom ≫ a ⊴ₗ (b ⊴ₗ h) := by
  rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The unit isomorphism of a left action is natural. -/
theorem leftActionUnit_naturality {p q : P} (f : p ⟶ q) :
    𝟙_ A ⊴ₗ f ≫ (λₗ q).hom = (λₗ p).hom ≫ f :=
  (MonoidalLeftAction.actionUnitIso_hom_naturality f).symm

end Left

section Right

variable [MonoidalRightAction A P]

/-- The associativity isomorphism of a right action is natural in the first acting
object. -/
@[reassoc]
theorem rightActionAssoc_naturality₁ (p : P) {a a' : A} (f : a ⟶ a') (b : A) :
    p ⊴ᵣ (f ▷ b) ≫ (αᵣ p a' b).hom = (αᵣ p a b).hom ≫ (p ⊴ᵣ f) ⊵ᵣ b := by
  rw [MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The associativity isomorphism of a right action is natural in the second acting
object. -/
@[reassoc]
theorem rightActionAssoc_naturality₂ (p : P) (a : A) {b b' : A} (g : b ⟶ b') :
    p ⊴ᵣ (a ◁ g) ≫ (αᵣ p a b').hom = (αᵣ p a b).hom ≫ (p ⊙ᵣ a) ⊴ᵣ g := by
  rw [MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The associativity isomorphism of a right action is natural in the object acted on. -/
@[reassoc]
theorem rightActionAssoc_naturality₃ {p q : P} (h : p ⟶ q) (a b : A) :
    h ⊵ᵣ (a ⊗ b) ≫ (αᵣ q a b).hom = (αᵣ p a b).hom ≫ (h ⊵ᵣ a) ⊵ᵣ b := by
  rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The unit isomorphism of a right action is natural. -/
theorem rightActionUnit_naturality {p q : P} (f : p ⟶ q) :
    f ⊵ᵣ 𝟙_ A ≫ (ρᵣ q).hom = (ρᵣ p).hom ≫ f :=
  (MonoidalRightAction.actionUnitIso_hom_naturality f).symm

end Right

end Naturality

variable {X₁ X₂ Y : Type u₁} [Category.{v₁} X₁] [MonoidalCategory X₁] [Category.{v₁} X₂]
  [MonoidalCategory X₂] [Category.{v₁} Y] [MonoidalLeftAction X₁ Y] [MonoidalRightAction X₂ Y]
  [BimoduleCategory X₁ X₂ Y]
variable {A B P : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} P] [MonoidalLeftAction A P] [MonoidalRightAction B P]

/-- The data of a bimodule category structure on a category `P` with a left action of `A`
and a right action of `B`, given on generators: for monoidal functors `U₁ : X₁ ⥤ A` and
`U₂ : X₂ ⥤ B` and a functor `V : Y ⥤ P` from a bimodule category over `X₁` and `X₂` that is
a module functor over `U₁` and over `U₂`, all with images that generate under quotients, a
natural isomorphism `(a ⊙ₗ p) ⊙ᵣ b ≅ a ⊙ₗ (p ⊙ᵣ b)` that is the image under `V` of the
middle associator of `Y` at the objects `U₁ x`, `V y`, `U₂ z`. -/
structure DenseBimoduleData (U₁ : X₁ ⥤ A) [U₁.Monoidal] (U₂ : X₂ ⥤ B) [U₂.Monoidal]
    (V : Y ⥤ P) where
  /-- The comparison of the left action of `U₁ x` on `V y` with `V (x ⊙ₗ y)`. -/
  φₗ (x : X₁) (y : Y) : U₁.obj x ⊙ₗ V.obj y ≅ V.obj (x ⊙ₗ y)
  /-- The left comparison isomorphism is natural in the object acted on. -/
  φₗ_natural_right (x : X₁) {y y' : Y} (g : y ⟶ y') :
    U₁.obj x ⊴ₗ V.map g ≫ (φₗ x y').hom = (φₗ x y).hom ≫ V.map (x ⊴ₗ g)
  /-- The left comparison isomorphism is compatible with the associativity isomorphisms of
  the left actions. -/
  φₗ_assoc (x x' : X₁) (y : Y) :
    (αₗ (U₁.obj x) (U₁.obj x') (V.obj y)).hom ≫ U₁.obj x ⊴ₗ (φₗ x' y).hom ≫
        (φₗ x (x' ⊙ₗ y)).hom =
      μ U₁ x x' ⊵ₗ V.obj y ≫ (φₗ (x ⊗ x') y).hom ≫ V.map (αₗ x x' y).hom
  /-- The left comparison isomorphism is compatible with the unit isomorphisms of the left
  actions. -/
  φₗ_unit (y : Y) :
    (λₗ (V.obj y)).hom = ε U₁ ⊵ₗ V.obj y ≫ (φₗ (𝟙_ X₁) y).hom ≫ V.map (λₗ y).hom
  /-- The comparison of the right action of `U₂ z` on `V y` with `V (y ⊙ᵣ z)`. -/
  φᵣ (y : Y) (z : X₂) : V.obj y ⊙ᵣ U₂.obj z ≅ V.obj (y ⊙ᵣ z)
  /-- The right comparison isomorphism is natural in the object acted on. -/
  φᵣ_natural_left {y y' : Y} (g : y ⟶ y') (z : X₂) :
    V.map g ⊵ᵣ U₂.obj z ≫ (φᵣ y' z).hom = (φᵣ y z).hom ≫ V.map (g ⊵ᵣ z)
  /-- The right comparison isomorphism is compatible with the associativity isomorphisms of
  the right actions. -/
  φᵣ_assoc (y : Y) (z z' : X₂) :
    (αᵣ (V.obj y) (U₂.obj z) (U₂.obj z')).hom ≫ (φᵣ y z).hom ⊵ᵣ U₂.obj z' ≫
        (φᵣ (y ⊙ᵣ z) z').hom =
      V.obj y ⊴ᵣ μ U₂ z z' ≫ (φᵣ y (z ⊗ z')).hom ≫ V.map (αᵣ y z z').hom
  /-- The right comparison isomorphism is compatible with the unit isomorphisms of the
  right actions. -/
  φᵣ_unit (y : Y) :
    (ρᵣ (V.obj y)).hom = V.obj y ⊴ᵣ ε U₂ ≫ (φᵣ y (𝟙_ X₂)).hom ≫ V.map (ρᵣ y).hom
  /-- The middle associator. -/
  middle (a : A) (p : P) (b : B) : (a ⊙ₗ p) ⊙ᵣ b ≅ a ⊙ₗ (p ⊙ᵣ b)
  /-- The middle associator is natural in the object acting on the left. -/
  middle_naturality₁ {a a' : A} (f : a ⟶ a') (p : P) (b : B) :
    (f ⊵ₗ p) ⊵ᵣ b ≫ (middle a' p b).hom = (middle a p b).hom ≫ f ⊵ₗ (p ⊙ᵣ b)
  /-- The middle associator is natural in the object acted on. -/
  middle_naturality₂ (a : A) {p p' : P} (g : p ⟶ p') (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (middle a p' b).hom = (middle a p b).hom ≫ a ⊴ₗ (g ⊵ᵣ b)
  /-- The middle associator is natural in the object acting on the right. -/
  middle_naturality₃ (a : A) (p : P) {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ p) ⊴ᵣ h ≫ (middle a p b').hom = (middle a p b).hom ≫ a ⊴ₗ (p ⊴ᵣ h)
  /-- On the objects `U₁ x`, `V y`, `U₂ z` the middle associator is the image of the middle
  associator of `Y`. -/
  middle_app (x : X₁) (y : Y) (z : X₂) :
    (middle (U₁.obj x) (V.obj y) (U₂.obj z)).hom ≫ U₁.obj x ⊴ₗ (φᵣ y z).hom ≫
        (φₗ x (y ⊙ᵣ z)).hom =
      (φₗ x y).hom ⊵ᵣ U₂.obj z ≫ (φᵣ (x ⊙ₗ y) z).hom ≫
        V.map (BimoduleCategory.middleAssocIso x y z).hom
  /-- Every object of `A` is a quotient of an object `U₁ x`. -/
  exists_epi_left (a : A) : ∃ (x : X₁) (π : U₁.obj x ⟶ a), Epi π
  /-- Every object of `B` is a quotient of an object `U₂ z`. -/
  exists_epi_right (b : B) : ∃ (z : X₂) (π : U₂.obj z ⟶ b), Epi π
  /-- Every object of `P` is a quotient of an object `V y`. -/
  exists_epi_middle (p : P) : ∃ (y : Y) (π : V.obj y ⟶ p), Epi π
  /-- The tensor product of `A` preserves epimorphisms in its first variable. -/
  epi_whiskerRight_left {a a' : A} (f : a ⟶ a') (hf : Epi f) (c : A) : Epi (f ▷ c)
  /-- The tensor product of `A` preserves epimorphisms in its second variable. -/
  epi_whiskerLeft_left (a : A) {c c' : A} (g : c ⟶ c') (hg : Epi g) : Epi (a ◁ g)
  /-- The tensor product of `B` preserves epimorphisms in its first variable. -/
  epi_whiskerRight_right {b b' : B} (f : b ⟶ b') (hf : Epi f) (c : B) : Epi (f ▷ c)
  /-- The tensor product of `B` preserves epimorphisms in its second variable. -/
  epi_whiskerLeft_right (b : B) {c c' : B} (g : c ⟶ c') (hg : Epi g) : Epi (b ◁ g)
  /-- The left action preserves epimorphisms in the acting object. -/
  epi_leftActionHomLeft {a a' : A} (f : a ⟶ a') (hf : Epi f) (p : P) : Epi (f ⊵ₗ p)
  /-- The left action preserves epimorphisms in the object acted on. -/
  epi_leftActionHomRight (a : A) {p p' : P} (g : p ⟶ p') (hg : Epi g) : Epi (a ⊴ₗ g)
  /-- The right action preserves epimorphisms in the object acted on. -/
  epi_rightActionHomLeft {p p' : P} (g : p ⟶ p') (hg : Epi g) (b : B) : Epi (g ⊵ᵣ b)
  /-- The right action preserves epimorphisms in the acting object. -/
  epi_rightActionHomRight (p : P) {b b' : B} (f : b ⟶ b') (hf : Epi f) : Epi (p ⊴ᵣ f)

namespace DenseBimoduleData

attribute [reassoc] φₗ_natural_right φₗ_assoc φᵣ_natural_left φᵣ_assoc middle_naturality₁
  middle_naturality₂ middle_naturality₃ middle_app

variable {U₁ : X₁ ⥤ A} [U₁.Monoidal] {U₂ : X₂ ⥤ B} [U₂.Monoidal] {V : Y ⥤ P}
  (d : DenseBimoduleData U₁ U₂ V)

/-- The compatibility of the middle associator with the one of `Y` on the objects `U₁ x`,
`V y`, `U₂ z`, in terms of the inverses of the comparison isomorphisms. -/
theorem middle_inv_app (x : X₁) (y : Y) (z : X₂) :
    V.map (BimoduleCategory.middleAssocIso x y z).hom ≫ (d.φₗ x (y ⊙ᵣ z)).inv ≫
        U₁.obj x ⊴ₗ (d.φᵣ y z).inv =
      (d.φᵣ (x ⊙ₗ y) z).inv ≫ (d.φₗ x y).inv ⊵ᵣ U₂.obj z ≫
        (d.middle (U₁.obj x) (V.obj y) (U₂.obj z)).hom := by
  rw [← cancel_mono (U₁.obj x ⊴ₗ (d.φᵣ y z).hom ≫ (d.φₗ x (y ⊙ᵣ z)).hom)]
  simp only [Category.assoc]
  rw [d.middle_app, MonoidalRightAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The first pentagon identity of the middle associator passes to a quotient of the first
object acting on the left. -/
theorem pentagon_left_of_epi₁ {c c₁ : A} (π : c ⟶ c₁) [Epi π] (c' : A) (m : P) (b : B)
    (h : (αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom =
      (d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) :
    (αₗ c₁ c' m).hom ⊵ᵣ b ≫ (d.middle c₁ (c' ⊙ₗ m) b).hom ≫ c₁ ⊴ₗ (d.middle c' m b).hom =
      (d.middle (c₁ ⊗ c') m b).hom ≫ (αₗ c₁ c' (m ⊙ᵣ b)).hom := by
  have e₁ : Epi (π ▷ c') := d.epi_whiskerRight_left π ‹Epi π› c'
  have e₂ : Epi ((π ▷ c') ⊵ₗ m) := d.epi_leftActionHomLeft _ e₁ m
  have e₃ : Epi (((π ▷ c') ⊵ₗ m) ⊵ᵣ b) := d.epi_rightActionHomLeft _ e₂ b
  rw [← cancel_epi (((π ▷ c') ⊵ₗ m) ⊵ᵣ b)]
  calc ((π ▷ c') ⊵ₗ m) ⊵ᵣ b ≫ (αₗ c₁ c' m).hom ⊵ᵣ b ≫ (d.middle c₁ (c' ⊙ₗ m) b).hom ≫
        c₁ ⊴ₗ (d.middle c' m b).hom
      = ((αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom) ≫
          π ⊵ₗ (c' ⊙ₗ (m ⊙ᵣ b)) := by
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₁,
          MonoidalRightAction.comp_actionHomLeft_assoc, d.middle_naturality₁_assoc,
          ← MonoidalLeftAction.action_exchange, Category.assoc, Category.assoc]
    _ = ((d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) ≫ π ⊵ₗ (c' ⊙ₗ (m ⊙ᵣ b)) := by
        rw [h]
    _ = ((π ▷ c') ⊵ₗ m) ⊵ᵣ b ≫ (d.middle (c₁ ⊗ c') m b).hom ≫ (αₗ c₁ c' (m ⊙ᵣ b)).hom := by
        rw [d.middle_naturality₁_assoc, leftActionAssoc_naturality₁, Category.assoc]

/-- The first pentagon identity of the middle associator passes to a quotient of the second
object acting on the left. -/
theorem pentagon_left_of_epi₂ (c : A) {c' c₁' : A} (π : c' ⟶ c₁') [Epi π] (m : P) (b : B)
    (h : (αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom =
      (d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) :
    (αₗ c c₁' m).hom ⊵ᵣ b ≫ (d.middle c (c₁' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c₁' m b).hom =
      (d.middle (c ⊗ c₁') m b).hom ≫ (αₗ c c₁' (m ⊙ᵣ b)).hom := by
  have e₁ : Epi (c ◁ π) := d.epi_whiskerLeft_left c π ‹Epi π›
  have e₂ : Epi ((c ◁ π) ⊵ₗ m) := d.epi_leftActionHomLeft _ e₁ m
  have e₃ : Epi (((c ◁ π) ⊵ₗ m) ⊵ᵣ b) := d.epi_rightActionHomLeft _ e₂ b
  rw [← cancel_epi (((c ◁ π) ⊵ₗ m) ⊵ᵣ b)]
  calc ((c ◁ π) ⊵ₗ m) ⊵ᵣ b ≫ (αₗ c c₁' m).hom ⊵ᵣ b ≫ (d.middle c (c₁' ⊙ₗ m) b).hom ≫
        c ⊴ₗ (d.middle c₁' m b).hom
      = ((αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom) ≫
          c ⊴ₗ (π ⊵ₗ (m ⊙ᵣ b)) := by
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₂,
          MonoidalRightAction.comp_actionHomLeft_assoc, d.middle_naturality₂_assoc,
          ← MonoidalLeftAction.actionHomRight_comp, d.middle_naturality₁,
          MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc]
    _ = ((d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) ≫ c ⊴ₗ (π ⊵ₗ (m ⊙ᵣ b)) := by
        rw [h]
    _ = ((c ◁ π) ⊵ₗ m) ⊵ᵣ b ≫ (d.middle (c ⊗ c₁') m b).hom ≫ (αₗ c c₁' (m ⊙ᵣ b)).hom := by
        rw [d.middle_naturality₁_assoc, leftActionAssoc_naturality₂, Category.assoc]

/-- The first pentagon identity of the middle associator passes to a quotient of the object
acted on. -/
theorem pentagon_left_of_epi₃ (c c' : A) {m m₁ : P} (π : m ⟶ m₁) [Epi π] (b : B)
    (h : (αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom =
      (d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) :
    (αₗ c c' m₁).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m₁) b).hom ≫ c ⊴ₗ (d.middle c' m₁ b).hom =
      (d.middle (c ⊗ c') m₁ b).hom ≫ (αₗ c c' (m₁ ⊙ᵣ b)).hom := by
  have e₁ : Epi ((c ⊗ c') ⊴ₗ π) := d.epi_leftActionHomRight _ π ‹Epi π›
  have e₂ : Epi (((c ⊗ c') ⊴ₗ π) ⊵ᵣ b) := d.epi_rightActionHomLeft _ e₁ b
  rw [← cancel_epi (((c ⊗ c') ⊴ₗ π) ⊵ᵣ b)]
  calc ((c ⊗ c') ⊴ₗ π) ⊵ᵣ b ≫ (αₗ c c' m₁).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m₁) b).hom ≫
        c ⊴ₗ (d.middle c' m₁ b).hom
      = ((αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom) ≫
          c ⊴ₗ (c' ⊴ₗ (π ⊵ᵣ b)) := by
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₃,
          MonoidalRightAction.comp_actionHomLeft_assoc, d.middle_naturality₂_assoc,
          ← MonoidalLeftAction.actionHomRight_comp, d.middle_naturality₂,
          MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc]
    _ = ((d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) ≫ c ⊴ₗ (c' ⊴ₗ (π ⊵ᵣ b)) := by
        rw [h]
    _ = ((c ⊗ c') ⊴ₗ π) ⊵ᵣ b ≫ (d.middle (c ⊗ c') m₁ b).hom ≫ (αₗ c c' (m₁ ⊙ᵣ b)).hom := by
        rw [d.middle_naturality₂_assoc, leftActionAssoc_naturality₃, Category.assoc]

/-- The first pentagon identity of the middle associator passes to a quotient of the object
acting on the right. -/
theorem pentagon_left_of_epi₄ (c c' : A) (m : P) {b b₁ : B} (π : b ⟶ b₁) [Epi π]
    (h : (αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom =
      (d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) :
    (αₗ c c' m).hom ⊵ᵣ b₁ ≫ (d.middle c (c' ⊙ₗ m) b₁).hom ≫ c ⊴ₗ (d.middle c' m b₁).hom =
      (d.middle (c ⊗ c') m b₁).hom ≫ (αₗ c c' (m ⊙ᵣ b₁)).hom := by
  have e₁ : Epi (((c ⊗ c') ⊙ₗ m) ⊴ᵣ π) := d.epi_rightActionHomRight _ π ‹Epi π›
  rw [← cancel_epi (((c ⊗ c') ⊙ₗ m) ⊴ᵣ π)]
  calc ((c ⊗ c') ⊙ₗ m) ⊴ᵣ π ≫ (αₗ c c' m).hom ⊵ᵣ b₁ ≫ (d.middle c (c' ⊙ₗ m) b₁).hom ≫
        c ⊴ₗ (d.middle c' m b₁).hom
      = ((αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom) ≫
          c ⊴ₗ (c' ⊴ₗ (m ⊴ᵣ π)) := by
        rw [MonoidalRightAction.action_exchange_assoc, d.middle_naturality₃_assoc,
          ← MonoidalLeftAction.actionHomRight_comp, d.middle_naturality₃,
          MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc]
    _ = ((d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom) ≫ c ⊴ₗ (c' ⊴ₗ (m ⊴ᵣ π)) := by
        rw [h]
    _ = ((c ⊗ c') ⊙ₗ m) ⊴ᵣ π ≫ (d.middle (c ⊗ c') m b₁).hom ≫ (αₗ c c' (m ⊙ᵣ b₁)).hom := by
        rw [d.middle_naturality₃_assoc, leftActionAssoc_naturality₃, Category.assoc]

/-- The first pentagon identity of the middle associator holds on the objects `U₁ x`,
`U₁ x'`, `V y`, `U₂ z`, as the image of the one of `Y`. -/
theorem pentagon_left_app (x x' : X₁) (y : Y) (z : X₂) :
    (αₗ (U₁.obj x) (U₁.obj x') (V.obj y)).hom ⊵ᵣ U₂.obj z ≫
        (d.middle (U₁.obj x) (U₁.obj x' ⊙ₗ V.obj y) (U₂.obj z)).hom ≫
          U₁.obj x ⊴ₗ (d.middle (U₁.obj x') (V.obj y) (U₂.obj z)).hom =
      (d.middle (U₁.obj x ⊗ U₁.obj x') (V.obj y) (U₂.obj z)).hom ≫
        (αₗ (U₁.obj x) (U₁.obj x') (V.obj y ⊙ᵣ U₂.obj z)).hom := by
  have hR : ((d.middle (U₁.obj x ⊗ U₁.obj x') (V.obj y) (U₂.obj z)).hom ≫
        (αₗ (U₁.obj x) (U₁.obj x') (V.obj y ⊙ᵣ U₂.obj z)).hom) ≫
        U₁.obj x ⊴ₗ (U₁.obj x' ⊴ₗ (d.φᵣ y z).hom) ≫
          U₁.obj x ⊴ₗ (d.φₗ x' (y ⊙ᵣ z)).hom ≫ (d.φₗ x (x' ⊙ₗ (y ⊙ᵣ z))).hom =
      ((μ U₁ x x' ⊵ₗ V.obj y) ⊵ᵣ U₂.obj z ≫ (d.φₗ (x ⊗ x') y).hom ⊵ᵣ U₂.obj z ≫
        (d.φᵣ ((x ⊗ x') ⊙ₗ y) z).hom) ≫
        V.map ((BimoduleCategory.middleAssocIso (x ⊗ x') y z).hom ≫
          (αₗ x x' (y ⊙ᵣ z)).hom) := by
    simp only [Category.assoc]
    rw [← leftActionAssoc_naturality₃_assoc, d.φₗ_assoc,
      MonoidalLeftAction.action_exchange_assoc, ← d.middle_naturality₁_assoc,
      d.middle_app_assoc, Functor.map_comp]
  have hL : ((αₗ (U₁.obj x) (U₁.obj x') (V.obj y)).hom ⊵ᵣ U₂.obj z ≫
        (d.middle (U₁.obj x) (U₁.obj x' ⊙ₗ V.obj y) (U₂.obj z)).hom ≫
          U₁.obj x ⊴ₗ (d.middle (U₁.obj x') (V.obj y) (U₂.obj z)).hom) ≫
        U₁.obj x ⊴ₗ (U₁.obj x' ⊴ₗ (d.φᵣ y z).hom) ≫
          U₁.obj x ⊴ₗ (d.φₗ x' (y ⊙ᵣ z)).hom ≫ (d.φₗ x (x' ⊙ₗ (y ⊙ᵣ z))).hom =
      ((μ U₁ x x' ⊵ₗ V.obj y) ⊵ᵣ U₂.obj z ≫ (d.φₗ (x ⊗ x') y).hom ⊵ᵣ U₂.obj z ≫
        (d.φᵣ ((x ⊗ x') ⊙ₗ y) z).hom) ≫
        V.map ((αₗ x x' y).hom ⊵ᵣ z ≫ (BimoduleCategory.middleAssocIso x (x' ⊙ₗ y) z).hom ≫
          x ⊴ₗ (BimoduleCategory.middleAssocIso x' y z).hom) := by
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc]
    simp only [Category.assoc]
    rw [d.middle_app, MonoidalLeftAction.actionHomRight_comp,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    rw [d.φₗ_natural_right, ← d.middle_naturality₂_assoc, d.middle_app_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc]
    simp only [Category.assoc]
    rw [d.φₗ_assoc, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]
    rw [d.φᵣ_natural_left_assoc, Functor.map_comp, Functor.map_comp]
  rw [← cancel_mono (U₁.obj x ⊴ₗ (U₁.obj x' ⊴ₗ (d.φᵣ y z).hom) ≫
    U₁.obj x ⊴ₗ (d.φₗ x' (y ⊙ᵣ z)).hom ≫ (d.φₗ x (x' ⊙ₗ (y ⊙ᵣ z))).hom)]
  refine (hL.trans ?_).trans hR.symm
  rw [BimoduleCategory.pentagon_left]

/-- The first pentagon identity of the middle associator holds for all objects. -/
theorem pentagon_left' (c c' : A) (m : P) (b : B) :
    (αₗ c c' m).hom ⊵ᵣ b ≫ (d.middle c (c' ⊙ₗ m) b).hom ≫ c ⊴ₗ (d.middle c' m b).hom =
      (d.middle (c ⊗ c') m b).hom ≫ (αₗ c c' (m ⊙ᵣ b)).hom := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left c
  obtain ⟨x', π₂, h₂⟩ := d.exists_epi_left c'
  obtain ⟨y, π₃, h₃⟩ := d.exists_epi_middle m
  obtain ⟨z, π₄, h₄⟩ := d.exists_epi_right b
  exact d.pentagon_left_of_epi₄ _ _ _ π₄ (d.pentagon_left_of_epi₃ _ _ π₃ _
    (d.pentagon_left_of_epi₂ _ π₂ _ _ (d.pentagon_left_of_epi₁ π₁ _ _ _
      (d.pentagon_left_app x x' y z))))

/-- The second pentagon identity of the middle associator passes to a quotient of the
object acting on the left. -/
theorem pentagon_right_of_epi₁ {c c₁ : A} (π : c ⟶ c₁) [Epi π] (m : P) (b b' : B)
    (h : (d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫ (d.middle c (m ⊙ᵣ b) b').hom) :
    (d.middle c₁ m (b ⊗ b')).hom ≫ c₁ ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (c₁ ⊙ₗ m) b b').hom ≫ (d.middle c₁ m b).hom ⊵ᵣ b' ≫
        (d.middle c₁ (m ⊙ᵣ b) b').hom := by
  have e₁ : Epi (π ⊵ₗ m) := d.epi_leftActionHomLeft π ‹Epi π› m
  have e₂ : Epi ((π ⊵ₗ m) ⊵ᵣ (b ⊗ b')) := d.epi_rightActionHomLeft _ e₁ _
  rw [← cancel_epi ((π ⊵ₗ m) ⊵ᵣ (b ⊗ b'))]
  calc (π ⊵ₗ m) ⊵ᵣ (b ⊗ b') ≫ (d.middle c₁ m (b ⊗ b')).hom ≫ c₁ ⊴ₗ (αᵣ m b b').hom
      = ((d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom) ≫ π ⊵ₗ ((m ⊙ᵣ b) ⊙ᵣ b') := by
        rw [d.middle_naturality₁_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc]
    _ = ((αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫
          (d.middle c (m ⊙ᵣ b) b').hom) ≫ π ⊵ₗ ((m ⊙ᵣ b) ⊙ᵣ b') := by
        rw [h]
    _ = (π ⊵ₗ m) ⊵ᵣ (b ⊗ b') ≫ (αᵣ (c₁ ⊙ₗ m) b b').hom ≫ (d.middle c₁ m b).hom ⊵ᵣ b' ≫
          (d.middle c₁ (m ⊙ᵣ b) b').hom := by
        rw [rightActionAssoc_naturality₃_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
          d.middle_naturality₁, MonoidalRightAction.comp_actionHomLeft_assoc,
          d.middle_naturality₁, Category.assoc, Category.assoc]

/-- The second pentagon identity of the middle associator passes to a quotient of the
object acted on. -/
theorem pentagon_right_of_epi₂ (c : A) {m m₁ : P} (π : m ⟶ m₁) [Epi π] (b b' : B)
    (h : (d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫ (d.middle c (m ⊙ᵣ b) b').hom) :
    (d.middle c m₁ (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m₁ b b').hom =
      (αᵣ (c ⊙ₗ m₁) b b').hom ≫ (d.middle c m₁ b).hom ⊵ᵣ b' ≫
        (d.middle c (m₁ ⊙ᵣ b) b').hom := by
  have e₁ : Epi (c ⊴ₗ π) := d.epi_leftActionHomRight c π ‹Epi π›
  have e₂ : Epi ((c ⊴ₗ π) ⊵ᵣ (b ⊗ b')) := d.epi_rightActionHomLeft _ e₁ _
  rw [← cancel_epi ((c ⊴ₗ π) ⊵ᵣ (b ⊗ b'))]
  calc (c ⊴ₗ π) ⊵ᵣ (b ⊗ b') ≫ (d.middle c m₁ (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m₁ b b').hom
      = ((d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom) ≫
          c ⊴ₗ ((π ⊵ᵣ b) ⊵ᵣ b') := by
        rw [d.middle_naturality₂_assoc, ← MonoidalLeftAction.actionHomRight_comp,
          rightActionAssoc_naturality₃, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    _ = ((αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫
          (d.middle c (m ⊙ᵣ b) b').hom) ≫ c ⊴ₗ ((π ⊵ᵣ b) ⊵ᵣ b') := by
        rw [h]
    _ = (c ⊴ₗ π) ⊵ᵣ (b ⊗ b') ≫ (αᵣ (c ⊙ₗ m₁) b b').hom ≫ (d.middle c m₁ b).hom ⊵ᵣ b' ≫
          (d.middle c (m₁ ⊙ᵣ b) b').hom := by
        rw [rightActionAssoc_naturality₃_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
          d.middle_naturality₂, MonoidalRightAction.comp_actionHomLeft_assoc,
          d.middle_naturality₂, Category.assoc, Category.assoc]

/-- The second pentagon identity of the middle associator passes to a quotient of the first
object acting on the right. -/
theorem pentagon_right_of_epi₃ (c : A) (m : P) {b b₁ : B} (π : b ⟶ b₁) [Epi π] (b' : B)
    (h : (d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫ (d.middle c (m ⊙ᵣ b) b').hom) :
    (d.middle c m (b₁ ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b₁ b').hom =
      (αᵣ (c ⊙ₗ m) b₁ b').hom ≫ (d.middle c m b₁).hom ⊵ᵣ b' ≫
        (d.middle c (m ⊙ᵣ b₁) b').hom := by
  have e₁ : Epi (π ▷ b') := d.epi_whiskerRight_right π ‹Epi π› b'
  have e₂ : Epi ((c ⊙ₗ m) ⊴ᵣ (π ▷ b')) := d.epi_rightActionHomRight _ _ e₁
  rw [← cancel_epi ((c ⊙ₗ m) ⊴ᵣ (π ▷ b'))]
  calc (c ⊙ₗ m) ⊴ᵣ (π ▷ b') ≫ (d.middle c m (b₁ ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b₁ b').hom
      = ((d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom) ≫
          c ⊴ₗ ((m ⊴ᵣ π) ⊵ᵣ b') := by
        rw [d.middle_naturality₃_assoc, ← MonoidalLeftAction.actionHomRight_comp,
          rightActionAssoc_naturality₁, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    _ = ((αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫
          (d.middle c (m ⊙ᵣ b) b').hom) ≫ c ⊴ₗ ((m ⊴ᵣ π) ⊵ᵣ b') := by
        rw [h]
    _ = (c ⊙ₗ m) ⊴ᵣ (π ▷ b') ≫ (αᵣ (c ⊙ₗ m) b₁ b').hom ≫ (d.middle c m b₁).hom ⊵ᵣ b' ≫
          (d.middle c (m ⊙ᵣ b₁) b').hom := by
        rw [rightActionAssoc_naturality₁_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
          d.middle_naturality₃, MonoidalRightAction.comp_actionHomLeft_assoc,
          d.middle_naturality₂, Category.assoc, Category.assoc]

/-- The second pentagon identity of the middle associator passes to a quotient of the
second object acting on the right. -/
theorem pentagon_right_of_epi₄ (c : A) (m : P) (b : B) {b' b₁' : B} (π : b' ⟶ b₁') [Epi π]
    (h : (d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫ (d.middle c (m ⊙ᵣ b) b').hom) :
    (d.middle c m (b ⊗ b₁')).hom ≫ c ⊴ₗ (αᵣ m b b₁').hom =
      (αᵣ (c ⊙ₗ m) b b₁').hom ≫ (d.middle c m b).hom ⊵ᵣ b₁' ≫
        (d.middle c (m ⊙ᵣ b) b₁').hom := by
  have e₁ : Epi (b ◁ π) := d.epi_whiskerLeft_right b π ‹Epi π›
  have e₂ : Epi ((c ⊙ₗ m) ⊴ᵣ (b ◁ π)) := d.epi_rightActionHomRight _ _ e₁
  rw [← cancel_epi ((c ⊙ₗ m) ⊴ᵣ (b ◁ π))]
  calc (c ⊙ₗ m) ⊴ᵣ (b ◁ π) ≫ (d.middle c m (b ⊗ b₁')).hom ≫ c ⊴ₗ (αᵣ m b b₁').hom
      = ((d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom) ≫
          c ⊴ₗ ((m ⊙ᵣ b) ⊴ᵣ π) := by
        rw [d.middle_naturality₃_assoc, ← MonoidalLeftAction.actionHomRight_comp,
          rightActionAssoc_naturality₂, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    _ = ((αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫
          (d.middle c (m ⊙ᵣ b) b').hom) ≫ c ⊴ₗ ((m ⊙ᵣ b) ⊴ᵣ π) := by
        rw [h]
    _ = (c ⊙ₗ m) ⊴ᵣ (b ◁ π) ≫ (αᵣ (c ⊙ₗ m) b b₁').hom ≫ (d.middle c m b).hom ⊵ᵣ b₁' ≫
          (d.middle c (m ⊙ᵣ b) b₁').hom := by
        rw [rightActionAssoc_naturality₂_assoc, MonoidalRightAction.action_exchange_assoc,
          d.middle_naturality₃, Category.assoc, Category.assoc]

/-- The second pentagon identity of the middle associator holds on the objects `U₁ x`,
`V y`, `U₂ z`, `U₂ z'`, as the image of the one of `Y`. -/
theorem pentagon_right_app (x : X₁) (y : Y) (z z' : X₂) :
    (d.middle (U₁.obj x) (V.obj y) (U₂.obj z ⊗ U₂.obj z')).hom ≫
        U₁.obj x ⊴ₗ (αᵣ (V.obj y) (U₂.obj z) (U₂.obj z')).hom =
      (αᵣ (U₁.obj x ⊙ₗ V.obj y) (U₂.obj z) (U₂.obj z')).hom ≫
        (d.middle (U₁.obj x) (V.obj y) (U₂.obj z)).hom ⊵ᵣ U₂.obj z' ≫
          (d.middle (U₁.obj x) (V.obj y ⊙ᵣ U₂.obj z) (U₂.obj z')).hom := by
  have hL : ((d.middle (U₁.obj x) (V.obj y) (U₂.obj z ⊗ U₂.obj z')).hom ≫
        U₁.obj x ⊴ₗ (αᵣ (V.obj y) (U₂.obj z) (U₂.obj z')).hom) ≫
        U₁.obj x ⊴ₗ ((d.φᵣ y z).hom ⊵ᵣ U₂.obj z') ≫
          U₁.obj x ⊴ₗ (d.φᵣ (y ⊙ᵣ z) z').hom ≫ (d.φₗ x ((y ⊙ᵣ z) ⊙ᵣ z')).hom =
      ((U₁.obj x ⊙ₗ V.obj y) ⊴ᵣ μ U₂ z z' ≫ (d.φₗ x y).hom ⊵ᵣ U₂.obj (z ⊗ z') ≫
        (d.φᵣ (x ⊙ₗ y) (z ⊗ z')).hom) ≫
        V.map ((BimoduleCategory.middleAssocIso x y (z ⊗ z')).hom ≫
          x ⊴ₗ (αᵣ y z z').hom) := by
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc]
    simp only [Category.assoc]
    rw [d.φᵣ_assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    rw [d.φₗ_natural_right, ← d.middle_naturality₃_assoc, d.middle_app_assoc,
      Functor.map_comp]
  have hR : ((αᵣ (U₁.obj x ⊙ₗ V.obj y) (U₂.obj z) (U₂.obj z')).hom ≫
        (d.middle (U₁.obj x) (V.obj y) (U₂.obj z)).hom ⊵ᵣ U₂.obj z' ≫
          (d.middle (U₁.obj x) (V.obj y ⊙ᵣ U₂.obj z) (U₂.obj z')).hom) ≫
        U₁.obj x ⊴ₗ ((d.φᵣ y z).hom ⊵ᵣ U₂.obj z') ≫
          U₁.obj x ⊴ₗ (d.φᵣ (y ⊙ᵣ z) z').hom ≫ (d.φₗ x ((y ⊙ᵣ z) ⊙ᵣ z')).hom =
      ((U₁.obj x ⊙ₗ V.obj y) ⊴ᵣ μ U₂ z z' ≫ (d.φₗ x y).hom ⊵ᵣ U₂.obj (z ⊗ z') ≫
        (d.φᵣ (x ⊙ₗ y) (z ⊗ z')).hom) ≫
        V.map ((αᵣ (x ⊙ₗ y) z z').hom ≫
          (BimoduleCategory.middleAssocIso x y z).hom ⊵ᵣ z' ≫
            (BimoduleCategory.middleAssocIso x (y ⊙ᵣ z) z').hom) := by
    simp only [Category.assoc]
    rw [← d.middle_naturality₂_assoc, d.middle_app,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc]
    simp only [Category.assoc]
    rw [d.middle_app, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]
    rw [d.φᵣ_natural_left_assoc, ← rightActionAssoc_naturality₃_assoc, d.φᵣ_assoc_assoc,
      ← MonoidalRightAction.action_exchange_assoc, Functor.map_comp, Functor.map_comp]
  rw [← cancel_mono (U₁.obj x ⊴ₗ ((d.φᵣ y z).hom ⊵ᵣ U₂.obj z') ≫
    U₁.obj x ⊴ₗ (d.φᵣ (y ⊙ᵣ z) z').hom ≫ (d.φₗ x ((y ⊙ᵣ z) ⊙ᵣ z')).hom)]
  refine (hL.trans ?_).trans hR.symm
  rw [BimoduleCategory.pentagon_right]

/-- The second pentagon identity of the middle associator holds for all objects. -/
theorem pentagon_right' (c : A) (m : P) (b b' : B) :
    (d.middle c m (b ⊗ b')).hom ≫ c ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (c ⊙ₗ m) b b').hom ≫ (d.middle c m b).hom ⊵ᵣ b' ≫ (d.middle c (m ⊙ᵣ b) b').hom := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left c
  obtain ⟨y, π₂, h₂⟩ := d.exists_epi_middle m
  obtain ⟨z, π₃, h₃⟩ := d.exists_epi_right b
  obtain ⟨z', π₄, h₄⟩ := d.exists_epi_right b'
  exact d.pentagon_right_of_epi₄ _ _ _ π₄ (d.pentagon_right_of_epi₃ _ _ π₃ _
    (d.pentagon_right_of_epi₂ _ π₂ _ _ (d.pentagon_right_of_epi₁ π₁ _ _ _
      (d.pentagon_right_app x y z z'))))

/-- The compatibility of the middle associator with the unit isomorphism of the left action
passes to a quotient of the object acted on. -/
theorem triangle_left_of_epi₁ {m m₁ : P} (π : m ⟶ m₁) [Epi π] (b : B)
    (h : (d.middle (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b) :
    (d.middle (𝟙_ A) m₁ b).hom ≫ (λₗ (m₁ ⊙ᵣ b)).hom = (λₗ m₁).hom ⊵ᵣ b := by
  have e₁ : Epi (𝟙_ A ⊴ₗ π) := d.epi_leftActionHomRight _ π ‹Epi π›
  have e₂ : Epi ((𝟙_ A ⊴ₗ π) ⊵ᵣ b) := d.epi_rightActionHomLeft _ e₁ b
  rw [← cancel_epi ((𝟙_ A ⊴ₗ π) ⊵ᵣ b), d.middle_naturality₂_assoc, leftActionUnit_naturality,
    reassoc_of% h, ← MonoidalRightAction.comp_actionHomLeft,
    ← MonoidalRightAction.comp_actionHomLeft, leftActionUnit_naturality]

/-- The compatibility of the middle associator with the unit isomorphism of the left action
passes to a quotient of the object acting on the right. -/
theorem triangle_left_of_epi₂ (m : P) {b b₁ : B} (π : b ⟶ b₁) [Epi π]
    (h : (d.middle (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b) :
    (d.middle (𝟙_ A) m b₁).hom ≫ (λₗ (m ⊙ᵣ b₁)).hom = (λₗ m).hom ⊵ᵣ b₁ := by
  have e₁ : Epi ((𝟙_ A ⊙ₗ m) ⊴ᵣ π) := d.epi_rightActionHomRight _ π ‹Epi π›
  rw [← cancel_epi ((𝟙_ A ⊙ₗ m) ⊴ᵣ π), d.middle_naturality₃_assoc, leftActionUnit_naturality,
    reassoc_of% h, MonoidalRightAction.action_exchange]

/-- The compatibility of the middle associator with the unit isomorphism of the left action
holds on the objects `V y` and `U₂ z`, as the image of the one of `Y`. -/
theorem triangle_left_app (y : Y) (z : X₂) :
    (d.middle (𝟙_ A) (V.obj y) (U₂.obj z)).hom ≫ (λₗ (V.obj y ⊙ᵣ U₂.obj z)).hom =
      (λₗ (V.obj y)).hom ⊵ᵣ U₂.obj z := by
  rw [← cancel_mono (d.φᵣ y z).hom, Category.assoc, ← leftActionUnit_naturality, d.φₗ_unit,
    MonoidalLeftAction.action_exchange_assoc, ← d.middle_naturality₁_assoc,
    d.middle_app_assoc, ← Functor.map_comp, BimoduleCategory.triangle_left,
    ← d.φᵣ_natural_left, d.φₗ_unit, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc]

/-- The compatibility of the middle associator with the unit isomorphism of the left action
holds for all objects. -/
theorem triangle_left' (m : P) (b : B) :
    (d.middle (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b := by
  obtain ⟨y, π₁, h₁⟩ := d.exists_epi_middle m
  obtain ⟨z, π₂, h₂⟩ := d.exists_epi_right b
  exact d.triangle_left_of_epi₂ _ π₂ (d.triangle_left_of_epi₁ π₁ _ (d.triangle_left_app y z))

/-- The compatibility of the middle associator with the unit isomorphism of the right
action passes to a quotient of the object acting on the left. -/
theorem triangle_right_of_epi₁ {c c₁ : A} (π : c ⟶ c₁) [Epi π] (m : P)
    (h : (d.middle c m (𝟙_ B)).hom ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom) :
    (d.middle c₁ m (𝟙_ B)).hom ≫ c₁ ⊴ₗ (ρᵣ m).hom = (ρᵣ (c₁ ⊙ₗ m)).hom := by
  have e₁ : Epi (π ⊵ₗ m) := d.epi_leftActionHomLeft π ‹Epi π› m
  have e₂ : Epi ((π ⊵ₗ m) ⊵ᵣ 𝟙_ B) := d.epi_rightActionHomLeft _ e₁ _
  rw [← cancel_epi ((π ⊵ₗ m) ⊵ᵣ 𝟙_ B), d.middle_naturality₁_assoc,
    ← MonoidalLeftAction.action_exchange, reassoc_of% h, rightActionUnit_naturality]

/-- The compatibility of the middle associator with the unit isomorphism of the right
action passes to a quotient of the object acted on. -/
theorem triangle_right_of_epi₂ (c : A) {m m₁ : P} (π : m ⟶ m₁) [Epi π]
    (h : (d.middle c m (𝟙_ B)).hom ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom) :
    (d.middle c m₁ (𝟙_ B)).hom ≫ c ⊴ₗ (ρᵣ m₁).hom = (ρᵣ (c ⊙ₗ m₁)).hom := by
  have e₁ : Epi (c ⊴ₗ π) := d.epi_leftActionHomRight c π ‹Epi π›
  have e₂ : Epi ((c ⊴ₗ π) ⊵ᵣ 𝟙_ B) := d.epi_rightActionHomLeft _ e₁ _
  rw [← cancel_epi ((c ⊴ₗ π) ⊵ᵣ 𝟙_ B), d.middle_naturality₂_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, rightActionUnit_naturality,
    MonoidalLeftAction.actionHomRight_comp, reassoc_of% h, rightActionUnit_naturality]

/-- The compatibility of the middle associator with the unit isomorphism of the right
action holds on the objects `U₁ x` and `V y`, as the image of the one of `Y`. -/
theorem triangle_right_app (x : X₁) (y : Y) :
    (d.middle (U₁.obj x) (V.obj y) (𝟙_ B)).hom ≫ U₁.obj x ⊴ₗ (ρᵣ (V.obj y)).hom =
      (ρᵣ (U₁.obj x ⊙ₗ V.obj y)).hom := by
  rw [← cancel_mono (d.φₗ x y).hom, Category.assoc, ← rightActionUnit_naturality,
    d.φᵣ_unit (x ⊙ₗ y), ← MonoidalRightAction.action_exchange_assoc,
    ← BimoduleCategory.triangle_right, Functor.map_comp, ← d.middle_app_assoc,
    ← d.φₗ_natural_right, d.middle_naturality₃_assoc, d.φᵣ_unit y,
    MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, Category.assoc]

/-- The compatibility of the middle associator with the unit isomorphism of the right
action holds for all objects. -/
theorem triangle_right' (c : A) (m : P) :
    (d.middle c m (𝟙_ B)).hom ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left c
  obtain ⟨y, π₂, h₂⟩ := d.exists_epi_middle m
  exact d.triangle_right_of_epi₂ _ π₂ (d.triangle_right_of_epi₁ π₁ _
    (d.triangle_right_app x y))

/-- The bimodule category structure on `P` whose middle associator is `d.middle`: its
coherence identities hold on the generators, as images of those of `Y`, and hence for all
objects. -/
@[instance_reducible]
def bimoduleCategory : BimoduleCategory A B P where
  middleAssocIso := d.middle
  middleAssocIso_hom_naturality f g h := by
    rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    rw [d.middle_naturality₃, d.middle_naturality₂_assoc, d.middle_naturality₁_assoc]
  pentagon_left := d.pentagon_left'
  pentagon_right := d.pentagon_right'
  triangle_left := d.triangle_left'
  triangle_right := d.triangle_right'

end DenseBimoduleData

end TensorCat

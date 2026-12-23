import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.LinearOverNatIso
import Canon.Lemmas.TensorCat.Dual.ProductAction
import Canon.Lemmas.TensorCat.Dual.ProductAssociative

/-!
# Linear functors on products

Functors that commute with actions through monoidal functors (`TensorCat.LeftLinearOver`,
`TensorCat.RightLinearOver`): the identity, products, the associator of a triple product and
transport along natural isomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.OplaxMonoidal

namespace Published3.Links.TensDuals

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆ v₇ u₇ v₈ u₈

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory
  prodAssociatorMonoidal

section Id

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] (M : Type u₂) [Category.{v₂} M]

/-- The identity functor commutes with left actions. -/
def idLeftLinearOver [MonoidalLeftAction A M] : LeftLinearOver (𝟭 A) (𝟭 M) where
  iso a m := Iso.refl (a ⊙ₗ m)
  naturality_left f m := by simp
  naturality_right a _ _ g := by simp
  associativity a a' m := by simp
  unitality m := by simp

/-- The identity functor commutes with right actions. -/
def idRightLinearOver [MonoidalRightAction A M] : RightLinearOver (𝟭 A) (𝟭 M) where
  iso m a := Iso.refl (m ⊙ᵣ a)
  naturality_left g a := by simp
  naturality_right m _ _ f := by simp
  associativity m a a' := by simp
  unitality m := by simp

end Id

section Prod

variable {X₁ : Type u₁} [Category.{v₁} X₁] [MonoidalCategory X₁]
  {X₂ : Type u₂} [Category.{v₂} X₂] [MonoidalCategory X₂]
  {W₁ : Type u₃} [Category.{v₃} W₁] [MonoidalCategory W₁]
  {W₂ : Type u₄} [Category.{v₄} W₂] [MonoidalCategory W₂]
  {Y₁ : Type u₅} [Category.{v₅} Y₁] {Y₂ : Type u₆} [Category.{v₆} Y₂]
  {M₁ : Type u₇} [Category.{v₇} M₁] {M₂ : Type u₈} [Category.{v₈} M₂]
  {U₁ : X₁ ⥤ W₁} [U₁.Monoidal] {U₂ : X₂ ⥤ W₂} [U₂.Monoidal] {V₁ : Y₁ ⥤ M₁} {V₂ : Y₂ ⥤ M₂}

/-- A product of functors that commute with left actions. -/
def prodLeftLinearOver [MonoidalLeftAction X₁ Y₁] [MonoidalLeftAction X₂ Y₂]
    [MonoidalLeftAction W₁ M₁] [MonoidalLeftAction W₂ M₂] (l₁ : LeftLinearOver U₁ V₁)
    (l₂ : LeftLinearOver U₂ V₂) : LeftLinearOver (U₁.prod U₂) (V₁.prod V₂) where
  iso x y := (l₁.iso x.1 y.1).prod (l₂.iso x.2 y.2)
  naturality_left f y := Prod.ext (l₁.naturality_left f.1 y.1) (l₂.naturality_left f.2 y.2)
  naturality_right x _ _ g := Prod.ext (l₁.naturality_right x.1 g.1) (l₂.naturality_right x.2 g.2)
  associativity x x' y :=
    Prod.ext (l₁.associativity x.1 x'.1 y.1) (l₂.associativity x.2 x'.2 y.2)
  unitality y := Prod.ext (l₁.unitality y.1) (l₂.unitality y.2)

/-- A product of functors that commute with right actions. -/
def prodRightLinearOver [MonoidalRightAction X₁ Y₁] [MonoidalRightAction X₂ Y₂]
    [MonoidalRightAction W₁ M₁] [MonoidalRightAction W₂ M₂] (r₁ : RightLinearOver U₁ V₁)
    (r₂ : RightLinearOver U₂ V₂) : RightLinearOver (U₁.prod U₂) (V₁.prod V₂) where
  iso y x := (r₁.iso y.1 x.1).prod (r₂.iso y.2 x.2)
  naturality_left g x := Prod.ext (r₁.naturality_left g.1 x.1) (r₂.naturality_left g.2 x.2)
  naturality_right y _ _ f := Prod.ext (r₁.naturality_right y.1 f.1) (r₂.naturality_right y.2 f.2)
  associativity y x x' :=
    Prod.ext (r₁.associativity y.1 x.1 x'.1) (r₂.associativity y.2 x.2 x'.2)
  unitality y := Prod.ext (r₁.unitality y.1) (r₂.unitality y.2)

end Prod

section Assoc

variable (A₁ : Type u₁) [Category.{v₁} A₁] [MonoidalCategory A₁]
  (A₂ : Type u₂) [Category.{v₂} A₂] [MonoidalCategory A₂]
  (A₃ : Type u₃) [Category.{v₃} A₃] [MonoidalCategory A₃]
  (M₁ : Type u₄) [Category.{v₄} M₁] (M₂ : Type u₅) [Category.{v₅} M₂]
  (M₃ : Type u₆) [Category.{v₆} M₃]

/-- The associator of a triple product commutes with left actions. -/
def assocLeftLinearOver [MonoidalLeftAction A₁ M₁] [MonoidalLeftAction A₂ M₂]
    [MonoidalLeftAction A₃ M₃] :
    LeftLinearOver (prod.associator A₁ A₂ A₃) (prod.associator M₁ M₂ M₃) where
  iso a m := Iso.refl (a.1.1 ⊙ₗ m.1.1, a.1.2 ⊙ₗ m.1.2, a.2 ⊙ₗ m.2)
  naturality_left f m := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right a _ _ g := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity a a' m := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m.1.1 ≫ (αₗ a.1.1 a'.1.1 m.1.1).hom =
        (αₗ a.1.1 a'.1.1 m.1.1).hom ≫ 𝟙 _ ≫ a.1.1 ⊴ₗ 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m.1.2 ≫ (αₗ a.1.2 a'.1.2 m.1.2).hom =
        (αₗ a.1.2 a'.1.2 m.1.2).hom ≫ 𝟙 _ ≫ a.1.2 ⊴ₗ 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m.2 ≫ (αₗ a.2 a'.2 m.2).hom =
        (αₗ a.2 a'.2 m.2).hom ≫ 𝟙 _ ≫ a.2 ⊴ₗ 𝟙 _
      simp
  unitality m := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m.1.1 ≫ (λₗ m.1.1).hom = (λₗ m.1.1).hom
      simp
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m.1.2 ≫ (λₗ m.1.2).hom = (λₗ m.1.2).hom
      simp
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m.2 ≫ (λₗ m.2).hom = (λₗ m.2).hom
      simp

/-- The associator of a triple product commutes with right actions. -/
def assocRightLinearOver [MonoidalRightAction A₁ M₁] [MonoidalRightAction A₂ M₂]
    [MonoidalRightAction A₃ M₃] :
    RightLinearOver (prod.associator A₁ A₂ A₃) (prod.associator M₁ M₂ M₃) where
  iso m a := Iso.refl (m.1.1 ⊙ᵣ a.1.1, m.1.2 ⊙ᵣ a.1.2, m.2 ⊙ᵣ a.2)
  naturality_left g a := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right m _ _ f := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity m a a' := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ m.1.1 ⊴ᵣ 𝟙 _ ≫ (αᵣ m.1.1 a.1.1 a'.1.1).hom =
        (αᵣ m.1.1 a.1.1 a'.1.1).hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ a'.1.1
      simp
    · change 𝟙 _ ≫ m.1.2 ⊴ᵣ 𝟙 _ ≫ (αᵣ m.1.2 a.1.2 a'.1.2).hom =
        (αᵣ m.1.2 a.1.2 a'.1.2).hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ a'.1.2
      simp
    · change 𝟙 _ ≫ m.2 ⊴ᵣ 𝟙 _ ≫ (αᵣ m.2 a.2 a'.2).hom =
        (αᵣ m.2 a.2 a'.2).hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ a'.2
      simp
  unitality m := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ m.1.1 ⊴ᵣ 𝟙 _ ≫ (ρᵣ m.1.1).hom = (ρᵣ m.1.1).hom
      simp
    · change 𝟙 _ ≫ m.1.2 ⊴ᵣ 𝟙 _ ≫ (ρᵣ m.1.2).hom = (ρᵣ m.1.2).hom
      simp
    · change 𝟙 _ ≫ m.2 ⊴ᵣ 𝟙 _ ≫ (ρᵣ m.2).hom = (ρᵣ m.2).hom
      simp

end Assoc

section NatIso

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]
  [MonoidalRightAction X Y] [MonoidalRightAction W M] {U : X ⥤ W} [U.Monoidal] {G G' : Y ⥤ M}

/-- A functor isomorphic to one that commutes with right actions commutes with them. -/
def rightOfNatIso (g : RightLinearOver U G) (ι : G' ≅ G) : RightLinearOver U G' where
  iso y x := ι.app (y ⊙ᵣ x) ≪≫ g.iso y x ≪≫
    { hom := ι.inv.app y ⊵ᵣ U.obj x
      inv := ι.hom.app y ⊵ᵣ U.obj x
      hom_inv_id := by
        rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id_app,
          MonoidalRightAction.id_actionHomLeft]
      inv_hom_id := by
        rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_app,
          MonoidalRightAction.id_actionHomLeft] }
  naturality_left h x := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [ι.hom.naturality_assoc, reassoc_of% (g.naturality_left h x),
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      ι.inv.naturality]
  naturality_right y _ _ f := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [ι.hom.naturality_assoc, reassoc_of% (g.naturality_right y f),
      MonoidalRightAction.action_exchange]
  associativity y x x' := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← MonoidalRightAction.action_exchange_assoc, rightActionAssoc_naturality₃,
      reassoc_of% (g.associativity y x x'), ι.hom.naturality_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc (ι.inv.app (y ⊙ᵣ x)),
      Iso.inv_hom_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  unitality y := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [← MonoidalRightAction.action_exchange_assoc, rightActionUnit_naturality,
      reassoc_of% (g.unitality y), ← ι.hom.naturality_assoc, Iso.hom_inv_id_app,
      Category.comp_id]

end NatIso

section Bilinear

universe u v

variable {A₁ A₂ A₃ B₁ B₂ B₃ A A' B B' M₁ M₂ M₃ Y Y' : Type u}
  [Category.{v} A₁] [MonoidalCategory A₁] [Category.{v} A₂] [MonoidalCategory A₂]
  [Category.{v} A₃] [MonoidalCategory A₃] [Category.{v} B₁] [MonoidalCategory B₁]
  [Category.{v} B₂] [MonoidalCategory B₂] [Category.{v} B₃] [MonoidalCategory B₃]
  [Category.{v} A] [MonoidalCategory A] [Category.{v} A'] [MonoidalCategory A']
  [Category.{v} B] [MonoidalCategory B] [Category.{v} B'] [MonoidalCategory B']
  [Category.{v} M₁] [Category.{v} M₂] [Category.{v} M₃] [Category.{v} Y] [Category.{v} Y']
  [MonoidalLeftAction A₁ M₁] [MonoidalRightAction B₁ M₁] [BimoduleCategory A₁ B₁ M₁]
  [MonoidalLeftAction A₂ M₂] [MonoidalRightAction B₂ M₂] [BimoduleCategory A₂ B₂ M₂]
  [MonoidalLeftAction A₃ M₃] [MonoidalRightAction B₃ M₃] [BimoduleCategory A₃ B₃ M₃]
  [MonoidalLeftAction A Y] [MonoidalRightAction B Y] [BimoduleCategory A B Y]
  [MonoidalLeftAction A' Y'] [MonoidalRightAction B' Y'] [BimoduleCategory A' B' Y']

/-- The two structures of the identity functor are compatible. -/
theorem isBilinearOver_id :
    IsBilinearOver (idLeftLinearOver A₁ M₁) (idRightLinearOver B₁ M₁) := fun a m b => by
  simp [idLeftLinearOver, idRightLinearOver]

/-- The two structures of the associator are compatible. -/
theorem isBilinearOver_assoc :
    IsBilinearOver (assocLeftLinearOver A₁ A₂ A₃ M₁ M₂ M₃)
      (assocRightLinearOver B₁ B₂ B₃ M₁ M₂ M₃) := fun a m b => by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (BimoduleCategory.middleAssocIso a.1.1 m.1.1 b.1.1).hom ≫ 𝟙 _ ≫ a.1.1 ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b.1.1 ≫ (BimoduleCategory.middleAssocIso a.1.1 m.1.1 b.1.1).hom
    simp
  · change (BimoduleCategory.middleAssocIso a.1.2 m.1.2 b.1.2).hom ≫ 𝟙 _ ≫ a.1.2 ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b.1.2 ≫ (BimoduleCategory.middleAssocIso a.1.2 m.1.2 b.1.2).hom
    simp
  · change (BimoduleCategory.middleAssocIso a.2 m.2 b.2).hom ≫ 𝟙 _ ≫ a.2 ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b.2 ≫ (BimoduleCategory.middleAssocIso a.2 m.2 b.2).hom
    simp

/-- The two structures of a product are compatible if they are so on the factors. -/
theorem isBilinearOver_prod {X₁ X₂ X₁' X₂' N₁ N₂ : Type u} [Category.{v} X₁] [MonoidalCategory X₁]
    [Category.{v} X₂] [MonoidalCategory X₂] [Category.{v} X₁'] [MonoidalCategory X₁']
    [Category.{v} X₂'] [MonoidalCategory X₂'] [Category.{v} N₁] [Category.{v} N₂]
    [MonoidalLeftAction X₁ N₁] [MonoidalRightAction X₁' N₁] [BimoduleCategory X₁ X₁' N₁]
    [MonoidalLeftAction X₂ N₂] [MonoidalRightAction X₂' N₂] [BimoduleCategory X₂ X₂' N₂]
    {U₁ : A₁ ⥤ X₁} [U₁.Monoidal] {U₂ : A₂ ⥤ X₂} [U₂.Monoidal] {U₁' : B₁ ⥤ X₁'} [U₁'.Monoidal]
    {U₂' : B₂ ⥤ X₂'} [U₂'.Monoidal] {V₁ : M₁ ⥤ N₁} {V₂ : M₂ ⥤ N₂} {l₁ : LeftLinearOver U₁ V₁}
    {l₂ : LeftLinearOver U₂ V₂} {r₁ : RightLinearOver U₁' V₁} {r₂ : RightLinearOver U₂' V₂}
    (h₁ : IsBilinearOver l₁ r₁) (h₂ : IsBilinearOver l₂ r₂) :
    IsBilinearOver (prodLeftLinearOver l₁ l₂) (prodRightLinearOver r₁ r₂) := fun a m b =>
  Prod.ext (h₁ a.1 m.1 b.1) (h₂ a.2 m.2 b.2)

/-- The two structures stay compatible when they are carried along a natural isomorphism. -/
theorem isBilinearOver_ofNatIso {U : A ⥤ A'} [U.Monoidal] {U' : B ⥤ B'} [U'.Monoidal]
    {V V' : Y ⥤ Y'} {l : LeftLinearOver U V} {r : RightLinearOver U' V} (h : IsBilinearOver l r)
    (ι : V' ≅ V) : IsBilinearOver (l.ofNatIso ι) (rightOfNatIso r ι) := fun a y b => by
  have key : (U.obj a ⊴ₗ ι.inv.app y) ⊵ᵣ U'.obj b ≫
      (BimoduleCategory.middleAssocIso (U.obj a) (V'.obj y) (U'.obj b)).hom =
        (BimoduleCategory.middleAssocIso (U.obj a) (V.obj y) (U'.obj b)).hom ≫
          U.obj a ⊴ₗ (ι.inv.app y ⊵ᵣ U'.obj b) := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (U.obj a)) (ι.inv.app y)
      (𝟙 (U'.obj b))
  simp only [LeftLinearOver.ofNatIso, rightOfNatIso, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [ι.hom.naturality_assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id_app_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.inv_hom_id_app_assoc,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft_assoc, key,
    reassoc_of% (h a y b)]

end Bilinear

end Published3.Links.TensDuals

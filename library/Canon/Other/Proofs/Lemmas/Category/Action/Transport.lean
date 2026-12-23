import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Transport of actions along a dense functor

Let `Φ : T ⥤ P` be a functor and `S` a class of endofunctors of `P`, closed under composition,
such that transformations between two of them are the same as transformations between their
restrictions along `Φ`. An action of a monoidal category on `T` whose translations extend along
`Φ` to functors in `S` then gives an action on `P`, and two commuting actions give commuting
actions.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {T : Type u₁} [Category.{v₁} T] {P : Type u₂} [Category.{v₂} P]

private theorem map_map_inv_hom_id_assoc {Q : Type u₄} [Category.{v₄} Q] {X Y : T} (F : T ⥤ P)
    (G : P ⥤ Q) (e : X ≅ Y) {Z : Q} (g : G.obj (F.obj Y) ⟶ Z) :
    G.map (F.map e.inv) ≫ G.map (F.map e.hom) ≫ g = g := by
  rw [← G.map_comp_assoc, ← F.map_comp, e.inv_hom_id, F.map_id, G.map_id, Category.id_comp]

/-- Transformations between endofunctors in `S` are transformations between their restrictions
along `Φ`, and `S` is closed under composition. -/
structure RestrictsUniquely (Φ : T ⥤ P) (S : ObjectProperty (P ⥤ P)) : Prop where
  /-- The identity is in the class. -/
  id_mem : S (𝟭 P)
  /-- The class is closed under composition. -/
  comp_mem {F G : P ⥤ P} : S F → S G → S (F ⋙ G)
  /-- Restriction along `Φ` is bijective on transformations. -/
  bijective {F G : P ⥤ P} : S F → S G →
    Function.Bijective fun η : F ⟶ G ↦ Functor.whiskerLeft Φ η

namespace RestrictsUniquely

variable {Φ : T ⥤ P} {S : ObjectProperty (P ⥤ P)} (h : RestrictsUniquely Φ S) {F G : P ⥤ P}

/-- The transformation with given components on the image of `Φ`. -/
noncomputable def lift (hF : S F) (hG : S G) (t : ∀ y, F.obj (Φ.obj y) ⟶ G.obj (Φ.obj y))
    (ht : ∀ ⦃y z : T⦄ (f : y ⟶ z), F.map (Φ.map f) ≫ t z = t y ≫ G.map (Φ.map f)) : F ⟶ G :=
  (Equiv.ofBijective _ (h.bijective hF hG)).symm { app := t, naturality := fun _ _ f ↦ ht f }

@[simp]
theorem lift_app (hF : S F) (hG : S G) (t : ∀ y, F.obj (Φ.obj y) ⟶ G.obj (Φ.obj y))
    (ht : ∀ ⦃y z : T⦄ (f : y ⟶ z), F.map (Φ.map f) ≫ t z = t y ≫ G.map (Φ.map f)) (y : T) :
    (h.lift hF hG t ht).app (Φ.obj y) = t y :=
  congr_app ((Equiv.ofBijective _ (h.bijective hF hG)).apply_symm_apply
    { app := t, naturality := fun _ _ f ↦ ht f }) y

include h in
theorem ext (hF : S F) (hG : S G) {η θ : F ⟶ G}
    (e : ∀ y, η.app (Φ.obj y) = θ.app (Φ.obj y)) : η = θ :=
  (h.bijective hF hG).1 (NatTrans.ext (funext e))

/-- The isomorphism with given components on the image of `Φ`. -/
noncomputable def liftIso (hF : S F) (hG : S G) (e : ∀ y, F.obj (Φ.obj y) ≅ G.obj (Φ.obj y))
    (he : ∀ ⦃y z : T⦄ (f : y ⟶ z),
      F.map (Φ.map f) ≫ (e z).hom = (e y).hom ≫ G.map (Φ.map f)) : F ≅ G where
  hom := h.lift hF hG (fun y ↦ (e y).hom) he
  inv := h.lift hG hF (fun y ↦ (e y).inv) fun y z f ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← he f, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  hom_inv_id := h.ext hF hF fun y ↦ by simp
  inv_hom_id := h.ext hG hG fun y ↦ by simp

@[simp]
theorem liftIso_hom_app (hF : S F) (hG : S G) (e : ∀ y, F.obj (Φ.obj y) ≅ G.obj (Φ.obj y))
    (he : ∀ ⦃y z : T⦄ (f : y ⟶ z),
      F.map (Φ.map f) ≫ (e z).hom = (e y).hom ≫ G.map (Φ.map f)) (y : T) :
    (h.liftIso hF hG e he).hom.app (Φ.obj y) = (e y).hom :=
  h.lift_app hF hG (fun y ↦ (e y).hom) he y

@[simp]
theorem liftIso_inv_app (hF : S F) (hG : S G) (e : ∀ y, F.obj (Φ.obj y) ≅ G.obj (Φ.obj y))
    (he : ∀ ⦃y z : T⦄ (f : y ⟶ z),
      F.map (Φ.map f) ≫ (e z).hom = (e y).hom ≫ G.map (Φ.map f)) (y : T) :
    (h.liftIso hF hG e he).inv.app (Φ.obj y) = (e y).inv :=
  h.lift_app hG hF (fun y ↦ (e y).inv) (fun y z f ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← he f, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]) y

end RestrictsUniquely

variable (Φ : T ⥤ P) (S : ObjectProperty (P ⥤ P))
  (A : Type u₃) [Category.{v₃} A] [MonoidalCategory A] [MonoidalLeftAction A T]

/-- Endofunctors in `S` that extend the translations of an action on `T`. -/
structure ActionExtension where
  /-- The extended translation. -/
  functor : A → P ⥤ P
  /-- It lies in the class. -/
  mem (a : A) : S (functor a)
  /-- It extends the translation. -/
  iso (a : A) (y : T) : (functor a).obj (Φ.obj y) ≅ Φ.obj (a ⊙ₗ y)
  /-- It does so naturally. -/
  iso_naturality (a : A) {y z : T} (f : y ⟶ z) :
    (functor a).map (Φ.map f) ≫ (iso a z).hom = (iso a y).hom ≫ Φ.map (a ⊴ₗ f)

namespace ActionExtension

variable {Φ S A} (L : ActionExtension Φ S A)

attribute [reassoc (attr := simp)] iso_naturality

@[reassoc]
theorem inv_naturality (a : A) {y z : T} (f : y ⟶ z) :
    (L.iso a y).inv ≫ (L.functor a).map (Φ.map f) = Φ.map (a ⊴ₗ f) ≫ (L.iso a z).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, L.iso_naturality, Iso.inv_hom_id_assoc]

variable (h : RestrictsUniquely Φ S)

/-- A morphism of `A` as a transformation of the extended translations. -/
noncomputable def actMap {a a' : A} (φ : a ⟶ a') : L.functor a ⟶ L.functor a' :=
  h.lift (L.mem a) (L.mem a') (fun y ↦ (L.iso a y).hom ≫ Φ.map (φ ⊵ₗ y) ≫ (L.iso a' y).inv)
    fun y z f ↦ by
      simp only [Category.assoc, L.inv_naturality, L.iso_naturality_assoc, ← Φ.map_comp_assoc,
        MonoidalLeftAction.action_exchange]

@[simp]
theorem actMap_app {a a' : A} (φ : a ⟶ a') (y : T) :
    (L.actMap h φ).app (Φ.obj y) = (L.iso a y).hom ≫ Φ.map (φ ⊵ₗ y) ≫ (L.iso a' y).inv :=
  by simp [actMap]

/-- The extended translation by a tensor product. -/
noncomputable def actAssoc (a b : A) : L.functor (a ⊗ b) ≅ L.functor b ⋙ L.functor a :=
  h.liftIso (L.mem _) (h.comp_mem (L.mem b) (L.mem a))
    (fun y ↦ L.iso (a ⊗ b) y ≪≫ Φ.mapIso (αₗ a b y) ≪≫ (L.iso a (b ⊙ₗ y)).symm ≪≫
      (L.functor a).mapIso (L.iso b y).symm)
    fun y z f ↦ by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map,
        Category.assoc, L.iso_naturality_assoc]
      rw [← Φ.map_comp_assoc, MonoidalLeftAction.tensor_actionHomRight, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Φ.map_comp, Category.assoc,
        ← L.inv_naturality_assoc, ← (L.functor a).map_comp, ← (L.functor a).map_comp,
        L.inv_naturality]

@[simp]
theorem actAssoc_hom_app (a b : A) (y : T) :
    (L.actAssoc h a b).hom.app (Φ.obj y) = (L.iso (a ⊗ b) y).hom ≫
      Φ.map (αₗ a b y).hom ≫ (L.iso a (b ⊙ₗ y)).inv ≫ (L.functor a).map (L.iso b y).inv := by
  simp [actAssoc]

@[simp]
theorem actAssoc_inv_app (a b : A) (y : T) :
    (L.actAssoc h a b).inv.app (Φ.obj y) = (L.functor a).map (L.iso b y).hom ≫
      (L.iso a (b ⊙ₗ y)).hom ≫ Φ.map (αₗ a b y).inv ≫ (L.iso (a ⊗ b) y).inv := by
  simp [actAssoc]

theorem actMap_app_comp {a a' : A} (φ : a ⟶ a') (y : T) :
    (L.actMap h φ).app (Φ.obj y) ≫ (L.iso a' y).hom = (L.iso a y).hom ≫ Φ.map (φ ⊵ₗ y) := by
  simp

theorem actAssoc_hom_app_comp (a b : A) (y : T) :
    (L.actAssoc h a b).hom.app (Φ.obj y) ≫ (L.functor a).map (L.iso b y).hom ≫
        (L.iso a (b ⊙ₗ y)).hom = (L.iso (a ⊗ b) y).hom ≫ Φ.map (αₗ a b y).hom := by
  simp

/-- The extended translation by the unit. -/
noncomputable def actUnit : L.functor (𝟙_ A) ≅ 𝟭 P :=
  h.liftIso (L.mem _) h.id_mem (fun y ↦ L.iso (𝟙_ A) y ≪≫ Φ.mapIso (λₗ y))
    fun y z f ↦ by
      simp [← Functor.map_comp]

@[simp]
theorem actUnit_hom_app (y : T) :
    (L.actUnit h).hom.app (Φ.obj y) = (L.iso (𝟙_ A) y).hom ≫ Φ.map (λₗ y).hom := by
  simp [actUnit]

theorem actMap_id (a : A) : L.actMap h (𝟙 a) = 𝟙 (L.functor a) :=
  h.ext (L.mem a) (L.mem a) fun y ↦ by simp

theorem actMap_comp {a b c : A} (φ : a ⟶ b) (ψ : b ⟶ c) :
    L.actMap h (φ ≫ ψ) = L.actMap h φ ≫ L.actMap h ψ :=
  h.ext (L.mem a) (L.mem c) fun y ↦ by simp [MonoidalLeftAction.comp_actionHomLeft]

theorem actMap_whiskerLeft (a : A) {b b' : A} (φ : b ⟶ b') :
    L.actMap h (a ◁ φ) = (L.actAssoc h a b).hom ≫
      Functor.whiskerRight (L.actMap h φ) (L.functor a) ≫ (L.actAssoc h a b').inv :=
  h.ext (L.mem _) (L.mem _) fun y ↦ by
    simp [MonoidalLeftAction.whiskerLeft_actionHomLeft]

theorem actMap_whiskerRight {a a' : A} (φ : a ⟶ a') (b : A) :
    L.actMap h (φ ▷ b) = (L.actAssoc h a b).hom ≫
      Functor.whiskerLeft (L.functor b) (L.actMap h φ) ≫ (L.actAssoc h a' b).inv :=
  h.ext (L.mem _) (L.mem _) fun y ↦ by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, actAssoc_hom_app, actAssoc_inv_app,
      Category.assoc, Functor.comp_obj]
    rw [← (L.actMap h φ).naturality_assoc]
    simp

/-- The transported left action. -/
@[instance_reducible]
noncomputable def toAction : MonoidalLeftAction A P where
  actionObj a Z := (L.functor a).obj Z
  actionHomLeft φ Z := (L.actMap h φ).app Z
  actionHomRight a _ _ f := (L.functor a).map f
  actionHom {a a' Z Z'} φ f := (L.actMap h φ).app Z ≫ (L.functor a').map f
  actionAssocIso a b Z := (L.actAssoc h a b).app Z
  actionUnitIso Z := (L.actUnit h).app Z
  actionHom_def _ _ := rfl
  actionHomRight_id a Z := (L.functor a).map_id Z
  id_actionHomLeft a Z := congr_app (L.actMap_id h a) Z
  actionHom_comp φ ψ f g := by
    simp [L.actMap_comp h]
  actionAssocIso_hom_naturality {a a' b b' Z Z'} φ ψ f := by
    simp only [Iso.app_hom, L.actMap_comp h, MonoidalCategory.tensorHom_def,
      L.actMap_whiskerRight h, L.actMap_whiskerLeft h]
    simp
  actionUnitIso_hom_naturality f := ((L.actUnit h).hom.naturality f).symm
  whiskerLeft_actionHomLeft a _ _ φ Z := congr_app (L.actMap_whiskerLeft h a φ) Z
  whiskerRight_actionHomLeft b φ Z := congr_app (L.actMap_whiskerRight h φ b) Z
  associator_actionHom a b c Z := by
    have e : L.actMap h (α_ a b c).hom ≫ (L.actAssoc h a (b ⊗ c)).hom ≫
        Functor.whiskerRight (L.actAssoc h b c).hom (L.functor a) =
        (L.actAssoc h (a ⊗ b) c).hom ≫
          Functor.whiskerLeft (L.functor c) (L.actAssoc h a b).hom :=
      h.ext (L.mem _) (h.comp_mem (h.comp_mem (L.mem c) (L.mem b)) (L.mem a)) fun y ↦ by
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          actAssoc_hom_app, Functor.comp_obj, Category.assoc]
        rw [(L.actAssoc h a b).hom.naturality]
        simp [L.inv_naturality_assoc]
        simp only [← Category.assoc, ← Φ.map_comp]
        rw [Category.assoc ((α_ a b c).hom ⊵ₗ y), MonoidalLeftAction.associator_actionHom]
    exact congr_app e Z
  leftUnitor_actionHom a Z := by
    have e : L.actMap h (λ_ a).hom = (L.actAssoc h (𝟙_ A) a).hom ≫
        Functor.whiskerLeft (L.functor a) (L.actUnit h).hom :=
      h.ext (L.mem _) (L.mem _) fun y ↦ by
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, actAssoc_hom_app,
          Functor.comp_obj, Category.assoc, (L.actUnit h).hom.naturality]
        simp
    exact congr_app e Z
  rightUnitor_actionHom a Z := by
    have e : L.actMap h (ρ_ a).hom = (L.actAssoc h a (𝟙_ A)).hom ≫
        Functor.whiskerRight (L.actUnit h).hom (L.functor a) :=
      h.ext (L.mem _) (L.mem _) fun y ↦ by
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, actAssoc_hom_app, actUnit_hom_app,
          Functor.comp_obj, Category.assoc, Functor.map_comp]
        simp [L.inv_naturality]
    exact congr_app e Z

section Commute

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [MonoidalLeftAction B T]
  (R : ActionExtension Φ S B) (μ : ∀ (a : A) (b : B) (y : T), b ⊙ₗ a ⊙ₗ y ≅ a ⊙ₗ b ⊙ₗ y)
  (hμ : ∀ (a : A) (b : B) ⦃y z : T⦄ (f : y ⟶ z),
    b ⊴ₗ a ⊴ₗ f ≫ (μ a b z).hom = (μ a b y).hom ≫ a ⊴ₗ b ⊴ₗ f)

/-- The isomorphism by which the extensions of two commuting actions commute. -/
noncomputable def commIso (a : A) (b : B) :
    L.functor a ⋙ R.functor b ≅ R.functor b ⋙ L.functor a :=
  h.liftIso (h.comp_mem (L.mem a) (R.mem b)) (h.comp_mem (R.mem b) (L.mem a))
    (fun y ↦ (R.functor b).mapIso (L.iso a y) ≪≫ R.iso b (a ⊙ₗ y) ≪≫ Φ.mapIso (μ a b y) ≪≫
      (L.iso a (b ⊙ₗ y)).symm ≪≫ (L.functor a).mapIso (R.iso b y).symm)
    fun y z f ↦ by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map,
        Category.assoc]
      rw [← (R.functor b).map_comp_assoc, L.iso_naturality, (R.functor b).map_comp,
        Category.assoc, R.iso_naturality_assoc, ← Φ.map_comp_assoc, hμ, Φ.map_comp,
        Category.assoc, ← L.inv_naturality_assoc, ← (L.functor a).map_comp,
        ← (L.functor a).map_comp, R.inv_naturality]

@[simp]
theorem commIso_hom_app (a : A) (b : B) (y : T) :
    (L.commIso h R μ hμ a b).hom.app (Φ.obj y) = (R.functor b).map (L.iso a y).hom ≫
      (R.iso b (a ⊙ₗ y)).hom ≫ Φ.map (μ a b y).hom ≫ (L.iso a (b ⊙ₗ y)).inv ≫
        (L.functor a).map (R.iso b y).inv := by
  simp [commIso]

theorem commIso_hom_app_comp (a : A) (b : B) (y : T) :
    (L.commIso h R μ hμ a b).hom.app (Φ.obj y) ≫ (L.functor a).map (R.iso b y).hom ≫
        (L.iso a (b ⊙ₗ y)).hom =
      (R.functor b).map (L.iso a y).hom ≫ (R.iso b (a ⊙ₗ y)).hom ≫ Φ.map (μ a b y).hom := by
  simp

theorem commIso_naturality_left {a a' : A} (φ : a ⟶ a') (b : B)
    (e : ∀ y : T, b ⊴ₗ (φ ⊵ₗ y) ≫ (μ a' b y).hom = (μ a b y).hom ≫ φ ⊵ₗ (b ⊙ₗ y)) (Z : P) :
    (R.functor b).map ((L.actMap h φ).app Z) ≫ (L.commIso h R μ hμ a' b).hom.app Z =
      (L.commIso h R μ hμ a b).hom.app Z ≫ (L.actMap h φ).app ((R.functor b).obj Z) := by
  have e' : Functor.whiskerRight (L.actMap h φ) (R.functor b) ≫
      (L.commIso h R μ hμ a' b).hom = (L.commIso h R μ hμ a b).hom ≫
        Functor.whiskerLeft (R.functor b) (L.actMap h φ) :=
    h.ext (h.comp_mem (L.mem a) (R.mem b)) (h.comp_mem (R.mem b) (L.mem a')) fun y ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, commIso_hom_app, Category.assoc]
      rw [(L.actMap h φ).naturality]
      simp
      rw [← Φ.map_comp_assoc, e y, Φ.map_comp, Category.assoc]
  exact congr_app e' Z

theorem commIso_naturality_right (a : A) {b b' : B} (ψ : b ⟶ b')
    (e : ∀ y : T, ψ ⊵ₗ (a ⊙ₗ y) ≫ (μ a b' y).hom = (μ a b y).hom ≫ a ⊴ₗ (ψ ⊵ₗ y)) (Z : P) :
    (R.actMap h ψ).app ((L.functor a).obj Z) ≫ (L.commIso h R μ hμ a b').hom.app Z =
      (L.commIso h R μ hμ a b).hom.app Z ≫ (L.functor a).map ((R.actMap h ψ).app Z) := by
  have e' : Functor.whiskerLeft (L.functor a) (R.actMap h ψ) ≫
      (L.commIso h R μ hμ a b').hom = (L.commIso h R μ hμ a b).hom ≫
        Functor.whiskerRight (R.actMap h ψ) (L.functor a) :=
    h.ext (h.comp_mem (L.mem a) (R.mem b)) (h.comp_mem (R.mem b') (L.mem a)) fun y ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, commIso_hom_app, Category.assoc]
      rw [← (R.actMap h ψ).naturality_assoc]
      simp [L.inv_naturality_assoc]
      simp only [← Category.assoc, ← Φ.map_comp, e y]
  exact congr_app e' Z

theorem commIso_pentagon_left (a a' : A) (b : B)
    (e : ∀ y : T, (μ (a ⊗ a') b y).hom ≫ (αₗ a a' (b ⊙ₗ y)).hom =
      b ⊴ₗ (αₗ a a' y).hom ≫ (μ a b (a' ⊙ₗ y)).hom ≫ a ⊴ₗ (μ a' b y).hom) (Z : P) :
    (L.commIso h R μ hμ (a ⊗ a') b).hom.app Z ≫
        (L.actAssoc h a a').hom.app ((R.functor b).obj Z) =
      (R.functor b).map ((L.actAssoc h a a').hom.app Z) ≫
        (L.commIso h R μ hμ a b).hom.app ((L.functor a').obj Z) ≫
          (L.functor a).map ((L.commIso h R μ hμ a' b).hom.app Z) := by
  have e' : (L.commIso h R μ hμ (a ⊗ a') b).hom ≫
      Functor.whiskerLeft (R.functor b) (L.actAssoc h a a').hom =
      Functor.whiskerRight (L.actAssoc h a a').hom (R.functor b) ≫
        Functor.whiskerLeft (L.functor a') (L.commIso h R μ hμ a b).hom ≫
          Functor.whiskerRight (L.commIso h R μ hμ a' b).hom (L.functor a) :=
    h.ext (h.comp_mem (L.mem _) (R.mem b))
      (h.comp_mem (R.mem b) (h.comp_mem (L.mem a') (L.mem a))) fun y ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, commIso_hom_app, actAssoc_hom_app, Category.assoc, Functor.map_comp]
      rw [(L.actAssoc h a a').hom.naturality]
      erw [(L.commIso h R μ hμ a b).hom.naturality_assoc]
      simp only [Functor.comp_map]
      simp [L.inv_naturality_assoc, map_map_inv_hom_id_assoc]
      simp only [← Category.assoc, ← Φ.map_comp, e y]
  exact congr_app e' Z

theorem commIso_pentagon_right (a : A) (b b' : B)
    (e : ∀ y : T, (μ a (b ⊗ b') y).hom ≫ a ⊴ₗ (αₗ b b' y).hom =
      (αₗ b b' (a ⊙ₗ y)).hom ≫ b ⊴ₗ (μ a b' y).hom ≫ (μ a b (b' ⊙ₗ y)).hom) (Z : P) :
    (L.commIso h R μ hμ a (b ⊗ b')).hom.app Z ≫
        (L.functor a).map ((R.actAssoc h b b').hom.app Z) =
      (R.actAssoc h b b').hom.app ((L.functor a).obj Z) ≫
        (R.functor b).map ((L.commIso h R μ hμ a b').hom.app Z) ≫
          (L.commIso h R μ hμ a b).hom.app ((R.functor b').obj Z) := by
  have e' : (L.commIso h R μ hμ a (b ⊗ b')).hom ≫
      Functor.whiskerRight (R.actAssoc h b b').hom (L.functor a) =
      Functor.whiskerLeft (L.functor a) (R.actAssoc h b b').hom ≫
        Functor.whiskerRight (L.commIso h R μ hμ a b').hom (R.functor b) ≫
          Functor.whiskerLeft (R.functor b') (L.commIso h R μ hμ a b).hom :=
    h.ext (h.comp_mem (L.mem a) (R.mem _))
      (h.comp_mem (h.comp_mem (R.mem b') (R.mem b)) (L.mem a)) fun y ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, commIso_hom_app, actAssoc_hom_app, Category.assoc, Functor.map_comp]
      erw [← (R.actAssoc h b b').hom.naturality_assoc, (L.commIso h R μ hμ a b).hom.naturality]
      simp [L.inv_naturality_assoc]
      simp only [← Category.assoc, ← Φ.map_comp, e y]
  exact congr_app e' Z

theorem commIso_triangle_left (b : B)
    (e : ∀ y : T, (μ (𝟙_ A) b y).hom ≫ (λₗ (b ⊙ₗ y)).hom = b ⊴ₗ (λₗ y).hom) (Z : P) :
    (L.commIso h R μ hμ (𝟙_ A) b).hom.app Z ≫ (L.actUnit h).hom.app ((R.functor b).obj Z) =
      (R.functor b).map ((L.actUnit h).hom.app Z) := by
  have e' : (L.commIso h R μ hμ (𝟙_ A) b).hom ≫
      Functor.whiskerLeft (R.functor b) (L.actUnit h).hom =
      Functor.whiskerRight (L.actUnit h).hom (R.functor b) :=
    h.ext (h.comp_mem (L.mem _) (R.mem b)) (h.comp_mem (R.mem b) h.id_mem) fun y ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, commIso_hom_app, actUnit_hom_app, Category.assoc, Functor.map_comp]
      rw [(L.actUnit h).hom.naturality]
      simp
      rw [← Φ.map_comp_assoc, e y, ← R.inv_naturality]
      simp
  exact congr_app e' Z

theorem commIso_triangle_right (a : A)
    (e : ∀ y : T, (μ a (𝟙_ B) y).hom ≫ a ⊴ₗ (λₗ y).hom = (λₗ (a ⊙ₗ y)).hom) (Z : P) :
    (L.commIso h R μ hμ a (𝟙_ B)).hom.app Z ≫ (L.functor a).map ((R.actUnit h).hom.app Z) =
      (R.actUnit h).hom.app ((L.functor a).obj Z) := by
  have e' : (L.commIso h R μ hμ a (𝟙_ B)).hom ≫
      Functor.whiskerRight (R.actUnit h).hom (L.functor a) =
      Functor.whiskerLeft (L.functor a) (R.actUnit h).hom :=
    h.ext (h.comp_mem (L.mem a) (R.mem _)) (h.comp_mem (L.mem a) h.id_mem) fun y ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj, commIso_hom_app, actUnit_hom_app, Category.assoc, Functor.map_comp]
      rw [← cancel_epi ((R.functor (𝟙_ B)).map (L.iso a y).inv)]
      erw [(R.actUnit h).hom.naturality]
      simp [L.inv_naturality]
      rw [← Φ.map_comp_assoc, e y]
  exact congr_app e' Z

end Commute

end ActionExtension

end Canon

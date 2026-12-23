import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Splitting
import Canon.Lemmas.TensorCat.Suspension.ModDirectSums

/-!
# Separable monads on finite semisimple module categories split

Let `T` be a separable monad on a finite semisimple module category in the bicategory of module
categories. Since its unit and multiplication are module transformations, the category acts on
the algebras of `T`; these form a finite semisimple category, as for a monad on a category
without action, and the free and forgetful functors are module functors which split `T`.

* `CategoryTheory.SemisimpleModuleCat.separableMonadsSplit`: the result.
-/

universe v u w v₁ u₁

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Bicategory
open CategoryTheory.Semisimple
open scoped MonoidalRightAction

attribute [local instance] TensorCat.MonadAlgebra.linear

namespace CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The underlying category of a module category over an algebraically closed field is finite
semisimple. -/
theorem isFiniteSemisimpleCategory_carrier [IsAlgClosed k] (M : SemisimpleModuleCat.{v, u} k A) :
    IsFiniteSemisimpleCategory M.carrier k := by
  have := hasFiniteBiproducts_carrier M
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := M.carrier)
  obtain ⟨n, S, hS⟩ := exists_simple_family M
  exact isFiniteSemisimpleCategory_of_regular k
    (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f)
    TensorCat.IsLocallyFinite.finite_hom S hS

variable [IsAlgClosed k] {M : SemisimpleModuleCat.{v, u} k A} (p : M ⟶ M) [MonObj p]

/-- The underlying category of a module category, as a finite semisimple category. -/
abbrev underlying (M : SemisimpleModuleCat.{v, u} k A) : FinSemisimpleLinCat.{w, v, u} k where
  carrier := M.carrier
  homFinite := ⟨TensorCat.IsLocallyFinite.finite_hom⟩
  finiteSemisimple := isFiniteSemisimpleCategory_carrier M

/-- The underlying functor of a 1-morphism. -/
abbrev underlyingMap : underlying M ⟶ underlying M where
  functor := p.functor
  additive := additive_functor p
  linear := linear_functor p

/-- The underlying monad of a monad of module categories. -/
instance underlyingMonObj : MonObj (underlyingMap p) where
  one := (monadUnit p).1
  mul := (monadMul p).1
  one_mul := congrArg Subtype.val (MonObj.one_mul p)
  mul_one := congrArg Subtype.val (MonObj.mul_one p)
  mul_assoc := congrArg Subtype.val (MonObj.mul_assoc p)

/-- The monad of the underlying functor of a monad of module categories. -/
abbrev underlyingMonad := FinSemisimpleLinCat.toMonad (underlyingMap p)

open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

omit [IsAlgClosed k] in
/-- The unit commutes with the lineators. -/
theorem unit_app_act (m : M.carrier) (c : A) :
    (monadUnit p).1.app (m ⊙ᵣ c) ≫ δᵣ p.functor m c = (monadUnit p).1.app m ⊵ᵣ c := by
  have h : (monadUnit p).1.app m ⊵ᵣ c ≫ μᵣ p.functor m c =
      μᵣ (𝟭 M.carrier) m c ≫ (monadUnit p).1.app (m ⊙ᵣ c) := (monadUnit p).2 m c
  have h' : (monadUnit p).1.app m ⊵ᵣ c ≫ μᵣ p.functor m c =
      (monadUnit p).1.app (m ⊙ᵣ c) := h.trans (Category.id_comp _)
  rw [← h', Category.assoc, μᵣ_comp_δᵣ, Category.comp_id]

omit [IsAlgClosed k] in
/-- The multiplication commutes with the lineators. -/
theorem mul_app_act (m : M.carrier) (c : A) :
    (monadMul p).1.app (m ⊙ᵣ c) ≫ δᵣ p.functor m c =
      p.functor.map (δᵣ p.functor m c) ≫ δᵣ p.functor (p.functor.obj m) c ≫
        (monadMul p).1.app m ⊵ᵣ c := by
  have h : (monadMul p).1.app m ⊵ᵣ c ≫ μᵣ p.functor m c =
      (μᵣ p.functor (p.functor.obj m) c ≫ p.functor.map (μᵣ p.functor m c)) ≫
        (monadMul p).1.app (m ⊙ᵣ c) := (monadMul p).2 m c
  rw [← cancel_mono (μᵣ p.functor m c)]
  simp only [Category.assoc, δᵣ_comp_μᵣ, Category.comp_id, h]
  rw [δᵣ_comp_μᵣ_assoc, ← p.functor.map_comp_assoc, δᵣ_comp_μᵣ, p.functor.map_id,
    Category.id_comp]

/-- The structure morphism of an algebra. -/
abbrev algMap (X : (underlyingMonad p).Algebra) : p.functor.obj X.A ⟶ X.A := X.a

/-- The unit law of an algebra. -/
theorem unit_algMap (X : (underlyingMonad p).Algebra) : (monadUnit p).1.app X.A ≫ algMap p X = 𝟙
    X.A := X.unit

/-- The associativity law of an algebra. -/
theorem mul_algMap (X : (underlyingMonad p).Algebra) :
    (monadMul p).1.app X.A ≫ algMap p X = p.functor.map (algMap p X) ≫ algMap p X := X.assoc

/-- A morphism of algebras commutes with the structure morphisms. -/
theorem map_algMap {X Y : (underlyingMonad p).Algebra} (f : X ⟶ Y) :
    p.functor.map f.f ≫ algMap p Y = algMap p X ≫ f.f := f.h

/-- An algebra acted on by an object. -/
@[simps]
def algAct (X : (underlyingMonad p).Algebra) (c : A) : (underlyingMonad p).Algebra where
  A := X.A ⊙ᵣ c
  a := δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c
  unit := by
    change (monadUnit p).1.app (X.A ⊙ᵣ c) ≫ δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c = 𝟙 _
    rw [reassoc_of% unit_app_act p X.A c, ← comp_actionHomLeft, unit_algMap]
    exact id_actionHomLeft _ _
  assoc := by
    change (monadMul p).1.app (X.A ⊙ᵣ c) ≫ δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c =
      p.functor.map (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ≫ δᵣ p.functor X.A c ≫
        algMap p X ⊵ᵣ c
    rw [reassoc_of% mul_app_act p X.A c, ← comp_actionHomLeft, p.functor.map_comp,
      Category.assoc, δᵣ_naturality_left_assoc, ← comp_actionHomLeft, mul_algMap]

/-- A morphism of algebras acted on by an object. -/
@[simps]
def algActLeft {X Y : (underlyingMonad p).Algebra} (f : X ⟶ Y) (c : A) : algAct p X c ⟶ algAct p Y
    c where
  f := f.f ⊵ᵣ c
  h := by
    change p.functor.map (f.f ⊵ᵣ c) ≫ δᵣ p.functor Y.A c ≫ algMap p Y ⊵ᵣ c =
      (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ≫ f.f ⊵ᵣ c
    rw [δᵣ_naturality_left_assoc, ← comp_actionHomLeft, Category.assoc, ← comp_actionHomLeft,
      map_algMap]

/-- An algebra acted on by a morphism. -/
@[simps]
def algActRight (X : (underlyingMonad p).Algebra) {c c' : A} (g : c ⟶ c') : algAct p X c ⟶ algAct p
    X c' where
  f := X.A ⊴ᵣ g
  h := by
    change p.functor.map (X.A ⊴ᵣ g) ≫ δᵣ p.functor X.A c' ≫ algMap p X ⊵ᵣ c' =
      (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ≫ X.A ⊴ᵣ g
    rw [δᵣ_naturality_right_assoc, action_exchange, Category.assoc]

/-- The action on the algebras. -/
@[reducible]
def algAction : MonoidalRightAction A (underlyingMonad p).Algebra where
  actionObj X c := algAct p X c
  actionHomLeft f c := algActLeft p f c
  actionHomRight X _ _ g := algActRight p X g
  actionHom {c c' X Y} f g := algActLeft p f c ≫ algActRight p Y g
  actionAssocIso X c c' := Monad.Algebra.isoMk (αᵣ X.A c c') (by
    change p.functor.map (αᵣ X.A c c').hom ≫
        δᵣ p.functor (X.A ⊙ᵣ c) c' ≫ (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ⊵ᵣ c' =
      (δᵣ p.functor X.A (c ⊗ c') ≫ algMap p X ⊵ᵣ (c ⊗ c')) ≫ (αᵣ X.A c c').hom
    simp only [comp_actionHomLeft, actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact (δᵣ_associativity_assoc p.functor X.A c c' _).symm)
  actionUnitIso X := Monad.Algebra.isoMk (ρᵣ X.A) (by
    change p.functor.map (ρᵣ X.A).hom ≫ algMap p X =
      (δᵣ p.functor X.A (𝟙_ A) ≫ algMap p X ⊵ᵣ 𝟙_ A) ≫ (ρᵣ X.A).hom
    rw [Category.assoc, ← actionUnitIso_hom_naturality, ← Category.assoc]
    congr 1
    have h := δᵣ_unitality_inv (C := A) p.functor X.A
    rw [← cancel_epi (p.functor.map (ρᵣ X.A).inv), ← p.functor.map_comp, Iso.inv_hom_id,
      ← Category.assoc, ← h, p.functor.map_id, Iso.inv_hom_id])
  actionHom_def _ _ := rfl
  actionHomRight_id c X := Monad.Algebra.Hom.ext (MonoidalRightAction.actionHomRight_id c X.A)
  id_actionHomLeft c X := Monad.Algebra.Hom.ext (MonoidalRightAction.id_actionHomLeft c X.A)
  actionHom_comp f₁ f₂ g₁ g₂ := Monad.Algebra.Hom.ext (by
    change (f₁.f ≫ f₂.f) ⊵ᵣ _ ≫ _ ⊴ᵣ (g₁ ≫ g₂) =
      (f₁.f ⊵ᵣ _ ≫ _ ⊴ᵣ g₁) ≫ f₂.f ⊵ᵣ _ ≫ _ ⊴ᵣ g₂
    simp only [← MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_comp])
  actionAssocIso_hom_naturality f g h := Monad.Algebra.Hom.ext (by
    change (f.f ⊵ᵣ _ ≫ _ ⊴ᵣ (g ⊗ₘ h)) ≫ (αᵣ _ _ _).hom =
      (αᵣ _ _ _).hom ≫ (f.f ⊵ᵣ _ ≫ _ ⊴ᵣ g) ⊵ᵣ _ ≫ _ ⊴ᵣ h
    simp only [← MonoidalRightAction.actionHom_def,
      MonoidalRightAction.actionAssocIso_hom_naturality])
  actionUnitIso_hom_naturality f := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionUnitIso_hom_naturality f.f)
  actionHomRight_whiskerRight g c X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHomRight_whiskerRight g c X.A)
  whiskerRight_actionHomLeft c _ _ g X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.whiskerRight_actionHomLeft c g X.A)
  actionHom_associator c₁ c₂ c₃ X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ X.A)
  actionHom_leftUnitor c X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHom_leftUnitor c X.A)
  actionHom_rightUnitor c X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHom_rightUnitor c X.A)

attribute [local instance] algAction

/-- The free algebras commute with the actions. -/
@[reducible]
def freeRightLinear : (underlyingMonad p).free.RightLinear A :=
  let e : ∀ (m : M.carrier) (c : A), algAct p ((underlyingMonad p).free.obj m) c ≅ (underlyingMonad
      p).free.obj (m ⊙ᵣ c) :=
    fun m c => Monad.Algebra.isoMk (μᵣIso p.functor m c) (by
      change p.functor.map (μᵣ p.functor m c) ≫ (monadMul p).1.app (m ⊙ᵣ c) =
        (δᵣ p.functor (p.functor.obj m) c ≫ (monadMul p).1.app m ⊵ᵣ c) ≫ μᵣ p.functor m c
      rw [← cancel_mono (δᵣ p.functor m c)]
      simp only [Category.assoc, μᵣ_comp_δᵣ, Category.comp_id, mul_app_act p m c]
      rw [← p.functor.map_comp_assoc, μᵣ_comp_δᵣ, p.functor.map_id, Category.id_comp])
  { μᵣ := fun m c => (e m c).hom
    μᵣ_naturality_right := fun m _ _ g => Monad.Algebra.Hom.ext
      (μᵣ_naturality_right p.functor m g)
    μᵣ_naturality_left := fun f c => Monad.Algebra.Hom.ext (μᵣ_naturality_left p.functor f c)
    μᵣ_associativity := fun m c c' => Monad.Algebra.Hom.ext (μᵣ_associativity p.functor m c c')
    μᵣ_unitality := fun m => Monad.Algebra.Hom.ext (μᵣ_unitality (C := A) p.functor m)
    δᵣ := fun m c => (e m c).inv
    δᵣ_naturality_right := fun m _ _ g => Monad.Algebra.Hom.ext
      (δᵣ_naturality_right p.functor m g)
    δᵣ_naturality_left := fun f c => Monad.Algebra.Hom.ext (δᵣ_naturality_left p.functor f c)
    δᵣ_associativity := fun m c c' => Monad.Algebra.Hom.ext (δᵣ_associativity p.functor m c c')
    δᵣ_unitality_inv := fun m => Monad.Algebra.Hom.ext
      (δᵣ_unitality_inv (C := A) p.functor m)
    μᵣ_comp_δᵣ := fun m c => (e m c).hom_inv_id
    δᵣ_comp_μᵣ := fun m c => (e m c).inv_hom_id }

/-- The forgetful functor commutes with the actions, strictly. -/
@[reducible]
def forgetRightLinear : (underlyingMonad p).forget.RightLinear A where
  μᵣ X c := 𝟙 (X.A ⊙ᵣ c)
  μᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_associativity X c c' := by
    change 𝟙 _ ≫ (αᵣ X.A c c').hom = (αᵣ X.A c c').hom ≫ (𝟙 (X.A ⊙ᵣ c)) ⊵ᵣ c' ≫ 𝟙 _
    simp
  μᵣ_unitality _ := (Category.id_comp _).symm
  δᵣ X c := 𝟙 (X.A ⊙ᵣ c)
  δᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_associativity X c c' := by
    change 𝟙 _ ≫ (αᵣ X.A c c').hom = (αᵣ X.A c c').hom ≫ 𝟙 _ ≫ (𝟙 (X.A ⊙ᵣ c)) ⊵ᵣ c'
    simp
  δᵣ_unitality_inv _ := (Category.comp_id _).symm
  μᵣ_comp_δᵣ _ _ := Category.comp_id _
  δᵣ_comp_μᵣ _ _ := Category.comp_id _

attribute [local instance] freeRightLinear forgetRightLinear

/-- The underlying monad is additive. -/
theorem additive_monad : Functor.Additive (((underlyingMonad p) : Monad M.carrier) : M.carrier ⥤
    M.carrier) :=
  additive_functor p

/-- The underlying monad is linear. -/
theorem linear_monad : Functor.Linear k (((underlyingMonad p) : Monad M.carrier) : M.carrier ⥤
    M.carrier) :=
  linear_functor p

attribute [local instance] additive_monad linear_monad

section Separable

variable {p} (c : p ⟶ p ≫ p)
  (hdom : monadMul p ≫ c = Bicategory.whiskerLeft p c ≫ (Bicategory.associator p p p).inv ≫
    Bicategory.whiskerRight (monadMul p) p)
  (hcod : monadMul p ≫ c = Bicategory.whiskerRight c p ≫ (Bicategory.associator p p p).hom ≫
    Bicategory.whiskerLeft p (monadMul p))
  (hsec : c ≫ monadMul p = 𝟙 p)

/-- The separability 2-morphism of the underlying monad. -/
abbrev underlyingSection : underlyingMap p ⟶ underlyingMap p ≫ underlyingMap p := c.1

/-- The section of the action of an algebra. -/
abbrev section' (X : (underlyingMonad p).Algebra) : X.A ⟶ p.functor.obj X.A :=
  (monadUnit p).1.app X.A ≫ c.1.app X.A ≫ p.functor.map (algMap p X)

/-- The section of the action commutes with the lineators. -/
theorem section'_act (X : (underlyingMonad p).Algebra) (a : A) :
    section' c X ⊵ᵣ a ≫ μᵣ p.functor X.A a = section' c (algAct p X a) := by
  have hc : c.1.app X.A ⊵ᵣ a ≫ μᵣ p.functor (p.functor.obj X.A) a ≫
      p.functor.map (μᵣ p.functor X.A a) = μᵣ p.functor X.A a ≫ c.1.app (X.A ⊙ᵣ a) := c.2 X.A a
  have hc' : c.1.app X.A ⊵ᵣ a ≫ μᵣ p.functor (p.functor.obj X.A) a =
      μᵣ p.functor X.A a ≫ c.1.app (X.A ⊙ᵣ a) ≫ p.functor.map (δᵣ p.functor X.A a) := by
    rw [← Category.assoc (μᵣ p.functor X.A a), ← hc, Category.assoc, Category.assoc,
      ← p.functor.map_comp, μᵣ_comp_δᵣ, p.functor.map_id, Category.comp_id]
  simp only [section', comp_actionHomLeft, Category.assoc]
  rw [μᵣ_naturality_left, reassoc_of% hc', ← p.functor.map_comp, ← unit_app_act p X.A a,
    Category.assoc, δᵣ_comp_μᵣ_assoc]
  rfl

include hdom hcod hsec in
/-- The algebras of a separable monad form a finite abelian semisimple category. -/
theorem isFiniteAbelian_and_isSemisimple_algebra :
    TensorCat.IsFiniteAbelian k (underlyingMonad p).Algebra ∧ TensorCat.IsSemisimple
        (underlyingMonad p).Algebra := by
  have := FinSemisimpleLinCat.isFiniteSemisimpleCategory_algebra (underlyingSection c)
    (congrArg Subtype.val hdom) (congrArg Subtype.val hcod) (congrArg Subtype.val hsec)
  have hreg : ∀ {X Y : (underlyingMonad p).Algebra} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := fun
      f =>
    IsFiniteSemisimpleCategory.exists_regular k f
  have hfin : ∀ X Y : (underlyingMonad p).Algebra, Module.Finite k (X ⟶ Y) :=
    IsFiniteSemisimpleCategory.finiteDimensional_hom
  obtain ⟨I, _, S, -, -, -, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := (underlyingMonad p).Algebra) k
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin S fun X hX => ?_,
    SemisimpleAbelian.isSemisimple_of_regular k hreg fun X => hfin X X⟩
  obtain ⟨d⟩ := hd X
  by_contra! h
  exact hX (d.total.symm.trans
    (Finset.sum_eq_zero fun a _ => by rw [h (d.idx a) (d.ι a), comp_zero]))

/-- The action on the algebras is bilinear. -/
theorem isLinearRightAction_algebra : IsLinearRightAction k A (underlyingMonad p).Algebra where
  add_actionHomLeft f g a :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.add_actionHomLeft (k := k) f.f g.f a)
  smul_actionHomLeft r _ _ f a :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.smul_actionHomLeft r f.f a)
  actionHomRight_add X _ _ f g :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.actionHomRight_add (k := k) X.A f g)
  actionHomRight_smul r X _ _ f :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.actionHomRight_smul r X.A f)

end Separable

variable (k A) in
/-- Separable monads split in the bicategory of finite semisimple module categories. -/
theorem separableMonadsSplit :
    SeparableMonadsSplit (SemisimpleModuleCat.{v, max u v} k A) := by
  intro M p _ hp
  obtain ⟨c, hdom, hcod, hsec⟩ := hp
  have hsemi := isFiniteAbelian_and_isSemisimple_algebra c hdom hcod hsec
  let E : SemisimpleModuleCat.{v, max u v} k A :=
    { carrier := (FinSemisimpleLinCat.toMonad (underlyingMap p)).Algebra
      action := algAction p
      isFiniteAbelian := hsemi.1
      isSemisimple := hsemi.2
      isLinearRightAction := isLinearRightAction_algebra }
  have := TensorCat.MonadAlgebra.forget_linear k (FinSemisimpleLinCat.toMonad (underlyingMap p))
  let l : M ⟶ E :=
    { functor := (FinSemisimpleLinCat.toMonad (underlyingMap p)).free
      rightLinear := freeRightLinear p
      isRightExactLinear :=
        haveI hadd : (FinSemisimpleLinCat.toMonad (underlyingMap p)).free.Additive :=
          ⟨Monad.Algebra.Hom.ext (additive_functor p).map_add⟩
        ⟨hadd, ⟨fun f r => Monad.Algebra.Hom.ext
          ((linear_functor p).map_smul f r)⟩, preservesFiniteColimits_of_additive M E _⟩ }
  let r : E ⟶ M :=
    { functor := (FinSemisimpleLinCat.toMonad (underlyingMap p)).forget
      rightLinear := forgetRightLinear p
      isRightExactLinear := ⟨inferInstance, inferInstance,
        preservesFiniteColimits_of_additive E M _⟩ }
  let unit : 𝟙 M ⟶ l ≫ r :=
    ⟨{ app := fun X => (monadUnit p).1.app X
       naturality := fun _ _ f => (monadUnit p).1.naturality f }, fun m a => by
      change (monadUnit p).1.app m ⊵ᵣ a ≫ 𝟙 _ ≫ μᵣ p.functor m a =
        𝟙 _ ≫ (monadUnit p).1.app (m ⊙ᵣ a)
      rw [Category.id_comp, ← unit_app_act p m a, Category.assoc, δᵣ_comp_μᵣ]
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  let counit : r ≫ l ⟶ 𝟙 E :=
    ⟨{ app := fun X => ⟨X.a, X.assoc.symm⟩
       naturality := fun _ _ f => Monad.Algebra.Hom.ext f.h }, fun X a => Monad.Algebra.Hom.ext (by
      change algMap p X ⊵ᵣ a ≫ 𝟙 _ =
        (μᵣ p.functor X.A a ≫ p.functor.map (𝟙 _)) ≫ δᵣ p.functor X.A a ≫ algMap p X ⊵ᵣ a
      simp)⟩
  let adj : Bicategory.Adjunction l r :=
    { unit := unit
      counit := counit
      left_triangle := by
        rw [FinSemisimpleLinCat.leftZigzag_eq]
        refine hom₂_ext fun X => Monad.Algebra.Hom.ext ?_
        change p.functor.map ((monadUnit p).1.app X) ≫ 𝟙 _ ≫ (monadMul p).1.app X = 𝟙 _ ≫ 𝟙 _
        exact ((congrArg (p.functor.map ((monadUnit p).1.app X) ≫ ·) (Category.id_comp _)).trans
          ((FinSemisimpleLinCat.toMonad (underlyingMap p)).right_unit X)).trans
            (Category.id_comp _).symm
      right_triangle := by
        rw [FinSemisimpleLinCat.rightZigzag_eq]
        refine hom₂_ext fun X => ?_
        change (monadUnit p).1.app X.A ≫ 𝟙 _ ≫ algMap p X = 𝟙 _ ≫ 𝟙 _
        exact (congrArg ((monadUnit p).1.app X.A ≫ ·) (Category.id_comp _)).trans
          ((unit_algMap p X).trans (Category.id_comp _).symm) }
  let S : MonadSplitting p l r :=
    { adj := adj
      ψ := RightModuleFunctor.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) fun m a => by
          change 𝟙 _ ⊵ᵣ a ≫ μᵣ p.functor m a = (𝟙 _ ≫ μᵣ p.functor m a) ≫ 𝟙 _
          simp
      unit_ψ := hom₂_ext fun X => Category.comp_id _
      mul_ψ := hom₂_ext fun X => by
        change 𝟙 _ ≫ 𝟙 _ ≫ (monadMul p).1.app X ≫ 𝟙 _ ≫ 𝟙 _ =
          p.functor.map (𝟙 _) ≫ 𝟙 _ ≫ (monadMul p).1.app X
        rw [p.functor.map_id]
        exact congrArg (fun t => 𝟙 _ ≫ 𝟙 _ ≫ t)
          ((congrArg ((monadMul p).1.app X ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)) }
  have hd := congrArg Subtype.val hdom
  have hc := congrArg Subtype.val hcod
  let s : 𝟙 E ⟶ r ≫ l :=
    ⟨{ app := fun X => ⟨section' c X,
         FinSemisimpleLinCat.algebraSection_isHom (underlyingSection c) hd hc X⟩
       naturality := fun _ _ f => Monad.Algebra.Hom.ext
         (FinSemisimpleLinCat.algebraSection_natural (underlyingSection c) f) },
      fun X a => Monad.Algebra.Hom.ext (by
        change section' c X ⊵ᵣ a ≫ μᵣ p.functor X.A a ≫ p.functor.map (𝟙 _) =
          𝟙 _ ≫ section' c (algAct p X a)
        rw [← section'_act, p.functor.map_id, Category.comp_id]
        exact (Category.id_comp _).symm)⟩
  exact ⟨E, l, r, S, IsSplitEpi.mk' ⟨s, hom₂_ext fun X => Monad.Algebra.Hom.ext
    (FinSemisimpleLinCat.algebraSection_action (underlyingSection c)
      (congrArg Subtype.val hsec) X)⟩⟩

end CategoryTheory.SemisimpleModuleCat

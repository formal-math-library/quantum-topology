/-
Identities for the isomorphism that a module functor makes from two exchanges of a left action with
a right action, after Brochier, Jordan and Snyder, On dualizability of braided tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.TensorCat.BimoduleBalanced

/-!
# Exchanging two actions along a module functor

Let `M` be a `C`–`D`-bimodule category and `N` a `C`–`E`-bimodule category, and let
`x m : a ⊙ₗ m ≅ m ⊙ᵣ d` and `y n : a ⊙ₗ n ≅ n ⊙ᵣ e` exchange the left action of an object `a` with
the right actions of objects `d` and `e`.  A `C`-module functor `F` from `M` to `N` turns them into
isomorphisms `F (m ⊙ᵣ d) ≅ F (a ⊙ₗ m) ≅ a ⊙ₗ F m ≅ F m ⊙ᵣ e`.

* `Published5.exchangeApp x y F m`: the isomorphism `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ e`.
* `Published5.exchangeApp_naturality`, `Published5.exchangeApp_naturality_transformation`: it is
  natural in `m`, and in `F` and the three objects.
* `Published5.exchangeApp_isModuleTransformation`: if `x` and `y` are compatible with the left
  actions of `C`, then so is the isomorphism.
* `Published5.exchangeApp_actionLeft`, `Published5.exchangeApp_actionRight`: its value for the
  module functors `m ↦ F (m ⊙ᵣ d')` and `m ↦ F m ⊙ᵣ e'`.
* `Published5.exchangeApp_tensor`: its value for a tensor product `a ⊗ b`.
* `Published5.exchangeApp_twist`: it does not change if `x` and `y` are twisted in the same way.
* `Published5.exchange_actionLeft`, `Published5.exchange_actionRight`: the exchanges for `c ⊙ₗ m`
  and for `m ⊙ᵣ d'`.
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {C D E M N : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E] [Category.{v} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [Category.{v} N] [MonoidalLeftAction C N]
  [MonoidalRightAction E N] {a b : C} {d d' : D} {e e' : E}

/-- The isomorphism `F (m ⊙ᵣ d) ≅ F (a ⊙ₗ m) ≅ a ⊙ₗ F m ≅ F m ⊙ᵣ e` that a module functor `F` makes
from isomorphisms `a ⊙ₗ m ≅ m ⊙ᵣ d` and `a ⊙ₗ n ≅ n ⊙ᵣ e`. -/
@[simps!]
noncomputable def exchangeApp (x : ∀ m : M, a ⊙ₗ m ≅ m ⊙ᵣ d) (y : ∀ n : N, a ⊙ₗ n ≅ n ⊙ᵣ e)
    (F : M ⥤ N) [F.LeftLinear C] (m : M) : F.obj (m ⊙ᵣ d) ≅ F.obj m ⊙ᵣ e :=
  F.mapIso (x m).symm ≪≫ (Functor.LeftLinear.μₗIso F a m).symm ≪≫ y (F.obj m)

variable {x : ∀ m : M, a ⊙ₗ m ≅ m ⊙ᵣ d} {y : ∀ n : N, a ⊙ₗ n ≅ n ⊙ᵣ e}
  {x' : ∀ m : M, b ⊙ₗ m ≅ m ⊙ᵣ d'} {y' : ∀ n : N, b ⊙ₗ n ≅ n ⊙ᵣ e'} (F : M ⥤ N) [F.LeftLinear C]

@[reassoc (attr := simp)]
theorem map_hom_exchangeApp (m : M) :
    F.map (x m).hom ≫ (exchangeApp x y F m).hom = δₗ F a m ≫ (y (F.obj m)).hom := by
  rw [exchangeApp_hom, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp]

/-- The isomorphism `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ e` is natural in `m`. -/
theorem exchangeApp_naturality
    (hx : ∀ ⦃m m' : M⦄ (f : m ⟶ m'), a ⊴ₗ f ≫ (x m').hom = (x m).hom ≫ f ⊵ᵣ d)
    (hy : ∀ ⦃n n' : N⦄ (f : n ⟶ n'), a ⊴ₗ f ≫ (y n').hom = (y n).hom ≫ f ⊵ᵣ e)
    {m m' : M} (f : m ⟶ m') :
    F.map (f ⊵ᵣ d) ≫ (exchangeApp x y F m').hom = (exchangeApp x y F m).hom ≫ F.map f ⊵ᵣ e := by
  rw [← cancel_epi (F.map (x m).hom), map_hom_exchangeApp_assoc, ← F.map_comp_assoc, ← hx,
    F.map_comp_assoc, map_hom_exchangeApp, δₗ_naturality_right_assoc, hy]

/-- The isomorphism `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ e` is natural in the module functor `F` and in the three
objects that act. -/
theorem exchangeApp_naturality_transformation {G : M ⥤ N} [G.LeftLinear C] {η : F ⟶ G}
    (hη : η.IsLeftModuleTransformation C) {f : a ⟶ b} {g : d ⟶ d'} {h : e ⟶ e'}
    (hx : ∀ m, f ⊵ₗ m ≫ (x' m).hom = (x m).hom ≫ m ⊴ᵣ g)
    (hy : ∀ ⦃n n' : N⦄ (t : n ⟶ n'), (f ⊙ₗₘ t) ≫ (y' n').hom = (y n).hom ≫ (t ⊙ᵣₘ h)) (m : M) :
    (F.map (m ⊴ᵣ g) ≫ η.app (m ⊙ᵣ d')) ≫ (exchangeApp x' y' G m).hom =
      (exchangeApp x y F m).hom ≫ η.app m ⊵ᵣ e ≫ G.obj m ⊴ᵣ h := by
  have h' := hy (η.app m)
  rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def, Category.assoc] at h'
  rw [← cancel_epi (F.map (x m).hom), map_hom_exchangeApp_assoc, ← h', Category.assoc,
    ← F.map_comp_assoc, ← hx, F.map_comp_assoc, η.naturality_assoc, map_hom_exchangeApp,
    ← reassoc_of% hη b m, δₗ_naturality_left_assoc]

/-- The isomorphism `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ e` does not change if both exchanges are preceded by the
action of the same endomorphism of `a`. -/
theorem exchangeApp_twist {x₁ : ∀ m : M, a ⊙ₗ m ≅ m ⊙ᵣ d} {y₁ : ∀ n : N, a ⊙ₗ n ≅ n ⊙ᵣ e}
    {t : a ⟶ a} {m : M} (hx : (x₁ m).hom = t ⊵ₗ m ≫ (x m).hom)
    (hy : (y₁ (F.obj m)).hom = t ⊵ₗ F.obj m ≫ (y (F.obj m)).hom) :
    (exchangeApp x₁ y₁ F m).hom = (exchangeApp x y F m).hom := by
  rw [← cancel_epi (F.map (x₁ m).hom), map_hom_exchangeApp, hx, hy, F.map_comp_assoc,
    map_hom_exchangeApp, δₗ_naturality_left_assoc]

section Bimodule

variable [BimoduleCategory C D M] [BimoduleCategory C E N]

/-- If the exchanges `a ⊙ₗ m ≅ m ⊙ᵣ d` and `a ⊙ₗ n ≅ n ⊙ᵣ e` are compatible with the left actions,
then the isomorphisms `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ e` form a module transformation. -/
theorem exchangeApp_isModuleTransformation
    (hy : ∀ ⦃n n' : N⦄ (f : n ⟶ n'), a ⊴ₗ f ≫ (y n').hom = (y n).hom ≫ f ⊵ᵣ e)
    {β : ∀ c : C, a ⊗ c ≅ c ⊗ a}
    (hx' : ∀ c m, (x (c ⊙ₗ m)).hom = (αₗ a c m).inv ≫ (β c).hom ⊵ₗ m ≫ (αₗ c a m).hom ≫
      c ⊴ₗ (x m).hom ≫ (BimoduleCategory.middleAssocIso c m d).inv)
    (hy' : ∀ c n, (y (c ⊙ₗ n)).hom = (αₗ a c n).inv ≫ (β c).hom ⊵ₗ n ≫ (αₗ c a n).hom ≫
      c ⊴ₗ (y n).hom ≫ (BimoduleCategory.middleAssocIso c n e).inv) (c : C) (m : M) :
    (F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d)) ≫
        c ⊴ₗ (exchangeApp x y F m).hom =
      (exchangeApp x y F (c ⊙ₗ m)).hom ≫ δₗ F c m ⊵ᵣ e ≫
        (BimoduleCategory.middleAssocIso c (F.obj m) e).hom := by
  have h := congrArg F.map (hx' c m)
  simp only [F.map_comp] at h
  rw [← cancel_epi (F.map (x (c ⊙ₗ m)).hom), map_hom_exchangeApp_assoc, ← reassoc_of% hy, hy', h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.map_inv_hom_id_assoc]
  rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, map_hom_exchangeApp,
    MonoidalLeftAction.actionHomRight_comp, δₗ_associativity_inv_assoc,
    ← δₗ_naturality_left_assoc, δₗ_associativity_assoc]

omit [BimoduleCategory C E N] in
/-- The isomorphism for the module functor `m ↦ F (m ⊙ᵣ d')`. -/
theorem exchangeApp_actionLeft {β : d ⊗ d' ⟶ d' ⊗ d} {m : M}
    (hx : (x (m ⊙ᵣ d')).hom = (BimoduleCategory.middleAssocIso a m d').inv ≫ (x m).hom ⊵ᵣ d' ≫
      (αᵣ m d d').inv ≫ m ⊴ᵣ β ≫ (αᵣ m d' d).hom) :
    F.map ((x m).inv ⊵ᵣ d') ≫ (F.map (BimoduleCategory.middleAssocIso a m d').hom ≫
        δₗ F a (m ⊙ᵣ d')) ≫ (y (F.obj (m ⊙ᵣ d'))).hom =
      F.map (αᵣ m d d').inv ≫ F.map (m ⊴ᵣ β) ≫ F.map (αᵣ m d' d).hom ≫
        (exchangeApp x y F (m ⊙ᵣ d')).hom := by
  have h : (x m).inv ⊵ᵣ d' ≫ (BimoduleCategory.middleAssocIso a m d').hom ≫ (x (m ⊙ᵣ d')).hom =
      (αᵣ m d d').inv ≫ m ⊴ᵣ β ≫ (αᵣ m d' d).hom := by
    rw [hx]
    simp
  have h' := congrArg F.map h
  simp only [F.map_comp] at h'
  rw [← reassoc_of% h', map_hom_exchangeApp, Category.assoc]

omit [BimoduleCategory C E N] in
/-- The exchange for `m ⊙ᵣ d'` in terms of the one for `m`: the isomorphism that the module functor
`m ↦ m ⊙ᵣ d'` makes from an exchange is the half-braiding with `d'`. -/
theorem exchange_actionRight {β : d ⊗ d' ⟶ d' ⊗ d} {m : M}
    (hx : (x (m ⊙ᵣ d')).hom = (BimoduleCategory.middleAssocIso a m d').inv ≫ (x m).hom ⊵ᵣ d' ≫
      (αᵣ m d d').inv ≫ m ⊴ᵣ β ≫ (αᵣ m d' d).hom) :
    m ⊴ᵣ β ≫ (αᵣ m d' d).hom = (αᵣ m d d').hom ≫ (x m).inv ⊵ᵣ d' ≫
      (BimoduleCategory.middleAssocIso a m d').hom ≫ (x (m ⊙ᵣ d')).hom := by
  rw [hx]
  simp

omit [BimoduleCategory C E N] in
/-- The exchange for `c ⊙ₗ m` in terms of the one for `m`: the isomorphism that the module functor
`c ↦ c ⊙ₗ m` makes from a half-braiding and an exchange. -/
theorem exchange_actionLeft {c : C} {β : a ⊗ c ⟶ c ⊗ a} {m : M}
    (hx : (x (c ⊙ₗ m)).hom = (αₗ a c m).inv ≫ β ⊵ₗ m ≫ (αₗ c a m).hom ≫ c ⊴ₗ (x m).hom ≫
      (BimoduleCategory.middleAssocIso c m d).inv) {y z : C} (f : y ⟶ z) (g : z ⟶ a ⊗ c) :
    f ⊵ₗ m ≫ (g ⊵ₗ m ≫ (αₗ a c m).hom) ≫ (x (c ⊙ₗ m)).hom =
      (f ≫ g ≫ β) ⊵ₗ m ≫ (αₗ c a m).hom ≫ c ⊴ₗ (x m).hom ≫
        (BimoduleCategory.middleAssocIso c m d).inv := by
  rw [hx]
  simp

omit [BimoduleCategory C D M] in
/-- The isomorphism for the module functor `m ↦ F m ⊙ᵣ e'`. -/
theorem exchangeApp_actionRight {β : e ⊗ e' ⟶ e' ⊗ e} {m : M}
    (hy : (y (F.obj m ⊙ᵣ e')).hom = (BimoduleCategory.middleAssocIso a (F.obj m) e').inv ≫
      (y (F.obj m)).hom ⊵ᵣ e' ≫ (αᵣ (F.obj m) e e').inv ≫ F.obj m ⊴ᵣ β ≫
        (αᵣ (F.obj m) e' e).hom) :
    F.map (x m).inv ⊵ᵣ e' ≫ (δₗ F a m ⊵ᵣ e' ≫
        (BimoduleCategory.middleAssocIso a (F.obj m) e').hom) ≫ (y (F.obj m ⊙ᵣ e')).hom =
      (exchangeApp x y F m).hom ⊵ᵣ e' ≫ (αᵣ (F.obj m) e e').inv ≫ F.obj m ⊴ᵣ β ≫
        (αᵣ (F.obj m) e' e).hom := by
  rw [hy]
  simp

/-- The isomorphism for a tensor product `ab = a ⊗ b` of objects of `C`, if the exchanges for `ab`
are made from those for `a` and for `b`. -/
theorem exchangeApp_tensor {ab : C} {dd : D} {ee : E} {x'' : ∀ m : M, ab ⊙ₗ m ≅ m ⊙ᵣ dd}
    {y'' : ∀ n : N, ab ⊙ₗ n ≅ n ⊙ᵣ ee}
    (hx : ∀ ⦃m m' : M⦄ (f : m ⟶ m'), b ⊴ₗ f ≫ (x' m').hom = (x' m).hom ≫ f ⊵ᵣ d')
    (hy : ∀ ⦃n n' : N⦄ (f : n ⟶ n'), b ⊴ₗ f ≫ (y' n').hom = (y' n).hom ≫ f ⊵ᵣ e')
    {β : ∀ c : C, b ⊗ c ≅ c ⊗ b}
    (hx' : ∀ c m, (x' (c ⊙ₗ m)).hom = (αₗ b c m).inv ≫ (β c).hom ⊵ₗ m ≫ (αₗ c b m).hom ≫
      c ⊴ₗ (x' m).hom ≫ (BimoduleCategory.middleAssocIso c m d').inv)
    (hy' : ∀ c n, (y' (c ⊙ₗ n)).hom = (αₗ b c n).inv ≫ (β c).hom ⊵ₗ n ≫ (αₗ c b n).hom ≫
      c ⊴ₗ (y' n).hom ≫ (BimoduleCategory.middleAssocIso c n e').inv)
    {δC : ab ⟶ a ⊗ b} {μD : d ⊗ d' ⟶ dd} {δD : dd ⟶ d ⊗ d'} (hD : μD ≫ δD = 𝟙 _)
    {μE : e ⊗ e' ⟶ ee}
    (hx'' : ∀ m, (x'' m).hom = δC ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (x' m).hom ≫
      (BimoduleCategory.middleAssocIso a m d').inv ≫ (x m).hom ⊵ᵣ d' ≫ (αᵣ m d d').inv ≫ m ⊴ᵣ μD)
    (hy'' : ∀ n, (y'' n).hom = δC ⊵ₗ n ≫ (αₗ a b n).hom ≫ a ⊴ₗ (y' n).hom ≫
      (BimoduleCategory.middleAssocIso a n e').inv ≫ (y n).hom ⊵ᵣ e' ≫ (αᵣ n e e').inv ≫ n ⊴ᵣ μE)
    (m : M) :
    (exchangeApp x'' y'' F m).hom = F.map (m ⊴ᵣ δD) ≫ F.map (αᵣ m d d').hom ≫
      (exchangeApp x' y' F (m ⊙ᵣ d)).hom ≫ (exchangeApp x y F m).hom ⊵ᵣ e' ≫
        (αᵣ (F.obj m) e e').inv ≫ F.obj m ⊴ᵣ μE := by
  have h₁ : (x'' m).hom ≫ m ⊴ᵣ δD ≫ (αᵣ m d d').hom = δC ⊵ₗ m ≫ (αₗ a b m).hom ≫
      a ⊴ₗ (x' m).hom ≫ (BimoduleCategory.middleAssocIso a m d').inv ≫ (x m).hom ⊵ᵣ d' := by
    have h : m ⊴ᵣ μD ≫ m ⊴ᵣ δD = 𝟙 _ := by
      rw [← MonoidalRightAction.actionHomRight_comp, hD, MonoidalRightAction.actionHomRight_id]
    rw [hx'']
    simp [reassoc_of% h]
  have h₂ : F.map (x m).hom ⊵ᵣ e' ≫ (exchangeApp x y F m).hom ⊵ᵣ e' =
      δₗ F a m ⊵ᵣ e' ≫ (y (F.obj m)).hom ⊵ᵣ e' := by
    simp only [← MonoidalRightAction.comp_actionHomLeft, map_hom_exchangeApp]
  have h₃ : δₗ F a (b ⊙ₗ m) ≫ a ⊴ₗ δₗ F b m ≫ a ⊴ₗ (y' (F.obj m)).hom ≫
      (BimoduleCategory.middleAssocIso a (F.obj m) e').inv =
        F.map (a ⊴ₗ (x' m).hom) ≫ F.map (BimoduleCategory.middleAssocIso a m d').inv ≫
          (exchangeApp x' y' F (a ⊙ₗ m)).hom ≫ δₗ F a m ⊵ᵣ e' := by
    have h := exchangeApp_isModuleTransformation F hy hx' hy' a m
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
    simp only [Category.assoc] at h ⊢
    rw [← h, Iso.map_inv_hom_id_assoc, δₗ_naturality_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      map_hom_exchangeApp]
  rw [← cancel_epi (F.map (x'' m).hom), map_hom_exchangeApp, hy'', ← F.map_comp_assoc,
    ← F.map_comp_assoc, Category.assoc, h₁]
  simp only [F.map_comp, Category.assoc]
  rw [reassoc_of% exchangeApp_naturality F hx hy (x m).hom, reassoc_of% h₂, ← reassoc_of% h₃,
    ← δₗ_associativity_assoc, δₗ_naturality_left_assoc]

end Bimodule

end Published5

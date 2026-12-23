/-
Morphisms between the universal objects of a relative Deligne tensor product, through
internal Homs of the left factor.
-/
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence

/-!
# Morphisms in a relative Deligne tensor product

For a balanced functor `T : M × N → P` and an internal Hom `[n, n']` a morphism
`x : m ⟶ m' ⊙ᵣ [n, n']` gives a morphism `T (m, n) ⟶ T (m', n')`: apply `x`, balance, and
evaluate.  This file has the map (`TensorCat.BalancedFunctor.homMap`), its naturality, and
the passage along functors under `M × N → P`, retracts, and the model by modules over an
algebra of internal endomorphisms, where it is bijective at the generator.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section General

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Precomposition of internal Homs with a morphism of the source. -/
def InternalHom.pre {n₁ n₂ n' : N} (h₁ : InternalHom B n₁ n') (h₂ : InternalHom B n₂ n')
    (r : n₁ ⟶ n₂) : h₂.obj ⟶ h₁.obj :=
  h₁.homEquiv _ (h₂.obj ⊴ₗ r ≫ h₂.ev)

omit [Preadditive N] in
/-- Precomposition is characterised by evaluation. -/
@[reassoc]
theorem InternalHom.pre_ev {n₁ n₂ n' : N} (h₁ : InternalHom B n₁ n')
    (h₂ : InternalHom B n₂ n') (r : n₁ ⟶ n₂) :
    InternalHom.pre h₁ h₂ r ⊵ₗ n₁ ≫ h₁.ev = h₂.obj ⊴ₗ r ≫ h₂.ev :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

omit [Preadditive N] in
/-- Precomposing with a composite is precomposing twice. -/
theorem InternalHom.pre_pre {n₁ n₂ n₃ n' : N} (h₁ : InternalHom B n₁ n')
    (h₂ : InternalHom B n₂ n') (h₃ : InternalHom B n₃ n') (r : n₁ ⟶ n₂) (s : n₂ ⟶ n₃) :
    InternalHom.pre h₂ h₃ s ≫ InternalHom.pre h₁ h₂ r = InternalHom.pre h₁ h₃ (r ≫ s) := by
  apply h₁.hom_ext_ev
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, InternalHom.pre_ev,
    InternalHom.pre_ev, ← MonoidalLeftAction.action_exchange_assoc, InternalHom.pre_ev,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc]

omit [Preadditive N] in
/-- Precomposing with the identity does nothing. -/
theorem InternalHom.pre_id {n n' : N} (h : InternalHom B n n') :
    InternalHom.pre h h (𝟙 n) = 𝟙 _ := by
  apply h.hom_ext_ev
  rw [InternalHom.pre_ev, MonoidalLeftAction.actionHomRight_id,
    MonoidalLeftAction.id_actionHomLeft]

namespace BalancedFunctor

variable (T : BalancedFunctor k B M N P)

/-- The morphism `T (m, n) ⟶ T (m', n')` of a morphism `m ⟶ m' ⊙ᵣ [n, n']`. -/
def homMap {m m' : M} {n n' : N} (h : InternalHom B n n') (x : m ⟶ m' ⊙ᵣ h.obj) :
    (T.functor.obj m).obj n ⟶ (T.functor.obj m').obj n' :=
  (T.functor.map x).app n ≫ (T.balancing m' h.obj n).hom ≫ (T.functor.obj m').map h.ev

/-- The morphism is natural in the source of the left factor. -/
theorem map_comp_homMap {m m' : M} {n₁ n₂ n' : N} (h₁ : InternalHom B n₁ n')
    (h₂ : InternalHom B n₂ n') (r : n₁ ⟶ n₂) (x : m ⟶ m' ⊙ᵣ h₂.obj) :
    (T.functor.obj m).map r ≫ T.homMap h₂ x =
      T.homMap h₁ (x ≫ m' ⊴ᵣ InternalHom.pre h₁ h₂ r) := by
  simp only [homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_middle_assoc, ← Functor.map_comp, InternalHom.pre_ev,
    Functor.map_comp, NatTrans.naturality_assoc, ← Category.assoc ((T.functor.obj _).map r),
    T.balancing_naturality_right, Category.assoc]

/-- The morphism is natural in the source of the right factor. -/
theorem app_comp_homMap {m₁ m m' : M} {n n' : N} (h : InternalHom B n n') (f : m₁ ⟶ m)
    (x : m ⟶ m' ⊙ᵣ h.obj) :
    (T.functor.map f).app n ≫ T.homMap h x = T.homMap h (f ≫ x) := by
  simp [homMap]

/-- The morphism is carried along an isomorphism of balanced functors after a functor. -/
theorem map_homMap {G : P ⥤ P'} {hG : IsRightExactLinear k G}
    {T' : BalancedFunctor k B M N P'} (φ : T.postcomp G hG ≅ T') {m m' : M} {n n' : N}
    (h : InternalHom B n n') (x : m ⟶ m' ⊙ᵣ h.obj) :
    G.map (T.homMap h x) ≫ ((functorIso φ).hom.app m').app n' =
      ((functorIso φ).hom.app m).app n ≫ T'.homMap h x := by
  have h1 := congrArg (fun t => t.app n) ((functorIso φ).hom.naturality x)
  have h2 := φ.hom.comm m' h.obj n
  have h3 := ((functorIso φ).hom.app m').naturality h.ev
  simp only [homMap, Functor.map_comp]
  change (G.map ((T.functor.map x).app n) ≫ G.map (T.balancing m' h.obj n).hom ≫
      G.map ((T.functor.obj m').map h.ev)) ≫ ((functorIso φ).hom.app m').app n' =
    ((functorIso φ).hom.app m).app n ≫ (T'.functor.map x).app n ≫
      (T'.balancing m' h.obj n).hom ≫ (T'.functor.obj m').map h.ev
  change G.map ((T.functor.obj m').map h.ev) ≫ ((functorIso φ).hom.app m').app n' =
    ((functorIso φ).hom.app m').app (h.obj ⊙ₗ n) ≫ (T'.functor.obj m').map h.ev at h3
  change G.map (T.balancing m' h.obj n).hom ≫ ((functorIso φ).hom.app m').app (h.obj ⊙ₗ n) =
    ((functorIso φ).hom.app (m' ⊙ᵣ h.obj)).app n ≫ (T'.balancing m' h.obj n).hom at h2
  change G.map ((T.functor.map x).app n) ≫ ((functorIso φ).hom.app (m' ⊙ᵣ h.obj)).app n =
    ((functorIso φ).hom.app m).app n ≫ (T'.functor.map x).app n at h1
  have aux : ∀ {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : P'} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
      (e₀ : X₀ ⟶ Y₀) (e₁ : X₁ ⟶ Y₁) (e₂ : X₂ ⟶ Y₂) (e₃ : X₃ ⟶ Y₃) (a' : Y₀ ⟶ Y₁)
      (b' : Y₁ ⟶ Y₂) (c' : Y₂ ⟶ Y₃), a ≫ e₁ = e₀ ≫ a' → b ≫ e₂ = e₁ ≫ b' →
      c ≫ e₃ = e₂ ≫ c' → (a ≫ b ≫ c) ≫ e₃ = e₀ ≫ a' ≫ b' ≫ c' := by
    intro X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ a b c e₀ e₁ e₂ e₃ a' b' c' ha hb hc
    rw [Category.assoc, Category.assoc, hc, reassoc_of% hb, reassoc_of% ha]
  exact aux _ _ _ _ _ _ _ _ _ _ h1 h2 h3

/-- Bijectivity passes along fully faithful functors under `M × N`. -/
theorem bijective_homMap_of_postcomp {G : P ⥤ P'} [G.Full] [G.Faithful]
    {hG : IsRightExactLinear k G} {T' : BalancedFunctor k B M N P'} (φ : T.postcomp G hG ≅ T')
    {m m' : M} {n n' : N} (h : InternalHom B n n') :
    Function.Bijective (T'.homMap (m := m) (m' := m') h) ↔
      Function.Bijective (T.homMap (m := m) (m' := m') h) := by
  let a := ((functorIso φ).app m).app n
  let b := ((functorIso φ).app m').app n'
  let e : ((T.functor.obj m).obj n ⟶ (T.functor.obj m').obj n') ≃
      ((T'.functor.obj m).obj n ⟶ (T'.functor.obj m').obj n') :=
    ((Functor.FullyFaithful.ofFullyFaithful G).homEquiv).trans (Iso.homCongr a b)
  have he : T'.homMap (m := m) (m' := m') h = e ∘ T.homMap h := by
    funext x
    change T'.homMap h x = a.inv ≫ G.map (T.homMap h x) ≫ b.hom
    rw [Iso.eq_inv_comp]
    exact (map_homMap T φ h x).symm
  rw [he]
  exact e.comp_bijective _

/-- Bijectivity at an object passes to its retracts. -/
theorem bijective_homMap_of_retract {m m' : M} {n q n' : N} (i : n ⟶ q) (r : q ⟶ n)
    (hir : i ≫ r = 𝟙 n) (hn : InternalHom B n n') (hq : InternalHom B q n')
    (hb : Function.Bijective (T.homMap (m := m) (m' := m') hq)) :
    Function.Bijective (T.homMap (m := m) (m' := m') hn) := by
  refine ⟨fun x y hxy => ?_, fun φ => ?_⟩
  · have h : x ≫ m' ⊴ᵣ InternalHom.pre hq hn r = y ≫ m' ⊴ᵣ InternalHom.pre hq hn r :=
      hb.1 (by rw [← T.map_comp_homMap, ← T.map_comp_homMap, hxy])
    have h' := congrArg (fun t => t ≫ m' ⊴ᵣ InternalHom.pre hn hq i) h
    simpa only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
      InternalHom.pre_pre, hir, InternalHom.pre_id, MonoidalRightAction.actionHomRight_id,
      Category.comp_id] using h'
  · obtain ⟨y, hy⟩ := hb.2 ((T.functor.obj m).map r ≫ φ)
    refine ⟨y ≫ m' ⊴ᵣ InternalHom.pre hn hq i, ?_⟩
    rw [← T.map_comp_homMap, hy, ← Functor.map_comp_assoc, hir, CategoryTheory.Functor.map_id,
      Category.id_comp]

end BalancedFunctor

end General

namespace CompositeModel

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [RigidCategory B]
  [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {q : N} (ih : ∀ n : N, InternalHom B q n)

attribute [local instance] monObj MonadAlgebra.linear

variable [Functor.Additive (monad M ih : M ⥤ M)]
  [Functor.Linear k (monad M ih : M ⥤ M)] [PreservesFiniteColimits (monad M ih : M ⥤ M)]
  (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
  (hΨ : IsRightExactLinear k (ihom ih))

omit [RigidCategory B] [Preadditive B] [Linear k B] [Preadditive N] [Linear k N] in
/-- Evaluating after the lineator is the right action of the internal endomorphisms. -/
theorem tau_comp_ihomMap_ev (n : N) :
    tau ih (ih n).obj q ≫ ihomMap ih (ih n).ev = ract ih n := by
  apply (ih n).hom_ext_ev
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, ihomMap_ev, tau_ev_assoc, ract_ev]

/-- At the generator the map from morphisms `m ⟶ m' ⊙ᵣ [q, n]` is a bijection. -/
theorem bijective_homMap_balancedFunctor (m m' : M) (n : N) :
    Function.Bijective
      ((balancedFunctor (M := M) ih hM hΨ).homMap (m := m) (m' := m') (ih n)) := by
  have hF : ∀ x : m ⟶ m' ⊙ᵣ (ih n).obj,
      ((balancedFunctor (M := M) ih hM hΨ).homMap (ih n) x).f =
        x ⊵ᵣ (ih q).obj ≫ (αᵣ m' (ih n).obj (ih q).obj).inv ≫ m' ⊴ᵣ ract ih n := by
    intro x
    change x ⊵ᵣ (ih q).obj ≫ ((αᵣ m' (ih n).obj (ih q).obj).inv ≫
      m' ⊴ᵣ tau ih (ih n).obj q) ≫ m' ⊴ᵣ ihomMap ih (ih n).ev = _
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, tau_comp_ihomMap_ev]
  let η : m ⟶ m ⊙ᵣ (ih q).obj := (ρᵣ m).inv ≫ m ⊴ᵣ (ih q).unit
  have hinv : ∀ x : m ⟶ m' ⊙ᵣ (ih n).obj,
      η ≫ x ⊵ᵣ (ih q).obj ≫ (αᵣ m' (ih n).obj (ih q).obj).inv ≫ m' ⊴ᵣ ract ih n = x := by
    intro x
    simp only [η, Category.assoc]
    rw [MonoidalRightAction.action_exchange_assoc,
      MonoidalRightAction.actionUnitIso_inv_naturality_assoc,
      action_actionHomRight_assoc_inv_assoc, ← MonoidalRightAction.actionHomRight_comp]
    change x ≫ (ρᵣ (m' ⊙ᵣ (ih n).obj)).inv ≫ (αᵣ m' (ih n).obj (𝟙_ B)).inv ≫
      m' ⊴ᵣ ((ih n).obj ◁ (MonObj.one : 𝟙_ B ⟶ (ih q).obj) ≫ ract ih n) = x
    rw [ract_unit]
    simp
  refine ⟨fun x y hxy => ?_, fun φ => ⟨η ≫ φ.f, Monad.Algebra.Hom.ext ?_⟩⟩
  · rw [← hinv x, ← hinv y, ← hF x, ← hF y, hxy]
  refine (hF (η ≫ φ.f)).trans ?_
  have key : ∀ f : m ⊙ᵣ (ih q).obj ⟶ m' ⊙ᵣ (ih n).obj,
      f ⊵ᵣ (ih q).obj ≫ (αᵣ m' (ih n).obj (ih q).obj).inv ≫ m' ⊴ᵣ ract ih n =
        ((αᵣ m (ih q).obj (ih q).obj).inv ≫ m ⊴ᵣ ract ih q) ≫ f →
      (η ≫ f) ⊵ᵣ (ih q).obj ≫ (αᵣ m' (ih n).obj (ih q).obj).inv ≫ m' ⊴ᵣ ract ih n = f := by
    intro f hh
    simp only [η, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [hh, Category.assoc, actionHomRight_actionHomLeft_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    change (ρᵣ m).inv ⊵ᵣ (ih q).obj ≫ (αᵣ m (𝟙_ B) (ih q).obj).inv ≫
      m ⊴ᵣ ((MonObj.one : 𝟙_ B ⟶ (ih q).obj) ▷ (ih q).obj ≫
        (MonObj.mul : (ih q).obj ⊗ (ih q).obj ⟶ (ih q).obj)) ≫ f = f
    rw [MonObj.one_mul]
    simp
  exact key φ.f φ.h

end CompositeModel

end TensorCat

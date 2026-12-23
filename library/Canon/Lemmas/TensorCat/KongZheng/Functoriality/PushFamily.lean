/-
Families of morphisms between translates in a relative product come from the conjugation
coend of a corepresenting object.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.NaturalFamilies
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Push
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Families between translates

Let `T : M × N → K` be balanced with the morphism spaces of a relative product (every
`TensorCat.BalancedFunctor.homMap` is bijective).  For `g g' : N₀ ⥤ N` commuting with the
action, a family `T (a ⊙ᵣ Z, g n) ⟶ T (a' ⊙ᵣ Z, g' n)` that is natural and compatible with
balancing is pushed from exactly one family `X ⊙ₗ g n ⟶ g' n`, where `X` is the conjugation
coend of an object corepresenting `Hom (a, a' ⊙ᵣ -)`, and that family commutes with the action
through the half-braiding of `X`.

* `TensorCat.IsActionFamily`, `TensorCat.BalancedFunctor.IsTranslateFamily`: the two kinds of
  families.
* `TensorCat.BalancedFunctor.exists_actionFamily`, `TensorCat.BalancedFunctor.push_ext`:
  existence and uniqueness.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
variable {N₀ : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀] (g g' : N₀ ⥤ N)
  [g.LeftLinear B] [g'.LeftLinear B]

/-- A family `X ⊙ₗ g n ⟶ g' n` is natural and commutes with the action through the
half-braiding of `X`. -/
def IsActionFamily (X : Center B) (t : ∀ n, X.1 ⊙ₗ g.obj n ⟶ g'.obj n) : Prop :=
  (∀ {n n' : N₀} (s : n ⟶ n'), X.1 ⊴ₗ g.map s ≫ t n' = t n ≫ g'.map s) ∧
    ∀ (d : B) (n : N₀),
      BalancedFunctor.actSwap X d (g.obj n) ≫ d ⊴ₗ t n =
        X.1 ⊴ₗ μₗ g d n ≫ t (d ⊙ₗ n) ≫ δₗ g' d n

namespace BalancedFunctor

variable (T : BalancedFunctor k B M N K)

omit [g.LeftLinear B] [g'.LeftLinear B] [MonoidalLeftAction B N₀] in
/-- Postcomposing a morphism of an internal Hom in the left variable. -/
theorem homMap_comp_app {m m' m'' : M} {n n' : N} (h : InternalHom B n n')
    (x : m ⟶ m' ⊙ᵣ h.obj) (p : m' ⟶ m'') :
    T.homMap h x ≫ (T.functor.map p).app n' = T.homMap h (x ≫ p ⊵ᵣ h.obj) := by
  simp only [homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_left_assoc, NatTrans.naturality]

/-- A family `T (a ⊙ᵣ Z, g n) ⟶ T (a' ⊙ᵣ Z, g' n)` is natural in both variables and compatible
with balancing. -/
def IsTranslateFamily (a a' : M)
    (H : ∀ (Z : B) (n : N₀), (T.functor.obj (a ⊙ᵣ Z)).obj (g.obj n) ⟶
      (T.functor.obj (a' ⊙ᵣ Z)).obj (g'.obj n)) : Prop :=
  (∀ {Z Z' : B} (r : Z ⟶ Z') (n : N₀),
      (T.functor.map (a ⊴ᵣ r)).app (g.obj n) ≫ H Z' n =
        H Z n ≫ (T.functor.map (a' ⊴ᵣ r)).app (g'.obj n)) ∧
    (∀ (Z : B) {n n' : N₀} (s : n ⟶ n'),
      (T.functor.obj (a ⊙ᵣ Z)).map (g.map s) ≫ H Z n' =
        H Z n ≫ (T.functor.obj (a' ⊙ᵣ Z)).map (g'.map s)) ∧
    ∀ (Z d : B) (n : N₀),
      H (Z ⊗ d) n ≫ (T.functor.map (αᵣ a' Z d).hom).app (g'.obj n) ≫
          (T.balancing (a' ⊙ᵣ Z) d (g'.obj n)).hom =
        (T.functor.map (αᵣ a Z d).hom).app (g.obj n) ≫
          (T.balancing (a ⊙ᵣ Z) d (g.obj n)).hom ≫
          (T.functor.obj (a ⊙ᵣ Z)).map (μₗ g d n) ≫ H Z (d ⊙ₗ n) ≫
          (T.functor.obj (a' ⊙ᵣ Z)).map (δₗ g' d n)

variable {T} {g g'}

section Coend

variable [LeftRigidCategory B] [RightRigidCategory B] {a a' : M} {Ω : B} {ω : a ⟶ a' ⊙ᵣ Ω}
  (L : ConjCoend Ω)

variable (T) in
omit [RightRigidCategory B] in
/-- Pushing from the conjugation coend is evaluating the family of the transposed morphism. -/
theorem push_eq_homMap {b b' : N} (h : InternalHom B b b') (t : L.T ⊙ₗ b ⟶ b') (Z : B) :
    T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) t Z =
      T.homMap h (Corepresents.family ω L (h.homEquiv L.T t) Z) := by
  have hf : translate (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) Z ≫
      (a' ⊙ᵣ Z) ⊴ᵣ (h.homEquiv L.T t) = Corepresents.family ω L (h.homEquiv L.T t) Z := by
    have e1 : (a' ⊴ᵣ L.ι) ⊵ᵣ Z ≫ (αᵣ a' L.T Z).inv = (αᵣ a' Ω Z).inv ≫ a' ⊴ᵣ (L.ι ▷ Z) := by
      rw [MonoidalRightAction.actionHomRight_whiskerRight]
      simp
    have e2 : (αᵣ a' Z L.T).hom ≫ (a' ⊙ᵣ Z) ⊴ᵣ (h.homEquiv L.T t) =
        a' ⊴ᵣ (Z ◁ h.homEquiv L.T t) ≫ (αᵣ a' Z h.obj).hom := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    simp only [translate, Corepresents.family, ConjCoend.halfBraiding_β_hom,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% e1, e2,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    rw [← L.ι_β, Category.assoc]
  rw [← hf]
  simp only [push, homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_middle_assoc, ← Functor.map_comp,
    ← InternalHom.homEquiv_symm_apply, Equiv.symm_apply_apply]

variable (hT : ∀ (m m' : M) {n n' : N} (h : InternalHom B n n'),
  Function.Bijective (T.homMap (m := m) (m' := m') h))

include hT

/-- A natural family between translates is pushed from a unique morphism out of the action of
the conjugation coend. -/
theorem existsUnique_push (hω : Corepresents ω) {b b' : N} (h : InternalHom B b b')
    (H : ∀ Z : B, (T.functor.obj (a ⊙ᵣ Z)).obj b ⟶ (T.functor.obj (a' ⊙ᵣ Z)).obj b')
    (hH : ∀ {Z Z' : B} (r : Z ⟶ Z'), (T.functor.map (a ⊴ᵣ r)).app b ≫ H Z' =
      H Z ≫ (T.functor.map (a' ⊴ᵣ r)).app b') :
    ∃! t : L.T ⊙ₗ b ⟶ b', ∀ Z, T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) t Z = H Z := by
  choose x hx using fun Z => (hT (a ⊙ᵣ Z) (a' ⊙ᵣ Z) h).2 (H Z)
  have hn : ∀ {Z Z' : B} (r : Z ⟶ Z'), a ⊴ᵣ r ≫ x Z' = x Z ≫ (a' ⊴ᵣ r) ⊵ᵣ h.obj :=
    fun r => (hT _ _ h).1 (by
      rw [← app_comp_homMap, ← homMap_comp_app, hx, hx, hH])
  obtain ⟨γ, hγ, hu⟩ := hω.existsUnique_family L x hn
  refine ⟨(h.homEquiv L.T).symm γ, fun Z => ?_, fun t ht => ?_⟩
  · rw [push_eq_homMap T L h, Equiv.apply_symm_apply, hγ, hx]
  · refine (Equiv.eq_symm_apply _).2 (hu _ fun Z => (hT _ _ h).1 ?_)
    rw [← push_eq_homMap T L h, ht, hx]

/-- Pushing from the conjugation coend is injective. -/
theorem push_ext (hω : Corepresents ω) {b b' : N} (h : InternalHom B b b')
    {t t' : L.T ⊙ₗ b ⟶ b'}
    (htt : ∀ Z, T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) t Z =
      T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) t' Z) : t = t' :=
  (existsUnique_push L hT hω h _ fun r =>
    T.push_naturality (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) t r).unique (fun _ => rfl)
    fun Z => (htt Z).symm

/-- **Translate families are pushed from action families.** -/
theorem exists_actionFamily (hω : Corepresents ω)
    (ih : ∀ b b' : N, InternalHom B b b')
    {H : ∀ (Z : B) (n : N₀), (T.functor.obj (a ⊙ᵣ Z)).obj (g.obj n) ⟶
      (T.functor.obj (a' ⊙ᵣ Z)).obj (g'.obj n)}
    (hH : T.IsTranslateFamily g g' a a' H) :
    ∃ t : ∀ n, L.T ⊙ₗ g.obj n ⟶ g'.obj n, IsActionFamily g g' L.center t ∧
      ∀ Z n, T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) (t n) Z = H Z n := by
  choose t ht htu using fun n => existsUnique_push L hT hω (ih (g.obj n) (g'.obj n))
    (fun Z => H Z n) (fun r => hH.1 r n)
  refine ⟨t, ⟨fun {n n'} s => push_ext L hT hω (ih _ _) fun Z => ?_, fun d n =>
    push_ext L hT hω (ih _ _) fun Z => ?_⟩, fun Z n => ht n Z⟩
  · rw [← map_comp_push, ← push_comp_map, ht, ht, hH.2.1]
  · have hc := hH.2.2 Z d n
    rw [← ht n, push_tensor, cancel_epi, cancel_epi, ← ht (d ⊙ₗ n)] at hc
    rw [hc, push_comp_map, map_comp_push]

end Coend

end BalancedFunctor

end TensorCat

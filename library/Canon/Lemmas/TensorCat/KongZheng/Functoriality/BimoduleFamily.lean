/-
Balanced families compatible with the outer actions come from bimodule families.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BalancedFamily
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.PushBimodule

/-!
# Balanced families of bimodule functors

In the setting of `TensorCat.BalancedFunctor.existsUnique_moduleFamily`, with `T` balanced
between bimodule categories and `f`, `f'`, `g`, `g'` bimodule functors: when the balanced
family commutes with the outer actions, so does the module family, and it is enough that the
action families commuting with the right action factor through `τ`.

* `TensorCat.BalancedFunctor.existsUnique_bimoduleFamily`: the statement.
-/

noncomputable section

namespace TensorCat.BalancedFunctor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear BimoduleCategory

universe w v u

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  [MonoidalLeftAction A M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction A K]
  [MonoidalRightAction C K] [BimoduleCategory A C K]
variable (T : BalancedFunctor k B M N K) [∀ n : N, Functor.LeftLinear (T.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (T.functor.obj m) C]
variable {M₀ : Type u} [Category.{v} M₀] [MonoidalRightAction B M₀] [MonoidalLeftAction A M₀]
  [BimoduleCategory A B M₀] (f f' : M₀ ⥤ M) [f.RightLinear B] [f'.RightLinear B]
  [f.LeftLinear A] [f'.LeftLinear A]
variable {N₀ : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀] [MonoidalRightAction C N₀]
  [BimoduleCategory B C N₀] (g g' : N₀ ⥤ N) [g.LeftLinear B] [g'.LeftLinear B]
  [g.RightLinear C] [g'.RightLinear C]

/-- A module family commutes with the left action. -/
def IsLeftCompatible (X : Center B) (v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ X.1) : Prop :=
  ∀ (a : A) (m : M₀), v (a ⊙ₗ m) =
    δₗ f a m ≫ a ⊴ₗ v m ≫ (middleAssocIso a (f'.obj m) X.1).inv ≫ μₗ f' a m ⊵ᵣ X.1

/-- An action family commutes with the right action. -/
def IsRightCompatible (X : Center B) (t : ∀ n, X.1 ⊙ₗ g.obj n ⟶ g'.obj n) : Prop :=
  ∀ (n : N₀) (c : C), t (n ⊙ᵣ c) ≫ δᵣ g' n c =
    X.1 ⊴ₗ δᵣ g n c ≫ (middleAssocIso X.1 (g.obj n) c).inv ≫ t n ⊵ᵣ c

/-- A balanced family commutes with the outer actions. -/
def IsOuterCompatible
    (h : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m)).obj (g'.obj n)) : Prop :=
  (∀ (a : A) (m : M₀) (n : N₀),
      h (a ⊙ₗ m) n ≫ (T.functor.map (δₗ f' a m)).app (g'.obj n) ≫
          δₗ (T.functor.flip.obj (g'.obj n)) a (f'.obj m) =
        (T.functor.map (δₗ f a m)).app (g.obj n) ≫
          δₗ (T.functor.flip.obj (g.obj n)) a (f.obj m) ≫ a ⊴ₗ h m n) ∧
    ∀ (m : M₀) (n : N₀) (c : C),
      h m (n ⊙ᵣ c) ≫ (T.functor.obj (f'.obj m)).map (δᵣ g' n c) ≫
          δᵣ (T.functor.obj (f'.obj m)) (g'.obj n) c =
        (T.functor.obj (f.obj m)).map (δᵣ g n c) ≫
          δᵣ (T.functor.obj (f.obj m)) (g.obj n) c ≫ h m n ⊵ᵣ c

variable {T f f' g g'}
  {h : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
    (T.functor.obj (f'.obj m)).obj (g'.obj n)}

omit [g.LeftLinear B] [g'.LeftLinear B] [f.LeftLinear A] [f'.LeftLinear A]
  [BimoduleCategory A B M₀] [MonoidalLeftAction A M₀] [BimoduleCategory B C N₀]
  [MonoidalLeftAction B N₀] in
/-- The translate family commutes with the right action. -/
theorem translateFamily_actRight (hT : T.IsBimoduleBalanced A C)
    (hr : ∀ (m : M₀) (n : N₀) (c : C),
      h m (n ⊙ᵣ c) ≫ (T.functor.obj (f'.obj m)).map (δᵣ g' n c) ≫
          δᵣ (T.functor.obj (f'.obj m)) (g'.obj n) c =
        (T.functor.obj (f.obj m)).map (δᵣ g n c) ≫
          δᵣ (T.functor.obj (f.obj m)) (g.obj n) c ≫ h m n ⊵ᵣ c)
    (m : M₀) (Z : B) (n : N₀) (c : C) :
    translateFamily f f' g g' T h m Z (n ⊙ᵣ c) ≫
        (T.functor.obj (f'.obj m ⊙ᵣ Z)).map (δᵣ g' n c) ≫
          δᵣ (T.functor.obj (f'.obj m ⊙ᵣ Z)) (g'.obj n) c =
      (T.functor.obj (f.obj m ⊙ᵣ Z)).map (δᵣ g n c) ≫
        δᵣ (T.functor.obj (f.obj m ⊙ᵣ Z)) (g.obj n) c ≫
          translateFamily f f' g g' T h m Z n ⊵ᵣ c := by
  obtain ⟨-, h2, -, -, -⟩ := hT
  simp only [translateFamily, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [← NatTrans.naturality_assoc, h2, reassoc_of% (hr (m ⊙ᵣ Z) n c), ← NatTrans.naturality_assoc,
    reassoc_of% h2]

omit [g.LeftLinear B] [g'.LeftLinear B] [g.RightLinear C] [g'.RightLinear C]
  [BimoduleCategory B C N₀] [MonoidalLeftAction B N₀] [MonoidalRightAction C N₀] in
/-- The translate family commutes with the left action. -/
theorem translateFamily_actLeft
    (hf : ∀ (a : A) (m : M₀) (d : B),
      f.map (middleAssocIso a m d).hom ≫ δₗ f a (m ⊙ᵣ d) ≫ (a ⊴ₗ δᵣ f m d) =
        δᵣ f (a ⊙ₗ m) d ≫ (δₗ f a m ⊵ᵣ d) ≫ (middleAssocIso a (f.obj m) d).hom)
    (hf' : ∀ (a : A) (m : M₀) (d : B),
      f'.map (middleAssocIso a m d).hom ≫ δₗ f' a (m ⊙ᵣ d) ≫ (a ⊴ₗ δᵣ f' m d) =
        δᵣ f' (a ⊙ₗ m) d ≫ (δₗ f' a m ⊵ᵣ d) ≫ (middleAssocIso a (f'.obj m) d).hom)
    (hnat : ∀ {m m' : M₀} (s : m ⟶ m') (n : N₀),
      (T.functor.map (f.map s)).app (g.obj n) ≫ h m' n =
        h m n ≫ (T.functor.map (f'.map s)).app (g'.obj n))
    (hl : ∀ (a : A) (m : M₀) (n : N₀),
      h (a ⊙ₗ m) n ≫ (T.functor.map (δₗ f' a m)).app (g'.obj n) ≫
          δₗ (T.functor.flip.obj (g'.obj n)) a (f'.obj m) =
        (T.functor.map (δₗ f a m)).app (g.obj n) ≫
          δₗ (T.functor.flip.obj (g.obj n)) a (f.obj m) ≫ a ⊴ₗ h m n)
    (a : A) (m : M₀) (Z : B) (n : N₀) :
    translateFamily f f' g g' T h (a ⊙ₗ m) Z n ≫
        (T.functor.map (δₗ f' a m ⊵ᵣ Z ≫ (middleAssocIso a (f'.obj m) Z).hom)).app
            (g'.obj n) ≫
          δₗ (T.functor.flip.obj (g'.obj n)) a (f'.obj m ⊙ᵣ Z) =
      (T.functor.map (δₗ f a m ⊵ᵣ Z ≫ (middleAssocIso a (f.obj m) Z).hom)).app (g.obj n) ≫
        δₗ (T.functor.flip.obj (g.obj n)) a (f.obj m ⊙ᵣ Z) ≫
          a ⊴ₗ translateFamily f f' g g' T h m Z n := by
  have hn : ∀ {y y' : M} (p : y ⟶ y') (b : N),
      (T.functor.map (a ⊴ₗ p)).app b ≫ δₗ (T.functor.flip.obj b) a y' =
        δₗ (T.functor.flip.obj b) a y ≫ a ⊴ₗ (T.functor.map p).app b :=
    fun p b => δₗ_naturality_right (T.functor.flip.obj b) a p
  have e : μᵣ f (a ⊙ₗ m) Z ≫ f.map (middleAssocIso a m Z).hom ≫ δₗ f a (m ⊙ᵣ Z) =
      δₗ f a m ⊵ᵣ Z ≫ (middleAssocIso a (f.obj m) Z).hom ≫ a ⊴ₗ μᵣ f m Z := by
    rw [← cancel_mono (a ⊴ₗ δᵣ f m Z)]
    simp only [Category.assoc, hf, Functor.RightLinear.μᵣ_comp_δᵣ_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  simp only [translateFamily, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [← NatTrans.comp_app_assoc (T.functor.map (δᵣ f' (a ⊙ₗ m) Z)), ← Functor.map_comp, ← hf']
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [hn, ← reassoc_of% (hnat (middleAssocIso a m Z).hom n), reassoc_of% (hl a (m ⊙ᵣ Z) n),
    ← reassoc_of% hn]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, e]

variable [LeftRigidCategory B] [RightRigidCategory B]
  (hhom : ∀ (m m' : M) {n n' : N} (e : InternalHom B n n'),
    Function.Bijective (T.homMap (m := m) (m' := m') e))
  (ih : ∀ b b' : N, InternalHom B b b')
  (hΩ : ∀ a a' : M, ∃ (Ω : B) (ω : a ⟶ a' ⊙ᵣ Ω), Corepresents ω)
  (L : ∀ Ω : B, ConjCoend Ω)
  {J : Center B} {τ : ∀ n, J.1 ⊙ₗ g.obj n ⟶ g'.obj n}
  (hinj : ∀ (Y : Center B) (φ φ' : Y ⟶ J),
    (∀ n, φ.f ⊵ₗ g.obj n ≫ τ n = φ'.f ⊵ₗ g.obj n ≫ τ n) → φ = φ')

omit [BimoduleCategory B C N₀] in
include hhom ih hΩ L hinj in
/-- **Balanced families of bimodule functors are bimodule families applied to the universal
action family**, where universality is asked for the action families commuting with the right
action. -/
theorem existsUnique_bimoduleFamily (hT : T.IsBimoduleBalanced A C)
    (hh : T.IsBalancedFamily f f' g g' h) (ho : T.IsOuterCompatible (A := A) (C := C) f f' g g' h)
    (hf : ∀ (a : A) (m : M₀) (d : B),
      f.map (middleAssocIso a m d).hom ≫ δₗ f a (m ⊙ᵣ d) ≫ (a ⊴ₗ δᵣ f m d) =
        δᵣ f (a ⊙ₗ m) d ≫ (δₗ f a m ⊵ᵣ d) ≫ (middleAssocIso a (f.obj m) d).hom)
    (hf' : ∀ (a : A) (m : M₀) (d : B),
      f'.map (middleAssocIso a m d).hom ≫ δₗ f' a (m ⊙ᵣ d) ≫ (a ⊴ₗ δᵣ f' m d) =
        δᵣ f' (a ⊙ₗ m) d ≫ (δₗ f' a m ⊵ᵣ d) ≫ (middleAssocIso a (f'.obj m) d).hom)
    (hJ : ∀ (Y : Center B) (t : ∀ n, Y.1 ⊙ₗ g.obj n ⟶ g'.obj n), IsActionFamily g g' Y t →
      IsRightCompatible (C := C) g g' Y t → ∃ φ : Y ⟶ J, ∀ n, φ.f ⊵ₗ g.obj n ≫ τ n = t n) :
    ∃! v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ J.1,
      (IsModuleFamily f f' J v ∧ IsLeftCompatible (A := A) f f' J v) ∧
        T.transform f f' g g' v τ = h := by
  obtain ⟨v, ⟨hv, hvh⟩, hu⟩ := existsUnique_moduleFamily hhom ih hΩ L hinj hh
    fun m Y w t ht hp huniq => hJ Y t ht fun n c => by
      classical
      let t' : ∀ n', Y.1 ⊙ₗ g.obj n' ⟶ g'.obj n' := Function.update t (n ⊙ᵣ c)
        (Y.1 ⊴ₗ δᵣ g n c ≫ (middleAssocIso Y.1 (g.obj n) c).inv ≫ t n ⊵ᵣ c ≫ μᵣ g' n c)
      have e : t' = t := huniq t' fun Z n' => by
        rcases eq_or_ne n' (n ⊙ᵣ c) with rfl | hne
        · simp only [t', Function.update_self]
          rw [← cancel_mono ((T.functor.obj (f'.obj m ⊙ᵣ Z)).map (δᵣ g' n c)),
            ← cancel_mono (δᵣ (T.functor.obj (f'.obj m ⊙ᵣ Z)) (g'.obj n) c), Category.assoc,
            Category.assoc, translateFamily_actRight hT ho.2, ← Category.assoc (T.push _ _ _),
            push_comp_map]
          simp only [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id]
          rw [← map_comp_push, Category.assoc, push_actRight hT, hp]
        · simp only [t', Function.update_of_ne hne, hp]
      conv_lhs => rw [← e]
      simp [t']
  have hleft : IsLeftCompatible (A := A) f f' J v := by
    intro a m
    choose Ω ω hω using hΩ
    refine push_universal_ext hhom ih (hω _ _) (L _) τ (hinj _) fun Z n => ?_
    have hZ : ∀ (m : M₀), T.push (v m) (τ n) Z = translateFamily f f' g g' T h m Z n :=
      fun m => by rw [← hvh, translateFamily_transform hv]
    rw [← cancel_mono ((T.functor.map
        (δₗ f' a m ⊵ᵣ Z ≫ (middleAssocIso a (f'.obj m) Z).hom)).app (g'.obj n)),
      ← cancel_mono (δₗ (T.functor.flip.obj (g'.obj n)) a (f'.obj m ⊙ᵣ Z)), Category.assoc,
      Category.assoc, hZ, translateFamily_actLeft hf hf' hh.1 ho.1, ← app_comp_push]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← Category.assoc (a ⊴ₗ v m), ← push_comp_app, Category.assoc,
      ← NatTrans.comp_app_assoc (T.functor.map (μₗ f' a m ⊵ᵣ Z)), ← Functor.map_comp,
      ← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ,
      MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, push_actLeft hT, hZ]
  exact ⟨v, ⟨⟨hv, hleft⟩, hvh⟩, fun w hw => hu w ⟨hw.1.1, hw.2⟩⟩

end TensorCat.BalancedFunctor

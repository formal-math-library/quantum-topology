/-
The family made of a module family and an action family is balanced and commutes with the outer
actions.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BimoduleFamily

/-!
# Families made of module and action families

In the setting of `TensorCat.BalancedFunctor.existsUnique_bimoduleFamily`, the family
`TensorCat.BalancedFunctor.transform` of a module family and an action family is balanced
(`isBalancedFamily_transform`), and it commutes with the outer actions when the two families do
(`isOuterCompatible_transform`).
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
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
variable (T : BalancedFunctor k B M N K)
variable {M₀ : Type u} [Category.{v} M₀] [MonoidalRightAction B M₀]
  {f f' : M₀ ⥤ M} [f.RightLinear B] [f'.RightLinear B]
variable {N₀ : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀]
  {g g' : N₀ ⥤ N} [g.LeftLinear B] [g'.LeftLinear B]
variable {X : Center B} {v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ X.1}
  {t : ∀ n, X.1 ⊙ₗ g.obj n ⟶ g'.obj n}

/-- The family made of a module family and an action family is balanced. -/
theorem isBalancedFamily_transform (hv : IsModuleFamily f f' X v)
    (ht : IsActionFamily g g' X t) :
    T.IsBalancedFamily f f' g g' (T.transform f f' g g' v t) := by
  refine ⟨fun {m m'} s n => ?_, fun m {n n'} s => ?_, fun m d n => ?_⟩
  · simp only [transform, Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hv.1, Functor.map_comp, NatTrans.comp_app,
      Category.assoc, T.balancing_naturality_left_assoc, NatTrans.naturality]
  · simp only [transform, Category.assoc]
    rw [NatTrans.naturality_assoc, ← Category.assoc ((T.functor.obj _).map (g.map s)),
      T.balancing_naturality_right, Category.assoc, ← Functor.map_comp, ht.1, Functor.map_comp]
  · have q : (T.functor.map (αᵣ (f'.obj m) X.1 d).inv).app (g.obj n) ≫
        (T.balancing (f'.obj m) (X.1 ⊗ d) (g.obj n)).hom =
          (T.balancing (f'.obj m ⊙ᵣ X.1) d (g.obj n)).hom ≫
            (T.balancing (f'.obj m) X.1 (d ⊙ₗ g.obj n)).hom ≫
              (T.functor.obj (f'.obj m)).map (αₗ X.1 d (g.obj n)).inv := by
      rw [← cancel_mono ((T.functor.obj (f'.obj m)).map (αₗ X.1 d (g.obj n)).hom)]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
      rw [← T.pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    have e : v (m ⊙ᵣ d) ≫ δᵣ f' m d ⊵ᵣ X.1 = δᵣ f m d ≫ translate (v m) d := by
      simp [hv.2, ← MonoidalRightAction.comp_actionHomLeft]
    simp only [transform, Category.assoc]
    rw [NatTrans.naturality_assoc, ← T.balancing_naturality_left_assoc,
      T.balancing_naturality_right, ← NatTrans.comp_app_assoc, ← Functor.map_comp, e]
    simp only [translate, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% (T.pentagon (f'.obj m) d X.1 (g.obj n)),
      T.balancing_naturality_middle_assoc, reassoc_of% q, T.balancing_naturality_left_assoc,
      NatTrans.naturality_assoc,
      ← Category.assoc ((T.functor.obj (f'.obj m ⊙ᵣ X.1)).map (μₗ g d n)),
      T.balancing_naturality_right]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [← ht.2 d n]
    simp only [actSwap, Category.assoc]

variable [MonoidalLeftAction A M] [BimoduleCategory A B M] [MonoidalRightAction C N]
  [BimoduleCategory B C N] [MonoidalLeftAction A K] [MonoidalRightAction C K]
  [BimoduleCategory A C K] [∀ n : N, Functor.LeftLinear (T.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (T.functor.obj m) C]
  [MonoidalLeftAction A M₀] [f.LeftLinear A] [f'.LeftLinear A]
  [MonoidalRightAction C N₀] [g.RightLinear C] [g'.RightLinear C]

omit [f.RightLinear B] [f'.RightLinear B] [g.LeftLinear B] [g'.LeftLinear B]
  [MonoidalRightAction B M₀] [MonoidalLeftAction B N₀] in
/-- The family made of families commuting with the outer actions commutes with them. -/
theorem isOuterCompatible_transform (hT : T.IsBimoduleBalanced A C)
    (hv : IsLeftCompatible (A := A) f f' X v) (ht : IsRightCompatible (C := C) g g' X t) :
    T.IsOuterCompatible (A := A) (C := C) f f' g g' (T.transform f f' g g' v t) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hT
  have hn : ∀ (a : A) {y y' : M} (p : y ⟶ y') (b : N),
      (T.functor.map (a ⊴ₗ p)).app b ≫ δₗ (T.functor.flip.obj b) a y' =
        δₗ (T.functor.flip.obj b) a y ≫ a ⊴ₗ (T.functor.map p).app b :=
    fun a _ _ p b => δₗ_naturality_right (T.functor.flip.obj b) a p
  refine ⟨fun a m n => ?_, fun m n c => ?_⟩
  · have e : v (a ⊙ₗ m) ≫ δₗ f' a m ⊵ᵣ X.1 =
        δₗ f a m ≫ a ⊴ₗ v m ≫ (middleAssocIso a (f'.obj m) X.1).inv := by
      simp [hv a m, ← MonoidalRightAction.comp_actionHomLeft]
    simp only [transform, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [NatTrans.naturality_assoc, ← T.balancing_naturality_left_assoc, h1, reassoc_of% h4,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, e]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← NatTrans.comp_app_assoc (T.functor.map (middleAssocIso a (f'.obj m) X.1).inv),
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, reassoc_of% hn]
  · simp only [transform, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← Functor.map_comp_assoc, ht n c]
    simp only [Functor.map_comp, Category.assoc]
    rw [δᵣ_naturality_left, ← Category.assoc ((T.balancing _ _ _).hom),
      ← T.balancing_naturality_right, Category.assoc, ← NatTrans.naturality_assoc,
      reassoc_of% h5, reassoc_of% h2]

end TensorCat.BalancedFunctor

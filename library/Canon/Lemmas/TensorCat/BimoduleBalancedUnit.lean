/-
The functor `m ↦ F (m, 𝟙)` of a balanced functor of bimodule categories out of `M × D`, as
a bimodule functor.
-/
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The functor `m ↦ F (m, 𝟙)` is a bimodule functor

Let `M` be an `A`–`D`-bimodule category, `Q` another one, and `F : M × D → Q` a
`D`-balanced functor with left `A`-linear structures on the functors `F (-, n)` and right
`D`-linear structures on the functors `F (m, -)`, where `D` is the regular bimodule
category over itself. If `F` is a balanced functor of bimodule categories, then
`m ↦ F (m, 𝟙)` is a bimodule functor `M ⥤ Q`:

* its left lineator is that of `F (-, 𝟙)`;
* its right lineator `F (m ⊙ᵣ d, 𝟙) ≅ F (m, 𝟙) ⊙ᵣ d` is the balancing
  `F (m ⊙ᵣ d, 𝟙) ≅ F (m, d ⊗ 𝟙)`, followed by the unitors `d ⊗ 𝟙 ≅ 𝟙 ⊗ d` and the right
  lineator `F (m, 𝟙 ⊗ d) ≅ F (m, 𝟙) ⊙ᵣ d` (`TensorCat.BalancedFunctor.tensorUnitLineator`).

Each of the five compatibilities of `TensorCat.BalancedFunctor.IsBimoduleBalanced` is used.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace BalancedFunctor

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction D M] [BimoduleCategory A D M]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction A Q]
  [MonoidalRightAction D Q] [BimoduleCategory A D Q]
  (F : BalancedFunctor k D M D Q)
  [∀ n : D, Functor.LeftLinear (F.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) D]

/-- The comparison `F (m ⊙ᵣ d, 𝟙) ≅ F (m, 𝟙) ⊙ᵣ d` of a balanced functor `F : M × D → Q`
with right linear structures on the functors `F (m, -)`: the balancing
`F (m ⊙ᵣ d, 𝟙) ≅ F (m, d ⊗ 𝟙)`, the unitors `d ⊗ 𝟙 ≅ 𝟙 ⊗ d` and the right lineator
`F (m, 𝟙 ⊗ d) ≅ F (m, 𝟙) ⊙ᵣ d`. -/
def tensorUnitLineator (m : M) (d : D) :
    (F.functor.obj (m ⊙ᵣ d)).obj (𝟙_ D) ≅ (F.functor.obj m).obj (𝟙_ D) ⊙ᵣ d :=
  F.balancing m d (𝟙_ D) ≪≫ (F.functor.obj m).mapIso (ρ_ d ≪≫ (λ_ d).symm) ≪≫
    (Functor.RightLinear.μᵣIso (F.functor.obj m) (𝟙_ D) d).symm

/-- The comparison, written out. -/
theorem tensorUnitLineator_hom (m : M) (d : D) :
    (F.tensorUnitLineator m d).hom =
      (F.balancing m d (𝟙_ D)).hom ≫ (F.functor.obj m).map ((ρ_ d).hom ≫ (λ_ d).inv) ≫
        δᵣ (F.functor.obj m) (𝟙_ D) d :=
  rfl

omit [BimoduleCategory A D M] [BimoduleCategory A D Q]
  [∀ n : D, Functor.LeftLinear (F.functor.flip.obj n) A] in
/-- The comparison is natural in the acting object. -/
theorem tensorUnitLineator_naturality_right (m : M) {d d' : D} (g : d ⟶ d') :
    (F.functor.map (m ⊴ᵣ g)).app (𝟙_ D) ≫ (F.tensorUnitLineator m d').hom =
      (F.tensorUnitLineator m d).hom ≫ (F.functor.obj m).obj (𝟙_ D) ⊴ᵣ g := by
  have h₁ := F.balancing_naturality (𝟙 m) g (𝟙 (𝟙_ D))
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, Category.id_comp,
    NatTrans.id_app, MonoidalLeftAction.actionHom_id] at h₁
  have h₂ : (F.functor.obj m).map (g ▷ 𝟙_ D) ≫
        (F.functor.obj m).map ((ρ_ d').hom ≫ (λ_ d').inv) =
      (F.functor.obj m).map ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (F.functor.obj m).map (𝟙_ D ◁ g) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp
  have h₃ := δᵣ_naturality_right (F.functor.obj m) (𝟙_ D) g
  rw [tensorUnitLineator_hom, tensorUnitLineator_hom, reassoc_of% h₁]
  erw [reassoc_of% h₂, h₃]
  simp only [Category.assoc]

omit [BimoduleCategory A D M] [BimoduleCategory A D Q]
  [∀ n : D, Functor.LeftLinear (F.functor.flip.obj n) A] in
/-- The comparison is natural in the object of `M`, when the right lineators of `F` are. -/
theorem tensorUnitLineator_naturality_left
    (h : ∀ {m m' : M} (f : m ⟶ m') (n c : D),
      (F.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (F.functor.obj m') n c =
        δᵣ (F.functor.obj m) n c ≫ (F.functor.map f).app n ⊵ᵣ c)
    {m m' : M} (f : m ⟶ m') (d : D) :
    (F.functor.map (f ⊵ᵣ d)).app (𝟙_ D) ≫ (F.tensorUnitLineator m' d).hom =
      (F.tensorUnitLineator m d).hom ≫ (F.functor.map f).app (𝟙_ D) ⊵ᵣ d := by
  have h₁ := F.balancing_naturality f (𝟙 d) (𝟙 (𝟙_ D))
  simp only [MonoidalRightAction.actionHom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
    Category.comp_id] at h₁
  have h₂ := (F.functor.map f).naturality ((ρ_ d).hom ≫ (λ_ d).inv)
  have h₃ := h f (𝟙_ D) d
  rw [tensorUnitLineator_hom, tensorUnitLineator_hom, reassoc_of% h₁]
  erw [← reassoc_of% h₂, h₃]
  simp only [Category.assoc]

omit [BimoduleCategory A D M] [BimoduleCategory A D Q]
  [∀ n : D, Functor.LeftLinear (F.functor.flip.obj n) A] in
/-- The comparison at the unit object is given by the unitors of the two actions. -/
theorem tensorUnitLineator_unitality (m : M) :
    (F.tensorUnitLineator m (𝟙_ D)).hom ≫ (ρᵣ ((F.functor.obj m).obj (𝟙_ D))).hom =
      (F.functor.map (ρᵣ m).hom).app (𝟙_ D) := by
  have h₁ := F.triangle m (𝟙_ D)
  have h₂ := δᵣ_unitality_hom (C := D) (F.functor.obj m) (𝟙_ D)
  have h₃ : (F.functor.obj m).map ((ρ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).inv) = 𝟙 _ := by
    rw [← unitors_equal, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have h₄ : (λₗ[D] (𝟙_ D)).hom = (ρᵣ[D] (𝟙_ D)).hom := unitors_equal (C := D)
  rw [tensorUnitLineator_hom, h₃]
  erw [Category.id_comp]
  rw [Category.assoc, h₂, ← h₁, h₄]

omit [BimoduleCategory A D M] [BimoduleCategory A D Q]
  [∀ n : D, Functor.LeftLinear (F.functor.flip.obj n) A] in
/-- The comparison is compatible with the associators of the two right actions, when the
right lineators of `F` commute with the balancing. -/
theorem tensorUnitLineator_associativity
    (h : ∀ (m : M) (β n c : D),
      (F.balancing m β (n ⊙ᵣ c)).hom ≫
          (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
            δᵣ (F.functor.obj m) (β ⊙ₗ n) c =
        δᵣ (F.functor.obj (m ⊙ᵣ β)) n c ≫ (F.balancing m β n).hom ⊵ᵣ c)
    (m : M) (d d' : D) :
    (F.tensorUnitLineator m (d ⊗ d')).hom ≫ (αᵣ ((F.functor.obj m).obj (𝟙_ D)) d d').hom =
      (F.functor.map (αᵣ m d d').hom).app (𝟙_ D) ≫ (F.tensorUnitLineator (m ⊙ᵣ d) d').hom ≫
        (F.tensorUnitLineator m d).hom ⊵ᵣ d' := by
  have h₅ := h m d (𝟙_ D) d'
  have hp := F.pentagon m d d' (𝟙_ D)
  have hn := F.balancing_naturality (𝟙 m) (𝟙 d) ((ρ_ d').hom ≫ (λ_ d').inv)
  have ha := δᵣ_associativity (C := D) (F.functor.obj m) (𝟙_ D) d d'
  have hl := δᵣ_naturality_left (C := D) (F.functor.obj m) ((ρ_ d).hom ≫ (λ_ d).inv) d'
  have hm : (BimoduleCategory.middleAssocIso d (𝟙_ D) d' : (d ⊙ₗ 𝟙_ D) ⊙ᵣ d' ≅ _) =
      α_ d (𝟙_ D) d' := rfl
  simp only [tensorUnitLineator_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  simp only [hm, selfLeftAction_actionObj, selRightfAction_actionObj,
    selfLeftAction_actionHomRight, selRightfAction_actionHomLeft, selfLeftAction_actionAssocIso,
    selRightfAction_actionAssocIso_hom, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.id_actionHom,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h₅ hp hn ha hl ⊢
  rw [ha, ← reassoc_of% h₅, ← reassoc_of% hl, reassoc_of% hn, reassoc_of% hp]
  simp only [← Functor.map_comp_assoc]
  congr 3
  monoidal

/-- The comparison commutes with the left lineators of `F (-, 𝟙)` up to the middle
associators, when `F` is a balanced functor of bimodule categories. -/
theorem tensorUnitLineator_middle (hF : F.IsBimoduleBalanced A D) (a : A) (m : M) (d : D) :
    (F.functor.map (BimoduleCategory.middleAssocIso a m d).hom).app (𝟙_ D) ≫
        δₗ (F.functor.flip.obj (𝟙_ D)) a (m ⊙ᵣ d) ≫ a ⊴ₗ (F.tensorUnitLineator m d).hom =
      (F.tensorUnitLineator (a ⊙ₗ m) d).hom ≫ δₗ (F.functor.flip.obj (𝟙_ D)) a m ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj (𝟙_ D)) d).hom := by
  obtain ⟨h1, -, h3, h4, -⟩ := hF
  have e3 := h3 a m (𝟙_ D) d
  have e1 := h1 a m ((ρ_ d).hom ≫ (λ_ d).inv)
  have e4 := h4 a m d (𝟙_ D)
  simp only [tensorUnitLineator_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  simp only [selfLeftAction_actionObj, selRightfAction_actionObj] at e3 e1 e4 ⊢
  rw [← e3, reassoc_of% e1, reassoc_of% e4]

/-- The functor `m ↦ F (m, 𝟙)` of a balanced functor of bimodule categories
`F : M × D → Q`, as a bimodule functor from `M` to `Q`: its left lineators are those of
`F (-, 𝟙)` and its right lineators are the comparisons
`TensorCat.BalancedFunctor.tensorUnitLineator`. -/
@[reducible]
def tensorUnitBimoduleFunctor (hF : F.IsBimoduleBalanced A D) : BimoduleFunctor k A D M Q where
  toFunctor := F.functor.flip.obj (𝟙_ D)
  leftLinear := inferInstance
  rightLinear := rightLinearOfLineator _ (fun m d => F.tensorUnitLineator m d)
    (fun m _ _ g => F.tensorUnitLineator_naturality_right m g)
    (fun f d => F.tensorUnitLineator_naturality_left hF.2.1 f d)
    (fun m d d' => F.tensorUnitLineator_associativity hF.2.2.2.2 m d d')
    (fun m => F.tensorUnitLineator_unitality m)
  isRightExactLinear := F.isRightExactBilinear.2 (𝟙_ D)
  middle := F.tensorUnitLineator_middle hF

end BalancedFunctor

end TensorCat

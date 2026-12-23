/-
Pushing commutes with the outer actions of a bimodule balanced functor.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Push
import Canon.TensorCat.BimoduleBalanced

/-!
# Pushing and the outer actions

For a balanced functor of bimodule categories `T : M × N → K`, pushing along a central object
commutes with the left action on `M` and with the right action on `N`, up to the middle
associators (`TensorCat.BalancedFunctor.push_actLeft`, `push_actRight`).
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
variable {T : BalancedFunctor k B M N K} [∀ n : N, Functor.LeftLinear (T.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (T.functor.obj m) C]

omit [Preadditive M] in
/-- The middle associator is natural in the passenger. -/
@[reassoc]
theorem middle_hom_naturality_left (a : A) {m m' : M} (f : m ⟶ m') (d : B) :
    (a ⊴ₗ f) ⊵ᵣ d ≫ (middleAssocIso a m' d).hom =
      (middleAssocIso a m d).hom ≫ a ⊴ₗ (f ⊵ᵣ d) := by
  have h := middleAssocIso_hom_naturality (𝟙 a) f (𝟙 d)
  simpa using h

omit [Preadditive M] in
/-- The middle associator is natural in the acting object on the right. -/
@[reassoc]
theorem middle_hom_naturality_right (a : A) (m : M) {d d' : B} (g : d ⟶ d') :
    (a ⊙ₗ m) ⊴ᵣ g ≫ (middleAssocIso a m d').hom =
      (middleAssocIso a m d).hom ≫ a ⊴ₗ (m ⊴ᵣ g) := by
  have h := middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) g
  simpa using h

variable {X : Center B}

omit [Preadditive M] in
/-- Translating commutes with the left action. -/
theorem translate_actLeft (a : A) {x x' : M} (v : x ⟶ x' ⊙ᵣ X.1) (Z : B) :
    translate (a ⊴ₗ v ≫ (middleAssocIso a x' X.1).inv) Z ≫
        (middleAssocIso a x' Z).hom ⊵ᵣ X.1 ≫ (middleAssocIso a (x' ⊙ᵣ Z) X.1).hom =
      (middleAssocIso a x Z).hom ≫ a ⊴ₗ translate v Z := by
  have p1 : (αᵣ (a ⊙ₗ x') Z X.1).hom ≫ (middleAssocIso a x' Z).hom ⊵ᵣ X.1 ≫
      (middleAssocIso a (x' ⊙ᵣ Z) X.1).hom =
        (middleAssocIso a x' (Z ⊗ X.1)).hom ≫ a ⊴ₗ (αᵣ x' Z X.1).hom :=
    (pentagon_right a x' Z X.1).symm
  have p2 : (αᵣ (a ⊙ₗ x') X.1 Z).inv ≫ (middleAssocIso a x' (X.1 ⊗ Z)).hom =
      (middleAssocIso a x' X.1).hom ⊵ᵣ Z ≫ (middleAssocIso a (x' ⊙ᵣ X.1) Z).hom ≫
        a ⊴ₗ (αᵣ x' X.1 Z).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% (pentagon_right a x' X.1 Z)]
    simp
  simp only [translate, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp]
  rw [p1, middle_hom_naturality_right_assoc, reassoc_of% p2,
    MonoidalRightAction.inv_hom_actionHomLeft_assoc, middle_hom_naturality_left_assoc]

/-- Pushing commutes with the left action. -/
theorem push_actLeft (hT : T.IsBimoduleBalanced A C) (a : A) {x x' : M}
    (v : x ⟶ x' ⊙ᵣ X.1) {b b' : N} (t : X.1 ⊙ₗ b ⟶ b') (Z : B) :
    T.push (a ⊴ₗ v ≫ (middleAssocIso a x' X.1).inv) t Z ≫
        (T.functor.map (middleAssocIso a x' Z).hom).app b' ≫
          δₗ (T.functor.flip.obj b') a (x' ⊙ᵣ Z) =
      (T.functor.map (middleAssocIso a x Z).hom).app b ≫
        δₗ (T.functor.flip.obj b) a (x ⊙ᵣ Z) ≫ a ⊴ₗ T.push v t Z := by
  obtain ⟨h1, -, -, h4, -⟩ := hT
  have hn : ∀ {y y' : M} (p : y ⟶ y') (b : N),
      (T.functor.map (a ⊴ₗ p)).app b ≫ δₗ (T.functor.flip.obj b) a y' =
        δₗ (T.functor.flip.obj b) a y ≫ a ⊴ₗ (T.functor.map p).app b :=
    fun p b => δₗ_naturality_right (T.functor.flip.obj b) a p
  simp only [push, Category.assoc, NatTrans.naturality_assoc]
  rw [h1, ← T.balancing_naturality_left_assoc, reassoc_of% h4]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [translate_actLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    reassoc_of% hn]
  simp only [MonoidalLeftAction.actionHomRight_comp]

/-- Pushing commutes with the right action. -/
theorem push_actRight (hT : T.IsBimoduleBalanced A C) {x x' : M}
    (v : x ⟶ x' ⊙ᵣ X.1) {b b' : N} (t : X.1 ⊙ₗ b ⟶ b') (c : C) (Z : B) :
    T.push v ((middleAssocIso X.1 b c).inv ≫ t ⊵ᵣ c) Z ≫
        δᵣ (T.functor.obj (x' ⊙ᵣ Z)) b' c =
      δᵣ (T.functor.obj (x ⊙ᵣ Z)) b c ≫ T.push v t Z ⊵ᵣ c := by
  obtain ⟨-, h2, -, -, h5⟩ := hT
  simp only [push, Functor.map_comp, Category.assoc]
  rw [δᵣ_naturality_left, reassoc_of% h5, reassoc_of% h2]
  simp only [MonoidalRightAction.comp_actionHomLeft]

end TensorCat.BalancedFunctor

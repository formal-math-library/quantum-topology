/-
A balanced functor of bimodule categories followed by a bimodule functor.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctor
import Canon.TensorCat.RelativeDeligne

/-!
# Balanced functors of bimodule categories followed by bimodule functors

## Main statement

* `Published3.isBimoduleBalanced_postcomp`: a balanced functor that commutes with the outer actions,
  followed by a bimodule functor, commutes with them.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

theorem isBimoduleBalanced_postcomp {k : Type w} [Field k] {A B C : Type u} [Category.{v} A]
    [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B] [Category.{v} C]
    [MonoidalCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] {N : Type u}
    [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
    [MonoidalRightAction C N] [BimoduleCategory B C N] {P Q : Type u} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalLeftAction A P] [MonoidalRightAction C P]
    [BimoduleCategory A C P] [Category.{v} Q] [Preadditive Q] [Linear k Q]
    [MonoidalLeftAction A Q] [MonoidalRightAction C Q] [BimoduleCategory A C Q]
    (F : BalancedFunctor k B M N P) [∀ n : N, (F.functor.flip.obj n).LeftLinear A]
    [∀ m : M, (F.functor.obj m).RightLinear C] (hF : F.IsBimoduleBalanced A C)
    (H : BimoduleFunctor k A C P Q) :
    letI : ∀ n : N,
        ((F.postcomp H.toFunctor H.isRightExactLinear).functor.flip.obj n).LeftLinear A :=
      fun n => leftLinearComp (F.functor.flip.obj n) H.toFunctor
    letI : ∀ m : M, ((F.postcomp H.toFunctor H.isRightExactLinear).functor.obj m).RightLinear C :=
      fun m => rightLinearComp (F.functor.obj m) H.toFunctor
    (F.postcomp H.toFunctor H.isRightExactLinear).IsBimoduleBalanced A C := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hF
  refine ⟨fun a m n n' g => ?_, fun {m m'} f n c => ?_, fun a m n c => ?_, fun a m b n => ?_,
    fun m b n c => ?_⟩
  · change H.toFunctor.map ((F.functor.obj (a ⊙ₗ m)).map g) ≫
        H.toFunctor.map (δₗ (F.functor.flip.obj n') a m) ≫
          δₗ H.toFunctor a ((F.functor.obj m).obj n') =
      (H.toFunctor.map (δₗ (F.functor.flip.obj n) a m) ≫
          δₗ H.toFunctor a ((F.functor.obj m).obj n)) ≫
        a ⊴ₗ H.toFunctor.map ((F.functor.obj m).map g)
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, Category.assoc,
      δₗ_naturality_right]
    rfl
  · change H.toFunctor.map ((F.functor.map f).app (n ⊙ᵣ c)) ≫
        H.toFunctor.map (δᵣ (F.functor.obj m') n c) ≫
          δᵣ H.toFunctor ((F.functor.obj m').obj n) c =
      (H.toFunctor.map (δᵣ (F.functor.obj m) n c) ≫
          δᵣ H.toFunctor ((F.functor.obj m).obj n) c) ≫
        H.toFunctor.map ((F.functor.map f).app n) ⊵ᵣ c
    rw [← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, Category.assoc,
      δᵣ_naturality_left]
  · have h := H.middle a ((F.functor.obj m).obj n) c
    have h' := congrArg H.toFunctor.map (h₃ a m n c)
    have h'' := δᵣ_naturality_left H.toFunctor (δₗ (F.functor.flip.obj n) a m) c
    simp only [Functor.map_comp] at h'
    dsimp only [Functor.flip_obj_obj] at h''
    change (H.toFunctor.map (δₗ (F.functor.flip.obj (n ⊙ᵣ c)) a m) ≫
          δₗ H.toFunctor a ((F.functor.obj m).obj (n ⊙ᵣ c))) ≫
        a ⊴ₗ (H.toFunctor.map (δᵣ (F.functor.obj m) n c) ≫
          δᵣ H.toFunctor ((F.functor.obj m).obj n) c) =
      (H.toFunctor.map (δᵣ (F.functor.obj (a ⊙ₗ m)) n c) ≫
          δᵣ H.toFunctor ((F.functor.obj (a ⊙ₗ m)).obj n) c) ≫
        (H.toFunctor.map (δₗ (F.functor.flip.obj n) a m) ≫
            δₗ H.toFunctor a ((F.functor.obj m).obj n)) ⊵ᵣ c ≫
          (BimoduleCategory.middleAssocIso a
            (H.toFunctor.obj ((F.functor.obj m).obj n)) c).hom
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← δₗ_naturality_right_assoc, reassoc_of% h', h, reassoc_of% h'']
  · have h := congrArg H.toFunctor.map (h₄ a m b n)
    simp only [Functor.map_comp] at h
    change H.toFunctor.map (F.balancing (a ⊙ₗ m) b n).hom ≫
        H.toFunctor.map (δₗ (F.functor.flip.obj (b ⊙ₗ n)) a m) ≫
          δₗ H.toFunctor a ((F.functor.obj m).obj (b ⊙ₗ n)) =
      H.toFunctor.map ((F.functor.map (BimoduleCategory.middleAssocIso a m b).hom).app n) ≫
        (H.toFunctor.map (δₗ (F.functor.flip.obj n) a (m ⊙ᵣ b)) ≫
            δₗ H.toFunctor a ((F.functor.obj (m ⊙ᵣ b)).obj n)) ≫
          a ⊴ₗ H.toFunctor.map (F.balancing m b n).hom
    rw [reassoc_of% h, Category.assoc, δₗ_naturality_right]
    rfl
  · have h := congrArg H.toFunctor.map (h₅ m b n c)
    simp only [Functor.map_comp] at h
    change H.toFunctor.map (F.balancing m b (n ⊙ᵣ c)).hom ≫
        H.toFunctor.map ((F.functor.obj m).map (BimoduleCategory.middleAssocIso b n c).inv) ≫
          H.toFunctor.map (δᵣ (F.functor.obj m) (b ⊙ₗ n) c) ≫
            δᵣ H.toFunctor ((F.functor.obj m).obj (b ⊙ₗ n)) c =
      (H.toFunctor.map (δᵣ (F.functor.obj (m ⊙ᵣ b)) n c) ≫
          δᵣ H.toFunctor ((F.functor.obj (m ⊙ᵣ b)).obj n) c) ≫
        H.toFunctor.map (F.balancing m b n).hom ⊵ᵣ c
    rw [reassoc_of% h, Category.assoc, δᵣ_naturality_left]

end Published3

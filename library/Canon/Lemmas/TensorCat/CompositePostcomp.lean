/-
A composite of bimodule categories followed by an equivalence is a composite.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.TC.Composite

/-!
# Composites followed by an equivalence

* `TensorCat.FinBimodCat.Composite.postcomp`: if `P` is the composite of `M` and `N` and
  `G : P → P'` is an equivalence of bimodule categories, then `P'` is the composite of `M`
  and `N`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- A composite followed by an equivalence of bimodule categories. -/
def Composite.postcomp (c : Composite M N P) (G : P ⟶ P') (hG : G.toFunctor.IsEquivalence) :
    Composite M N P' :=
  letI : ∀ n : N.carrier, Functor.LeftLinear
      ((c.functor.postcomp G.toFunctor G.isRightExactLinear).functor.flip.obj n) A.carrier :=
    fun n => leftLinearComp (c.functor.functor.flip.obj n) G.toFunctor
  letI : ∀ m : M.carrier, Functor.RightLinear
      ((c.functor.postcomp G.toFunctor G.isRightExactLinear).functor.obj m) C.carrier :=
    fun m => rightLinearComp (c.functor.functor.obj m) G.toFunctor
  { functor := c.functor.postcomp G.toFunctor G.isRightExactLinear
    isRelativeDeligneProduct :=
      c.isRelativeDeligneProduct.postcomp_of_isEquivalence G.toFunctor G.isRightExactLinear
    leftLinear := inferInstance
    rightLinear := inferInstance
    isBimoduleBalanced := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := c.isBimoduleBalanced
      let F := c.functor.functor
      refine ⟨fun a m n n' g => ?_, fun {m m'} f n γ => ?_, fun a m n γ => ?_,
        fun a m β n => ?_, fun m β n γ => ?_⟩
      · have h := congrArg G.toFunctor.map (h₁ a m g)
        simp only [Functor.map_comp] at h
        change G.toFunctor.map ((F.obj (a ⊙ₗ m)).map g) ≫
            G.toFunctor.map (δₗ (F.flip.obj n') a m) ≫
              δₗ G.toFunctor a ((F.obj m).obj n') =
          (G.toFunctor.map (δₗ (F.flip.obj n) a m) ≫ δₗ G.toFunctor a ((F.obj m).obj n)) ≫
            a ⊴ₗ G.toFunctor.map ((F.obj m).map g)
        rw [reassoc_of% h, δₗ_naturality_right, Category.assoc]
        rfl
      · have h := congrArg G.toFunctor.map (h₂ f n γ)
        simp only [Functor.map_comp] at h
        change G.toFunctor.map ((F.map f).app (n ⊙ᵣ γ)) ≫
            G.toFunctor.map (δᵣ (F.obj m') n γ) ≫ δᵣ G.toFunctor ((F.obj m').obj n) γ =
          (G.toFunctor.map (δᵣ (F.obj m) n γ) ≫ δᵣ G.toFunctor ((F.obj m).obj n) γ) ≫
            G.toFunctor.map ((F.map f).app n) ⊵ᵣ γ
        rw [reassoc_of% h, δᵣ_naturality_left, Category.assoc]
      · have h := congrArg G.toFunctor.map (h₃ a m n γ)
        simp only [Functor.map_comp] at h
        have hm := G.middle a ((F.obj m).obj n) γ
        change (G.toFunctor.map (δₗ (F.flip.obj (n ⊙ᵣ γ)) a m) ≫
              δₗ G.toFunctor a ((F.obj m).obj (n ⊙ᵣ γ))) ≫
            a ⊴ₗ (G.toFunctor.map (δᵣ (F.obj m) n γ) ≫ δᵣ G.toFunctor ((F.obj m).obj n) γ) =
          (G.toFunctor.map (δᵣ (F.obj (a ⊙ₗ m)) n γ) ≫
              δᵣ G.toFunctor ((F.obj (a ⊙ₗ m)).obj n) γ) ≫
            (G.toFunctor.map (δₗ (F.flip.obj n) a m) ≫
                δₗ G.toFunctor a ((F.obj m).obj n)) ⊵ᵣ γ ≫
              (BimoduleCategory.middleAssocIso a (G.toFunctor.obj ((F.obj m).obj n)) γ).hom
        simp only [MonoidalLeftAction.actionHomRight_comp,
          MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        rw [← δₗ_naturality_right_assoc, reassoc_of% h, hm]
        erw [δᵣ_naturality_left_assoc]
        rfl
      · have h := congrArg G.toFunctor.map (h₄ a m β n)
        simp only [Functor.map_comp] at h
        change G.toFunctor.map (c.functor.balancing (a ⊙ₗ m) β n).hom ≫
            G.toFunctor.map (δₗ (F.flip.obj (β ⊙ₗ n)) a m) ≫
              δₗ G.toFunctor a ((F.obj m).obj (β ⊙ₗ n)) =
          G.toFunctor.map ((F.map (BimoduleCategory.middleAssocIso a m β).hom).app n) ≫
            (G.toFunctor.map (δₗ (F.flip.obj n) a (m ⊙ᵣ β)) ≫
              δₗ G.toFunctor a ((F.obj (m ⊙ᵣ β)).obj n)) ≫
              a ⊴ₗ G.toFunctor.map (c.functor.balancing m β n).hom
        rw [reassoc_of% h, Category.assoc, δₗ_naturality_right]
        rfl
      · have h := congrArg G.toFunctor.map (h₅ m β n γ)
        simp only [Functor.map_comp] at h
        change G.toFunctor.map (c.functor.balancing m β (n ⊙ᵣ γ)).hom ≫
            G.toFunctor.map ((F.obj m).map (BimoduleCategory.middleAssocIso β n γ).inv) ≫
              G.toFunctor.map (δᵣ (F.obj m) (β ⊙ₗ n) γ) ≫
                δᵣ G.toFunctor ((F.obj m).obj (β ⊙ₗ n)) γ =
          (G.toFunctor.map (δᵣ (F.obj (m ⊙ᵣ β)) n γ) ≫
              δᵣ G.toFunctor ((F.obj (m ⊙ᵣ β)).obj n) γ) ≫
            G.toFunctor.map (c.functor.balancing m β n).hom ⊵ᵣ γ
        rw [reassoc_of% h, δᵣ_naturality_left, Category.assoc] }

end FinBimodCat

end TensorCat

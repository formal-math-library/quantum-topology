import Canon.Lemmas.PrTensor.PrComparison
import Canon.TensorCat.BimoduleFunctor

/-!
# Bimodule functors between locally presentable categories

A bimodule functor of `CategoryTheory.Pr` is cocontinuous and has lineators `a ⊙ F m ⟶ F (a ⊙ m)`;
a bimodule functor of `TensorCat` is right exact and has lineators in the other direction. Between
locally presentable bimodule categories the first ones are exactly the second ones that preserve
small colimits: `SharedLemmasB.bimoduleFunctorEquiv`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
  Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

namespace SharedLemmasB

attribute [local instance] PrTensorLemmas.bimoduleCategoryOfBimoduleAction

section Middle

variable {A B M N : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [Category N] [MonoidalLeftAction A N] [MonoidalRightAction B N]

/-- The compatibility of the two lineators of a functor with middle associators, read for the
lineators or for their inverses. -/
theorem lineator_middle_iff (F : M ⥤ N) [F.LeftLinear A] [F.RightLinear B] (a : A) (m : M) (b : B)
    (s : (a ⊙ₗ m) ⊙ᵣ b ⟶ a ⊙ₗ (m ⊙ᵣ b)) (t : (a ⊙ₗ F.obj m) ⊙ᵣ b ⟶ a ⊙ₗ (F.obj m ⊙ᵣ b)) :
    F.map s ≫ δₗ F a (m ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F m b = δᵣ F (a ⊙ₗ m) b ≫ δₗ F a m ⊵ᵣ b ≫ t ↔
      μₗ F a m ⊵ᵣ b ≫ μᵣ F (a ⊙ₗ m) b ≫ F.map s = t ≫ a ⊴ₗ μᵣ F m b ≫ μₗ F a (m ⊙ᵣ b) := by
  let P : (a ⊙ₗ F.obj m) ⊙ᵣ b ≅ F.obj ((a ⊙ₗ m) ⊙ᵣ b) :=
    { hom := μₗ F a m ⊵ᵣ b ≫ μᵣ F (a ⊙ₗ m) b
      inv := δᵣ F (a ⊙ₗ m) b ≫ δₗ F a m ⊵ᵣ b
      hom_inv_id := by simp [← MonoidalRightAction.comp_actionHomLeft]
      inv_hom_id := by simp [← MonoidalRightAction.comp_actionHomLeft_assoc] }
  let Q : a ⊙ₗ (F.obj m ⊙ᵣ b) ≅ F.obj (a ⊙ₗ (m ⊙ᵣ b)) :=
    { hom := a ⊴ₗ μᵣ F m b ≫ μₗ F a (m ⊙ᵣ b)
      inv := δₗ F a (m ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F m b
      hom_inv_id := by simp [← MonoidalLeftAction.actionHomRight_comp]
      inv_hom_id := by simp [← MonoidalLeftAction.actionHomRight_comp_assoc] }
  have h : F.map s ≫ Q.inv = P.inv ≫ t ↔ P.hom ≫ F.map s = t ≫ Q.hom := by
    rw [Iso.comp_inv_eq, ← Iso.eq_inv_comp, Category.assoc]
  simpa [P, Q] using h

end Middle

variable {k : Type w} [Field k] {A B M N : Pr.{w, v, u} k} [MonoidalCategory A]
  [Pr.IsTensorCategory k A] [MonoidalCategory B] [Pr.IsTensorCategory k B]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [Pr.BimoduleCategory A B M]
  [MonoidalLeftAction A N] [MonoidalRightAction B N] [Pr.BimoduleCategory A B N]

variable (A B M N) in
/-- **Bimodule functors.** Between locally presentable bimodule categories the bimodule functors
of `CategoryTheory.Pr` are the bimodule functors of `TensorCat` that preserve small colimits: the
same functor with the same lineators. -/
def bimoduleFunctorEquiv : Pr.BimoduleFunctor A B M N ≃
    {F : TensorCat.BimoduleFunctor k A.carrier B.carrier M.carrier N.carrier //
      PreservesColimitsOfSize.{v, v} F.toFunctor} where
  toFun F := ⟨{ toFunctor := F.functor
                isRightExactLinear := ⟨F.additive, F.linear, inferInstance⟩
                middle := fun a m b => (lineator_middle_iff F.functor a m b _ _).2
                  (F.μ_middleAssoc a m b) }, F.preservesColimits⟩
  invFun F :=
    { functor := F.1.toFunctor
      additive := F.1.isRightExactLinear.1
      linear := F.1.isRightExactLinear.2.1
      preservesColimits := F.2
      leftLinear := F.1.leftLinear
      rightLinear := F.1.rightLinear
      μ_middleAssoc := fun a m b =>
        letI := F.1.leftLinear
        letI := F.1.rightLinear
        (lineator_middle_iff F.1.toFunctor a m b _ _).1 (F.1.middle a m b) }
  left_inv _ := rfl
  right_inv _ := rfl

end SharedLemmasB

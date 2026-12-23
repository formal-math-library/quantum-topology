import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Moving both evaluations of a dual past an object

Let `e : V ⊗ A ≅ B ⊗ V` in a pivotal category and let `h : Bᘁ ⊗ V ⟶ V ⊗ Aᘁ` carry the evaluation
of `A` to that of `B` through `e`. Then, closed along `V`, it also carries the evaluation on the
other side, given by the pivotal isomorphism, to the one of `B`
(`CategoryTheory.PivotalCategoryB.rightPartialTrace_crossed_evaluation`). This is the planar
identity that makes a crossing functor pivotal
(`CategoryTheory.PivotalCategoryB.rightPartialTrace_crossed_dual`).
-/

universe v u

noncomputable section

namespace CategoryTheory.PivotalCategoryB

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- Closed along `V`, the crossed second evaluation of `A` is the second evaluation of `B`, when
the loop of `V` commutes with every object. -/
theorem rightPartialTrace_crossed_evaluation {V A B : C}
    (hV : ∀ Z : C, (λ_ Z).inv ≫ (η_ V (Vᘁ : C) ≫ ε_ (Vᘁ : C) V) ▷ Z ≫ (λ_ Z).hom =
      (ρ_ Z).inv ≫ Z ◁ (η_ V (Vᘁ : C) ≫ ε_ (Vᘁ : C) V) ≫ (ρ_ Z).hom)
    (e : V ⊗ A ≅ B ⊗ V)
    (h : (Bᘁ : C) ⊗ V ⟶ V ⊗ (Aᘁ : C))
    (H : h ▷ A ≫ (α_ V (Aᘁ : C) A).hom ≫ V ◁ ε_ A (Aᘁ : C) ≫ (ρ_ V).hom =
      (α_ (Bᘁ : C) V A).hom ≫ (Bᘁ : C) ◁ e.hom ≫ (α_ (Bᘁ : C) B V).inv ≫
        ε_ B (Bᘁ : C) ▷ V ≫ (λ_ V).hom) :
    Pivotal.rightPartialTrace V (Vᘁ : C)
        ((α_ B (Bᘁ : C) V).hom ≫ B ◁ h ≫ (α_ B V (Aᘁ : C)).inv ≫ e.inv ▷ (Aᘁ : C) ≫
          (α_ V A (Aᘁ : C)).hom ≫ V ◁ ε_ (Aᘁ : C) A ≫ (ρ_ V).hom ≫ (λ_ V).inv) =
      Pivotal.rightPartialTrace V (Vᘁ : C) (ε_ (Bᘁ : C) B ▷ V) := by
  let R : (Vᘁ : C) ⊗ (Bᘁ : C) ⟶ (Aᘁ : C) ⊗ (Vᘁ : C) :=
    𝟙 _ ⊗≫ ((Vᘁ : C) ⊗ (Bᘁ : C)) ◁ η_ V (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ h ▷ (Vᘁ : C) ⊗≫
      ε_ V (Vᘁ : C) ▷ ((Aᘁ : C) ⊗ (Vᘁ : C)) ⊗≫ 𝟙 _
  have hR : R = Pivotal.rightMate (V ⊗ A) ((Aᘁ : C) ⊗ (Vᘁ : C)) (B ⊗ V)
      ((Vᘁ : C) ⊗ (Bᘁ : C)) e.hom := by
    apply CenterInduction.eq_rightMate_of_evaluation
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
    dsimp only [R]
    calc _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (Bᘁ : C) ◁ η_ V (Vᘁ : C) ▷ V ▷ A ⊗≫
          (Vᘁ : C) ◁ h ▷ (Vᘁ : C) ▷ V ▷ A ⊗≫
          (ε_ V (Vᘁ : C) ▷ (((Aᘁ : C) ⊗ ((Vᘁ : C) ⊗ V)) ⊗ A) ≫
            𝟙_ C ◁ (((Aᘁ : C) ◁ ε_ V (Vᘁ : C)) ▷ A)) ⊗≫ ε_ A (Aᘁ : C) := by monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (Bᘁ : C) ◁ η_ V (Vᘁ : C) ▷ V ▷ A ⊗≫
          (Vᘁ : C) ◁ (h ▷ ((Vᘁ : C) ⊗ V) ≫ (V ⊗ (Aᘁ : C)) ◁ ε_ V (Vᘁ : C)) ▷ A ⊗≫
          ε_ V (Vᘁ : C) ▷ ((Aᘁ : C) ⊗ A) ⊗≫ ε_ A (Aᘁ : C) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (Bᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ▷ A ⊗≫
          (Vᘁ : C) ◁ h ▷ A ⊗≫
          (ε_ V (Vᘁ : C) ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (h ▷ A ≫ (α_ V (Aᘁ : C) A).hom ≫ V ◁ ε_ A (Aᘁ : C) ≫
          (ρ_ V).hom) ⊗≫ ε_ V (Vᘁ : C) := by
        rw [ExactPairing.evaluation_coevaluation'', ← whisker_exchange]; monoidal
      _ = _ := by rw [H]; monoidal
  have hagree := matesAgree_of_matesAgree_id
    (matesAgree_id_tensor (A := V) (A' := (Vᘁ : C)) (B := A) (B' := (Aᘁ : C))
      (CenterInduction.matesAgree_id _ _) (CenterInduction.matesAgree_id _ _))
    (matesAgree_id_tensor (A := B) (A' := (Bᘁ : C)) (B := V) (B' := (Vᘁ : C))
      (CenterInduction.matesAgree_id _ _) (CenterInduction.matesAgree_id _ _)) e.hom
  have hL := Pivotal.leftMate_evaluation (V ⊗ A) ((Aᘁ : C) ⊗ (Vᘁ : C)) (B ⊗ V)
      ((Vᘁ : C) ⊗ (Bᘁ : C)) e.hom
  rw [← hagree, ← hR, ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation] at hL
  have hZ : 𝟙 (Bᘁ : C) ⊗≫ η_ V (Vᘁ : C) ▷ (Bᘁ : C) ⊗≫ V ◁ R ⊗≫
        𝟙 (V ⊗ (Aᘁ : C) ⊗ (Vᘁ : C)) =
      𝟙 (Bᘁ : C) ⊗≫ (Bᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ h ▷ (Vᘁ : C) ⊗≫
        𝟙 (V ⊗ (Aᘁ : C) ⊗ (Vᘁ : C)) := by
    dsimp only [R]
    calc _ = 𝟙 _ ⊗≫ (η_ V (Vᘁ : C) ▷ ((Bᘁ : C) ⊗ 𝟙_ C) ≫
          (V ⊗ (Vᘁ : C)) ◁ ((Bᘁ : C) ◁ η_ V (Vᘁ : C))) ⊗≫ V ◁ (Vᘁ : C) ◁ h ▷ (Vᘁ : C) ⊗≫
          V ◁ ε_ V (Vᘁ : C) ▷ ((Aᘁ : C) ⊗ (Vᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫
          (η_ V (Vᘁ : C) ▷ (((Bᘁ : C) ⊗ V) ⊗ (Vᘁ : C)) ≫ (V ⊗ (Vᘁ : C)) ◁ (h ▷ (Vᘁ : C))) ⊗≫
          V ◁ ε_ V (Vᘁ : C) ▷ ((Aᘁ : C) ⊗ (Vᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ h ▷ (Vᘁ : C) ⊗≫
          (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ▷ ((Aᘁ : C) ⊗ (Vᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  dsimp only [Pivotal.rightPartialTrace]
  calc _ = 𝟙 _ ⊗≫ B ◁ (𝟙 (Bᘁ : C) ⊗≫ (Bᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ h ▷ (Vᘁ : C) ⊗≫
        𝟙 (V ⊗ (Aᘁ : C) ⊗ (Vᘁ : C))) ⊗≫
        e.inv ▷ ((Aᘁ : C) ⊗ (Vᘁ : C)) ⊗≫ V ◁ ε_ (Aᘁ : C) A ▷ (Vᘁ : C) ⊗≫
        ε_ (Vᘁ : C) V ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B ◁ η_ V (Vᘁ : C) ▷ (Bᘁ : C) ⊗≫
        ((B ⊗ V) ◁ R ≫ e.inv ▷ ((Aᘁ : C) ⊗ (Vᘁ : C))) ⊗≫ V ◁ ε_ (Aᘁ : C) A ▷ (Vᘁ : C) ⊗≫
        ε_ (Vᘁ : C) V ⊗≫ 𝟙 _ := by rw [← hZ]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ η_ V (Vᘁ : C) ▷ (Bᘁ : C) ⊗≫ e.inv ▷ ((Vᘁ : C) ⊗ (Bᘁ : C)) ⊗≫
        ((V ⊗ A) ◁ R ≫ 𝟙 ((V ⊗ A) ⊗ (Aᘁ : C) ⊗ (Vᘁ : C)) ⊗≫ V ◁ ε_ (Aᘁ : C) A ▷ (Vᘁ : C) ⊗≫
          ε_ (Vᘁ : C) V) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ η_ V (Vᘁ : C) ▷ (Bᘁ : C) ⊗≫
        (e.inv ≫ e.hom) ▷ ((Vᘁ : C) ⊗ (Bᘁ : C)) ⊗≫
          B ◁ ε_ (Vᘁ : C) V ▷ (Bᘁ : C) ⊗≫ ε_ (Bᘁ : C) B ⊗≫ 𝟙 _ := by rw [hL]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((λ_ (Bᘁ : C)).inv ≫ (η_ V (Vᘁ : C) ≫ ε_ (Vᘁ : C) V) ▷ (Bᘁ : C) ≫
          (λ_ (Bᘁ : C)).hom) ⊗≫ ε_ (Bᘁ : C) B ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ ((B ⊗ (Bᘁ : C)) ◁ η_ V (Vᘁ : C)) ⊗≫
          ((B ⊗ (Bᘁ : C)) ◁ ε_ (Vᘁ : C) V ≫ ε_ (Bᘁ : C) B ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [hV]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Let `e : V ⊗ A ≅ B ⊗ V` and `e' : V ⊗ Aᘁ ≅ B' ⊗ V`, and let `εT : B' ⊗ B ⟶ 𝟙` and
`εT' : B ⊗ B' ⟶ 𝟙` lie, past `V`, over the two evaluations of `A`. If `φ : Bᘁ ⟶ B'` turns `εT`
into the evaluation of `B`, then, closed along `V`, it turns `εT'` into the second evaluation of
`B`. -/
theorem rightPartialTrace_crossed_dual {V A B B' : C}
    (hV : ∀ Z : C, (λ_ Z).inv ≫ (η_ V (Vᘁ : C) ≫ ε_ (Vᘁ : C) V) ▷ Z ≫ (λ_ Z).hom =
      (ρ_ Z).inv ≫ Z ◁ (η_ V (Vᘁ : C) ≫ ε_ (Vᘁ : C) V) ≫ (ρ_ Z).hom)
    (e : V ⊗ A ≅ B ⊗ V) (e' : V ⊗ (Aᘁ : C) ≅ B' ⊗ V) (φ : (Bᘁ : C) ⟶ B')
    (εT : B' ⊗ B ⟶ 𝟙_ C) (εT' : B ⊗ B' ⟶ 𝟙_ C) (hφ : ε_ B (Bᘁ : C) = φ ▷ B ≫ εT)
    (h1 : εT ▷ V = (α_ B' B V).hom ≫ B' ◁ e.inv ≫ (α_ B' V A).inv ≫ e'.inv ▷ A ≫
      (α_ V (Aᘁ : C) A).hom ≫ V ◁ ε_ A (Aᘁ : C) ≫ (ρ_ V).hom ≫ (λ_ V).inv)
    (h2 : εT' ▷ V = (α_ B B' V).hom ≫ B ◁ e'.inv ≫ (α_ B V (Aᘁ : C)).inv ≫
      e.inv ▷ (Aᘁ : C) ≫ (α_ V A (Aᘁ : C)).hom ≫ V ◁ ε_ (Aᘁ : C) A ≫ (ρ_ V).hom ≫
        (λ_ V).inv) :
    Pivotal.rightPartialTrace V (Vᘁ : C) ((B ◁ φ ≫ εT') ▷ V) =
      Pivotal.rightPartialTrace V (Vᘁ : C) (ε_ (Bᘁ : C) B ▷ V) := by
  refine Eq.trans ?_ (rightPartialTrace_crossed_evaluation hV e (φ ▷ V ≫ e'.inv) ?_)
  · rw [comp_whiskerRight, h2]
    refine congrArg (Pivotal.rightPartialTrace V (Vᘁ : C)) ?_
    monoidal
  · rw [hφ, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h1]
    symm
    calc _ = 𝟙 _ ⊗≫ ((Bᘁ : C) ◁ e.hom ≫ φ ▷ (B ⊗ V)) ⊗≫ B' ◁ e.inv ⊗≫
          e'.inv ▷ A ⊗≫ V ◁ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ φ ▷ (V ⊗ A) ⊗≫ B' ◁ (e.hom ≫ e.inv) ⊗≫
          e'.inv ▷ A ⊗≫ V ◁ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal

end CategoryTheory.PivotalCategoryB

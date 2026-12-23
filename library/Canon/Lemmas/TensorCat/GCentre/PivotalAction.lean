import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.CrossedEvaluation
import Canon.Lemmas.TensorCat.GCentre.Pivotal
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.TensorCat.PivotalFunctor

/-!
# The action on the `G`-centre is pivotal

`Grading.Crossing.isPivotalFunctor`: in a pivotal graded category with anchors, the functor by
which `g` acts on the `G`-centre respects the duals and the pivotal isomorphisms, when some
object of degree `g` has an invertible loop for the pivotal pairings.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.Crossing

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
  {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
  (a : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A morphism from a tensor product of crossed objects to the unit that is a morphism of the
action, whiskered with an object of the degree of the action. -/
theorem map_comp_unit_whiskerRight (g : G) (W : C) (hW : γ.component g W) (P Q : γ.GCentre)
    (f : P ⊗ Q ⟶ 𝟙_ γ.GCentre) :
    ((μIso a cr g P Q).hom ≫ (functor a cr g).map f ≫ (εIso a cr g).inv).f ▷ W =
      (tensorE ((cr g P).e W hW) ((cr g Q).e W hW)).inv ≫ W ◁ f.f ≫ (unitE W).hom := by
  have h := (isOver_μIso a cr g P Q).comp ((isOver_map a cr g f).comp
    (IsOver.inv (f := Iso.refl (𝟙_ γ.GCentre)) (isOver_εIso a cr g)))
  simp only [Iso.refl_inv, Category.comp_id, Category.id_comp] at h
  exact (Iso.eq_inv_comp _).2 (h W hW)

section

attribute [local instance] GCentre.rightRigid GCentre.pivotal PivotalCategoryB.leftDualPairing

/-- The functor by which `g` acts is pivotal. -/
theorem isPivotalFunctor (g : G) (W : C) (hW : γ.component g W) (r : k) (hr : r ≠ 0)
    (hloop : Pivotal.rightTrace W (Wᘁ : C) (𝟙 W) = r • 𝟙 (𝟙_ C)) :
    letI := monoidal a cr g
    IsPivotalFunctor (functor a cr g) := by
  let _ := monoidal a cr g
  have hl : η_ W (Wᘁ : C) ≫ ε_ (Wᘁ : C) W = r • 𝟙 (𝟙_ C) := by
    simpa [Pivotal.rightTrace] using hloop
  have hcomm : ∀ Z : C, (λ_ Z).inv ≫ (η_ W (Wᘁ : C) ≫ ε_ (Wᘁ : C) W) ▷ Z ≫ (λ_ Z).hom =
      (ρ_ Z).inv ≫ Z ◁ (η_ W (Wᘁ : C) ≫ ε_ (Wᘁ : C) W) ≫ (ρ_ Z).hom := fun Z => by
    rw [hl]
    simp
  have hcancel : ∀ {P Q : C} (f f' : P ⟶ Q), Pivotal.rightPartialTrace W (Wᘁ : C) (f ▷ W) =
      Pivotal.rightPartialTrace W (Wᘁ : C) (f' ▷ W) → f = f' := by
    intro P Q f f' hff
    have key : ∀ x : P ⟶ Q, Pivotal.rightPartialTrace W (Wᘁ : C) (x ▷ W) = r • x := fun x => by
      rw [← tensorHom_id x W, Pivotal.rightPartialTrace_tensorHom, hloop]
      simp
    rw [key, key] at hff
    exact smul_right_injective _ hr hff
  intro A
  let B := (functor a cr g).obj A
  let B' := (functor a cr g).obj (Aᘁ : γ.GCentre)
  let pT : ExactPairing B B' := Functor.Monoidal.mapExactPairing (functor a cr g) A (Aᘁ : γ.GCentre)
  let φ := rightDualIso pT (HasRightDual.exact (X := B))
  have hφ : φ.hom ▷ B ≫ ε_ B (Bᘁ : γ.GCentre) =
      @ExactPairing.evaluation _ _ _ B B' pT :=
    Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation pT (HasRightDual.exact (X := B))
  have hψ : ε_ B (Bᘁ : γ.GCentre) = φ.inv ▷ B ≫ @ExactPairing.evaluation _ _ _ B B' pT := by
    rw [← hφ, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  refine ⟨φ.hom, hφ, ?_⟩
  suffices key : (B ◁ φ.inv ≫ μ (functor a cr g) A (Aᘁ : γ.GCentre) ≫
      (functor a cr g).map ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : γ.GCentre) ≫
        ε_ (Aᘁ : γ.GCentre) ((Aᘁ : γ.GCentre)ᘁ : γ.GCentre)) ≫
        Functor.OplaxMonoidal.η (functor a cr g)) =
      (PivotalCategoryB.pivotalIso B).hom ▷ (Bᘁ : γ.GCentre) ≫
        ε_ (Bᘁ : γ.GCentre) ((Bᘁ : γ.GCentre)ᘁ : γ.GCentre) by
    rw [← key, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine GCentre.hom_ext (hcancel _ _ ?_)
  let e := (cr g A).e W hW
  let e' := (cr g (Aᘁ : γ.GCentre)).e W hW
  let εT : B'.1 ⊗ B.1 ⟶ 𝟙_ C := (μ (functor a cr g) (Aᘁ : γ.GCentre) A ≫
    (functor a cr g).map (ε_ A (Aᘁ : γ.GCentre)) ≫ Functor.OplaxMonoidal.η (functor a cr g)).f
  let εT' : B.1 ⊗ B'.1 ⟶ 𝟙_ C := (μ (functor a cr g) A (Aᘁ : γ.GCentre) ≫
    (functor a cr g).map ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : γ.GCentre) ≫
      ε_ (Aᘁ : γ.GCentre) ((Aᘁ : γ.GCentre)ᘁ : γ.GCentre)) ≫
        Functor.OplaxMonoidal.η (functor a cr g)).f
  have hψf : ε_ B.1 (B.1ᘁ : C) = φ.inv.f ▷ B.1 ≫ εT :=
    congrArg (fun t => t.f) hψ
  refine PivotalCategoryB.rightPartialTrace_crossed_dual hcomm e e' φ.inv.f εT εT' hψf ?_ ?_
  · refine (map_comp_unit_whiskerRight a cr g W hW _ _ _).trans ?_
    simp only [unitE, Iso.trans_hom, Iso.symm_hom, tensorE_inv, Category.assoc]
    rfl
  · refine (map_comp_unit_whiskerRight a cr g W hW _ _ _).trans ?_
    simp only [unitE, Iso.trans_hom, Iso.symm_hom, tensorE_inv, Category.assoc]
    rfl

end

end TensorCat.Grading.Crossing

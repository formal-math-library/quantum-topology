import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalProjection
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim

/-!
# The trace of the local projection

For a commutative algebra with trivial twist and a self-duality given by its multiplication, the
unit component of the local projection on `Z` is the closure of the double braiding of `Z` with
the algebra. So it vanishes only where the Hopf link of `Z` with the algebra does.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon

universe w v u

namespace FreeModule

open CentralAlgebra

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q]
  [RightRigidCategory Q] [RibbonCategory Q] {A : Q} [MonObj A] [IsCommMonObj A]

omit [MonObj A] [IsCommMonObj A] in
/-- Closing a factor with trivial twist by a self-duality whose evaluation is symmetric. -/
theorem rightPartialTrace_eq_pairing (p : ExactPairing A A)
    (hθ : (RibbonCategory.twist A).hom = 𝟙 A) (hβ : (β_ A A).hom ≫ p.evaluation' = p.evaluation')
    {X : Q} (g : X ⊗ A ⟶ X ⊗ A) :
    rightPartialTrace A g = (ρ_ X).inv ≫ X ◁ p.coevaluation' ≫ (α_ X A A).inv ≫ g ▷ A ≫
      (α_ X A A).hom ≫ X ◁ p.evaluation' ≫ (ρ_ X).hom := by
  set r := (rightDualIso (HasRightDual.exact : ExactPairing A (Aᘁ : Q)) p).hom
  have h1 : p.coevaluation' = η_ A (Aᘁ : Q) ≫ A ◁ r :=
    (coevaluation_comp_rightDualIso_hom HasRightDual.exact p).symm
  have h2 : r ▷ A ≫ p.evaluation' = ε_ A (Aᘁ : Q) :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact p
  have h3 : pivotalEvaluation A = A ◁ r ≫ p.evaluation' := by
    rw [pivotalEvaluation_eq, hθ, id_whiskerRight, Category.id_comp, ← h2,
      ← BraidedCategory.braiding_naturality_right_assoc, hβ]
  rw [rightPartialTrace, h1, h3]
  calc _ = 𝟙 _ ⊗≫ X ◁ η_ A (Aᘁ : Q) ⊗≫ (g ▷ (Aᘁ : Q) ≫ (X ⊗ A) ◁ r) ⊗≫
        X ◁ p.evaluation' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The unit component of the local projection is a closed double braiding. -/
theorem localProjection_unit_component (p : ExactPairing A A)
    (hθ : (RibbonCategory.twist A).hom = 𝟙 A) {t : A ⟶ 𝟙_ Q}
    (hp : p.evaluation' = μ[A] ≫ t) (Δ : A ⟶ A ⊗ A)
    (hr : μ[A] ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A])
    (hd : η[A] ≫ Δ = p.coevaluation') (Z : Q) :
    (ρ_ Z).inv ≫ Z ◁ η[A] ≫ (localProjection Δ hr Z).map ≫ Z ◁ t ≫ (ρ_ Z).hom =
      rightPartialTrace A (monodromy Z A) := by
  rw [rightPartialTrace_eq_pairing p hθ (by rw [hp, IsCommMonObj.mul_comm_assoc]), ← hd, hp]
  simp [localProjection, average]
  rfl

/-- Where the local projection vanishes, so does the Hopf link with the algebra. -/
theorem hopfLinkScalar_eq_zero_of_localProjection_eq_zero {k : Type w} [Field k] [Preadditive Q]
    [Linear k Q] [MonoidalPreadditive Q] [MonoidalLinear k Q] [HasScalarEnd_o k (𝟙_ Q)]
    (p : ExactPairing A A) (hθ : (RibbonCategory.twist A).hom = 𝟙 A) {t : A ⟶ 𝟙_ Q}
    (hp : p.evaluation' = μ[A] ≫ t) (Δ : A ⟶ A ⊗ A)
    (hr : μ[A] ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A])
    (hd : η[A] ≫ Δ = p.coevaluation') (Z : Q) (h : (localProjection Δ hr Z).map = 0) :
    hopfLinkScalar k Z A = 0 := by
  have h0 := localProjection_unit_component p hθ hp Δ hr hd Z
  rw [h, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero] at h0
  rw [hopfLinkScalar, catTrace_tensor_eq, ← h0, ← zero_smul k (𝟙 Z), catTrace_smul, zero_smul]
  exact (endScalar_eq_iff (k := k)).2 (by simp)

end FreeModule

end Canon

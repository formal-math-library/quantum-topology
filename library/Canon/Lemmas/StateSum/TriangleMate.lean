/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.StateSum.Rotation
import Canon.Lemmas.StateSum.TriangleAction

/-!
# States of triangles and their mates

The vectors and covectors of a triangle whose vertices come in another order are those in the
standard order, bent along a side. The mate of a morphism to or from a product is this morphism,
bent along all three sides.

## Main results

* `StateSum.vec012_eq`, `StateSum.vec021_eq`, `StateSum.vec102_eq`: the vectors, and likewise for
  the covectors.
* `StateSum.TraceDual.rightMate_eq_bendL`, `StateSum.TraceDual.rightMate_eq_unbendR`: the mates.
-/

open CategoryTheory MonoidalCategory CenterInduction Pivotal

universe w v u

namespace StateSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

section Vectors

variable {J : Type*} (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (a b c : J) (i : I₀)

theorem vec012_eq : vec012 S S' D B B' a b c i = B a b c i := by
  change 𝟙 _ ≫ B a b c i ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp

theorem covec012_eq : covec012 S S' D B B' a b c i = B' a b c i := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ B' a b c i ≫ 𝟙 _ = _
  simp

theorem vec021_eq : vec021 S S' D B B' a b c i = (D a).symm.unbendL (B' a b c i) := by
  change (D a).symm.unbendL ((𝟙 _ ⊗ₘ 𝟙 _) ≫ B' a b c i ≫ 𝟙 _) = _
  simp

theorem covec021_eq : covec021 S S' D B B' a b c i = (D a).symm.bendL (B a b c i) := by
  change (D a).symm.bendL (𝟙 _ ≫ B a b c i ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
  simp

theorem vec102_eq : vec102 S S' D B B' a b c i = (D c).symm.unbendR (B' a b c i) := by
  change (D c).symm.unbendR ((𝟙 _ ⊗ₘ 𝟙 _) ≫ B' a b c i ≫ 𝟙 _) = _
  simp

theorem covec102_eq : covec102 S S' D B B' a b c i = (D c).symm.bendR (B a b c i) := by
  change (D c).symm.bendR (𝟙 _ ≫ B a b c i ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
  simp

end Vectors

namespace TraceDual

variable {A A' P P' Q Q' : C} (DA : TraceDual tr A A') (DP : TraceDual tr P P')
  (DQ : TraceDual tr Q Q')

/-- The mate of a morphism into a product is bent along three sides. -/
theorem rightMate_eq_bendL (f : A' ⟶ Q' ⊗ P') :
    letI := DA.symm.exactPairing; letI := DP.symm.exactPairing; letI := DQ.symm.exactPairing
    rightMate A' A (Q' ⊗ P') (P ⊗ Q) f = DP.bendL (DA.unbendR (DQ.bendL f)) := by
  let _ := DA.symm.exactPairing
  let _ := DP.symm.exactPairing
  let _ := DQ.symm.exactPairing
  refine (eq_rightMate_of_coevaluation _ _ _ _ _ _ ?_).symm
  rw [ExactPairing.tensor_coevaluation]
  have h := EdgeObjects.coevaluation_transpose DA DP DQ f
  change (DQ.η' ⊗≫ (Q' ◁ DP.η') ▷ Q ⊗≫ 𝟙 ((Q' ⊗ P') ⊗ P ⊗ Q)) ≫ _ = DA.η' ≫ _
  calc _ = DQ.η' ⊗≫ Q' ◁ DP.η' ▷ Q ⊗≫ (Q' ⊗ P') ◁ DP.bendL (DA.unbendR (DQ.bendL f)) := by
        monoidal
    _ = _ := by rw [h]; monoidal

/-- The mate of a morphism from a product is bent along three sides. -/
theorem rightMate_eq_unbendR (f : Q' ⊗ P' ⟶ A') :
    letI := DA.symm.exactPairing; letI := DP.symm.exactPairing; letI := DQ.symm.exactPairing
    rightMate (Q' ⊗ P') (P ⊗ Q) A' A f = DQ.unbendR (DA.bendL (DP.unbendR f)) := by
  let _ := DA.symm.exactPairing
  let _ := DP.symm.exactPairing
  let _ := DQ.symm.exactPairing
  refine (eq_rightMate_of_evaluation _ _ _ _ _ _ ?_).symm
  have hQ := DQ.symm_bendR_unbendR (DA.bendL (DP.unbendR f))
  have hP := DP.symm_bendR_unbendR f
  rw [ExactPairing.tensor_evaluation]
  change DQ.unbendR (DA.bendL (DP.unbendR f)) ▷ _ ≫ (𝟙 _ ⊗≫ P ◁ DQ.ε' ▷ P' ⊗≫ DP.ε') =
    A ◁ f ≫ DA.ε'
  calc _ = 𝟙 _ ⊗≫ DQ.symm.bendR (DQ.unbendR (DA.bendL (DP.unbendR f))) ▷ P' ⊗≫ DP.ε' := by
        change _ = 𝟙 _ ⊗≫ (DQ.unbendR (DA.bendL (DP.unbendR f)) ▷ Q' ≫ (α_ _ _ _).hom ≫
          P ◁ DQ.ε' ≫ (ρ_ P).hom) ▷ P' ⊗≫ DP.ε'
        monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ DP.unbendR f ≫ (α_ A A' P).inv ≫ DA.ε' ▷ P ≫ (λ_ P).hom) ▷ P' ⊗≫ DP.ε' := by
        rw [hQ]
        rfl
    _ = 𝟙 _ ⊗≫ A ◁ DP.unbendR f ▷ P' ⊗≫ (DA.ε' ▷ (P ⊗ P') ≫ 𝟙_ C ◁ DP.ε') ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ DP.symm.bendR (DP.unbendR f) ⊗≫ DA.ε' := by
        rw [← whisker_exchange]
        change _ = 𝟙 _ ⊗≫ A ◁ (DP.unbendR f ▷ P' ≫ (α_ _ _ _).hom ≫ A' ◁ DP.ε' ≫ (ρ_ A').hom) ⊗≫
          DA.ε'
        monoidal
    _ = _ := by
        rw [hP]
        monoidal

end TraceDual

end StateSum

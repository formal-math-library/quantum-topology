/-
The bends and the pairing of the vectors of two opposite triangles.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJSymmetry
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJVertices

/-!
# The vectors of opposite triangles

Let `X, X'`, `Y, Y'`, `Z, Z'` be two-sided duals compatible with the pivotal structure, the
objects of the edges of a triangle and of their reversals. A vector `φ : 𝟙 ⟶ X ⊗ (Z ⊗ Y)` of the
triangle splits to `Y' ⟶ X ⊗ Z`, a vector `ψ : 𝟙 ⟶ Z' ⊗ (X' ⊗ Y')` of the opposite one merges to
`X ⊗ Z ⟶ Y'`, and the value of the composite at `Y'` is the pairing of the theta graph.

## Main definitions

* `CategoryTheory.PivotalCategoryB.turnVector`: the cyclic map of vectors with three legs.
* `CategoryTheory.PivotalCategoryB.splitEquiv`, `CategoryTheory.PivotalCategoryB.mergeEquiv`:
  the two bends.
* `ModifiedTrace.IsPairwiseAmbidextrous.theta_turnRight`,
  `ModifiedTrace.IsPairwiseAmbidextrous.theta_turnLeft`: the pairing cut at the two other edges.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The first leg of a vector carried round to the last place. -/
def turnVector {A B D : C} (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) : 𝟙_ C ⟶ B ⊗ (D ⊗ A) :=
  rotateLast A (B ⊗ D) x ≫ (α_ B D A).hom

/-- The turn may be computed with any compatible two-sided dual. -/
theorem rotateFirst_eq_turnVector {A B D : C} {A' : C} [ExactPairing A A'] [ExactPairing A' A]
    (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A)) (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    Pivotal.rotateFirst A' x = turnVector x :=
  rotateFirst_eq_rotateLast A' hA x

/-- Three turns give the vector back. -/
theorem turnVector_three {A B D : C} (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    turnVector (turnVector (turnVector x)) = x := by
  have h : ∀ Q : C, Pivotal.MatesAgree Q (Qᘁ : C) Q (Qᘁ : C) (𝟙 Q) := fun Q =>
    CenterInduction.matesAgree_id Q (Qᘁ : C)
  rw [← rotateFirst_eq_turnVector (h A), ← rotateFirst_eq_turnVector (h B),
    ← rotateFirst_eq_turnVector (h D)]
  exact rotateFirst_rotateFirst_rotateFirst (Aᘁ : C) (Bᘁ : C) (Dᘁ : C) (h A) (h B) (h D) x

variable [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The turn as a linear equivalence. -/
noncomputable def turnEquiv (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] {A B D : C} :
    (𝟙_ C ⟶ A ⊗ (B ⊗ D)) ≃ₗ[k] (𝟙_ C ⟶ B ⊗ (D ⊗ A)) where
  toFun := turnVector
  map_add' x y := by
    simp only [← rotateFirst_eq_turnVector (A' := (Aᘁ : C)) (CenterInduction.matesAgree_id A _)]
    exact Pivotal.rotateFirst_add _ x y
  map_smul' c x := by
    simp only [← rotateFirst_eq_turnVector (A' := (Aᘁ : C)) (CenterInduction.matesAgree_id A _)]
    exact Pivotal.rotateFirst_smul _ c x
  invFun x := turnVector (turnVector x)
  left_inv x := turnVector_three x
  right_inv x := turnVector_three x

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The vectors with three legs as the splittings at the last leg. -/
noncomputable def splitEquiv (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] {A B D : C}
    (D' : C) [ExactPairing D' D] : (𝟙_ C ⟶ A ⊗ (B ⊗ D)) ≃ₗ[k] (D' ⟶ A ⊗ B) where
  toFun x := Pivotal.splitLast D' x
  map_add' x y := by simp [Pivotal.splitLast]
  map_smul' c x := by simp [Pivotal.splitLast]
  invFun f := η_ D' D ≫ f ▷ D ≫ (α_ A B D).hom
  left_inv x := by
    dsimp only [Pivotal.splitLast]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ D' D ≫ (x ≫ (α_ A B D).inv) ▷ (D' ⊗ D)) ⊗≫
            (A ⊗ B) ◁ (ε_ D' D ▷ D) ⊗≫ 𝟙 _ := by monoidal
      _ = x ⊗≫ (A ⊗ B) ◁ (D ◁ η_ D' D ⊗≫ ε_ D' D ▷ D) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  right_inv f := by
    dsimp only [Pivotal.splitLast]
    calc
      _ = 𝟙 _ ⊗≫ η_ D' D ▷ D' ⊗≫ (f ▷ (D ⊗ D') ≫ (A ⊗ B) ◁ ε_ D' D) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ D' D ▷ D' ⊗≫ D' ◁ ε_ D' D) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Bending the right output down, linearly. -/
noncomputable def lowerEquiv (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    {A B N : C} (B' : C) [ExactPairing B B'] : (A ⊗ B ⟶ N) ≃ₗ[k] (A ⟶ N ⊗ B') where
  toFun f := tensorRightHomEquiv A B B' N f
  map_add' f g := by simp [tensorRightHomEquiv]
  map_smul' c f := by simp [tensorRightHomEquiv]
  invFun f := (tensorRightHomEquiv A B B' N).symm f
  left_inv f := Equiv.symm_apply_apply _ f
  right_inv f := Equiv.apply_symm_apply _ f

/-- The vectors of the opposite triangle as the mergings at its middle leg. -/
noncomputable def mergeEquiv (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    {X X' Y' Z Z' : C} [ExactPairing X X'] [ExactPairing Z Z'] :
    (𝟙_ C ⟶ Z' ⊗ (X' ⊗ Y')) ≃ₗ[k] (X ⊗ Z ⟶ Y') :=
  ((turnEquiv k).trans (turnEquiv k)).trans ((splitEquiv k X).trans (lowerEquiv k Z').symm)

/-- The merge as bends. -/
theorem mergeEquiv_apply {X X' Y' Z Z' : C} [ExactPairing X X'] [ExactPairing Z Z']
    (ψ : 𝟙_ C ⟶ Z' ⊗ (X' ⊗ Y')) :
    mergeEquiv k (X := X) (Z := Z) ψ = (tensorRightHomEquiv X Z Z' Y').symm
      (Pivotal.splitLast X (turnVector (turnVector ψ))) :=
  rfl

variable {X X' Y Y' Z Z' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y] [ExactPairing Z Z'] [ExactPairing Z' Z]

omit [ExactPairing Z' Z] in
/-- The merge is the merge at the left leg of the vector turned once. -/
theorem mergeEquiv_eq_lowerLeft (hX : Pivotal.MatesAgree X' X X' (X'ᘁ : C) (𝟙 X'))
    (ψ : 𝟙_ C ⟶ Z' ⊗ (X' ⊗ Y')) :
    mergeEquiv k (X := X) (Z := Z) ψ =
      (tensorLeftHomEquiv Z X' X Y').symm (Pivotal.splitLast Z (turnVector ψ)) := by
  rw [mergeEquiv_apply, Pivotal.lower_splitLast X Z, rotateFirst_eq_turnVector hX]

end CategoryTheory.PivotalCategoryB

namespace ModifiedTrace

open PivotalCategoryB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

variable (h : IsPairwiseAmbidextrous k A d) {X X' Y Y' Z Z' : C} [ExactPairing X X']
  [ExactPairing X' X] [ExactPairing Y Y'] [ExactPairing Y' Y] [ExactPairing Z Z']
  [ExactPairing Z' Z] (φ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)) (ψ : 𝟙_ C ⟶ Z' ⊗ (X' ⊗ Y'))

include h in
omit [ExactPairing X' X] [ExactPairing Y Y'] in
/-- The theta graph of two opposite triangles cut at the first edge. -/
theorem IsPairwiseAmbidextrous.theta_turnRight (hX : A X) (hY : A Y')
    (hZ : Pivotal.MatesAgree Z Z' Z (Zᘁ : C) (𝟙 Z)) :
    d Y' * endScalar k (Pivotal.splitLast Y' φ ≫ mergeEquiv k (X := X) (Z := Z) ψ) =
      d X * endScalar k (Pivotal.splitLast X (turnVector (turnVector ψ)) ≫
        mergeEquiv k (X := Y') (Z := Z') (turnVector φ)) := by
  rw [← h.key_right hX hY, ← Pivotal.rightPartialTrace_eq_of_matesAgree Z Z' _ hZ,
    Pivotal.rightPartialTrace_comp_eq, mergeEquiv_apply, Equiv.apply_symm_apply,
    mergeEquiv_apply, turnVector_three]

include h in
omit [ExactPairing Y Y'] [ExactPairing Z' Z] in
/-- The theta graph of two opposite triangles cut at the third edge. -/
theorem IsPairwiseAmbidextrous.theta_turnLeft (hY : A Y') (hZ : A Z)
    (hX : Pivotal.MatesAgree X X' X (Xᘁ : C) (𝟙 X))
    (hX' : Pivotal.MatesAgree X' X X' (X'ᘁ : C) (𝟙 X')) :
    d Y' * endScalar k (Pivotal.splitLast Y' φ ≫ mergeEquiv k (X := X) (Z := Z) ψ) =
      d Z * endScalar k (Pivotal.splitLast Z (turnVector ψ) ≫
        mergeEquiv k (X := X') (Z := Y') (turnVector (turnVector φ))) := by
  rw [← h.key_left hZ hY, ← Pivotal.leftPartialTrace_eq_of_matesAgree X X' _ hX,
    Pivotal.leftPartialTrace_comp_eq, mergeEquiv_eq_lowerLeft hX', Equiv.apply_symm_apply,
    mergeEquiv_apply, turnVector_three, Pivotal.lower_splitLast X' Y',
    rotateFirst_eq_turnVector hX]

end ModifiedTrace

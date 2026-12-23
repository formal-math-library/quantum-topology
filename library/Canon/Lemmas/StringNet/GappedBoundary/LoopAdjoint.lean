/-
The adjoint of a loop at a vertex of the Levin-Wen model with boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.PulledCorner
import Canon.Lemmas.TensorCat.GappedBoundary.Rotation
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.Stability.Tower
import Canon.Lemmas.TensorCat.UnitaryModuleDagger

/-!
# The adjoint of a loop at a vertex

The spins at a vertex have the pairing `tr (η ≫ ξ†)`. The adjoint of a loop inserted at a corner is
the loop of the dual colour inserted there, with the daggers of the morphisms at the edges rotated
past the loop.

* `StringNet.adjPair`, `StringNet.boundaryAdjPair`: these morphisms.
* `StringNet.boundaryPairing_boundaryLoopMap`, `StringNet.bulkPairing_bulkLoopMap`: the adjoint.
-/

universe v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C]

/-- The morphisms at a bulk edge that carry the adjoint of a loop: the daggers of those that carry
the loop, rotated past it. The scalar `μ` compares the dagger of the cup of the loop with its
cap. -/
def adjPair (μ : ℂ) {s x x' : C} : ∀ q : EdgeSides,
    (x' ⟶ pulled q s x) × (pulled q s x ⟶ x') →
      (x ⟶ pulled q (sᘁ : C) x') × (pulled q (sᘁ : C) x' ⟶ x)
  | .left, r => (rotInLeft (dagger r.1), rotOutLeft (dagger r.2))
  | .right, r => (μ⁻¹ • rotInRight (dagger r.1), μ • rotOutRight (dagger r.2))
  | .both, r => (μ⁻¹ • rotInBoth (dagger r.1), μ • rotOutBoth (dagger r.2))
  | .away, r => (dagger r.1, dagger r.2)

section Boundary

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M]

/-- The morphisms at a boundary edge that carry the adjoint of a loop. -/
def boundaryAdjPair {s : C} {m m' : M} : ∀ b : Bool,
    (m' ⟶ boundaryPulled b s m) × (boundaryPulled b s m ⟶ m') →
      (m ⟶ boundaryPulled b (sᘁ : C) m') × (boundaryPulled b (sᘁ : C) m' ⟶ m)
  | true, r => (rotIn (dagger r.1), rotOut (dagger r.2))
  | false, r => (dagger r.1, dagger r.2)

variable (Θ : ModuleTrace ℂ C M)

/-- The trace of one spin at a boundary vertex times the adjoint of another. -/
def boundaryPairing (split : Bool) {x : C} {m n : M} (ξ η : boundarySpin ℂ split x m n) : ℂ :=
  match split, ξ, η with
  | true, (ξ : m ⟶ x ⊙ₗ n), (η : m ⟶ x ⊙ₗ n) => Θ.tr m (η ≫ dagger ξ)
  | false, (ξ : x ⊙ₗ m ⟶ n), (η : x ⊙ₗ m ⟶ n) => Θ.tr (x ⊙ₗ m) (η ≫ dagger ξ)

variable [IsUnitaryFusion C] [IsUnitaryModuleCategory C M] {s x x' : C} {m n m' n' : M}

/-- The adjoint of a loop on the left of a bulk edge that leaves the boundary. -/
private theorem adjoint_out_left (i : m' ⟶ s ⊙ₗ m) (p : s ⊗ x ⟶ x') (e : n ⟶ n')
    (ξ : m ⟶ x ⊙ₗ n) (η : m' ⟶ x' ⊙ₗ n') :
    Θ.tr m' (η ≫ dagger (i ≫ (s ⊴ₗ ξ ≫ (αₗ s x n).inv) ≫ (p ⊙ₗₘ e))) =
      Θ.tr m ((rotIn (dagger i) ≫ ((sᘁ : C) ⊴ₗ η ≫ (αₗ (sᘁ : C) x' n').inv) ≫
        (rotOutLeft (dagger p) ⊙ₗₘ dagger e)) ≫ dagger ξ) := by
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHom,
    IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso_inv, Category.assoc]
  exact tr_out_left Θ (dagger i) η (dagger p) (dagger e) (dagger ξ)

/-- The adjoint of a loop on the left of a bulk edge that comes into the boundary. -/
private theorem adjoint_in_left (i : x' ⟶ s ⊗ x) (e : m' ⟶ m) (p : s ⊙ₗ n ⟶ n')
    (ξ : x ⊙ₗ m ⟶ n) (η : x' ⊙ₗ m' ⟶ n') :
    Θ.tr (x' ⊙ₗ m') (η ≫ dagger ((i ⊙ₗₘ e) ≫ ((αₗ s x m).hom ≫ s ⊴ₗ ξ) ≫ p)) =
      Θ.tr (x ⊙ₗ m) (((rotInLeft (dagger i) ⊙ₗₘ dagger e) ≫
        ((αₗ (sᘁ : C) x' m').hom ≫ (sᘁ : C) ⊴ₗ η) ≫ rotOut (dagger p)) ≫ dagger ξ) := by
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHom,
    IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso, Category.assoc]
  exact tr_in_left Θ (dagger i) (dagger e) η (dagger p) (dagger ξ)

variable {μ : ℂ} (hμ : dagger (pivotalCoevaluation s) = μ • ε_ s (sᘁ : C))
  (hμ' : dagger (ε_ s (sᘁ : C)) = μ⁻¹ • pivotalCoevaluation s)

include hμ in
/-- The dagger of the cup of a loop is a multiple of the cap. -/
theorem dagger_actCup (n : M) :
    dagger (actCup (pivotalCoevaluation s) n) = μ • actCap (ε_ s (sᘁ : C)) n := by
  simp only [actCup, actCap, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, hμ,
    IsUnitaryModuleCategory.dagger_actionAssocIso, ActionLinear.smul_actionHomLeft,
    dagger_inv_of_dagger_hom _ (IsUnitaryModuleCategory.dagger_actionUnitIso (C := C) n),
    Linear.comp_smul, Linear.smul_comp, Category.assoc]

include hμ' in
/-- The dagger of the cap of a loop is a multiple of the cup. -/
theorem dagger_actCap (n : M) :
    dagger (actCap (ε_ s (sᘁ : C)) n) = μ⁻¹ • actCup (pivotalCoevaluation s) n := by
  simp only [actCup, actCap, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, hμ',
    IsUnitaryModuleCategory.dagger_actionAssocIso_inv, ActionLinear.smul_actionHomLeft,
    IsUnitaryModuleCategory.dagger_actionUnitIso (C := C) n,
    Linear.comp_smul, Linear.smul_comp, Category.assoc]

include hμ in
/-- The adjoint of a loop on the right of a bulk edge that leaves the boundary. -/
private theorem adjoint_out_right (i : m' ⟶ m) (p : x ⊗ (sᘁ : C) ⟶ x') (g : s ⊙ₗ n ⟶ n')
    (ξ : m ⟶ x ⊙ₗ n) (η : m' ⟶ x' ⊙ₗ n') :
    Θ.tr m' (η ≫ dagger (i ≫ (ξ ≫ x ⊴ₗ actCup (pivotalCoevaluation s) n ≫
        (αₗ x (sᘁ : C) (s ⊙ₗ n)).inv) ≫ (p ⊙ₗₘ g))) =
      Θ.tr m ((dagger i ≫ (η ≫ x' ⊴ₗ actCup (pivotalCoevaluation (sᘁ : C)) n' ≫
        (αₗ x' ((sᘁ : C)ᘁ : C) ((sᘁ : C) ⊙ₗ n')).inv) ≫
          ((μ • rotOutRight (dagger p)) ⊙ₗₘ rotOut (dagger g))) ≫ dagger ξ) := by
  have h := actCup_comp_rotOut (dagger p) (dagger g)
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHom,
    IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso_inv, dagger_actCup hμ, Category.assoc,
    ActionLinear.smul_actionHom, ActionLinear.actionHomRight_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul]
  rw [reassoc_of% h, Θ.tr_comm (dagger i)]
  simp only [Category.assoc]

include hμ' in
/-- The adjoint of a loop on the right of a bulk edge that comes into the boundary. -/
private theorem adjoint_in_right (i : x' ⟶ x ⊗ (sᘁ : C)) (g : m' ⟶ s ⊙ₗ m) (p : n ⟶ n')
    (ξ : x ⊙ₗ m ⟶ n) (η : x' ⊙ₗ m' ⟶ n') :
    Θ.tr (x' ⊙ₗ m') (η ≫ dagger ((i ⊙ₗₘ g) ≫ (((αₗ x (sᘁ : C) (s ⊙ₗ m)).hom ≫
        x ⊴ₗ actCap (ε_ s (sᘁ : C)) m) ≫ ξ) ≫ p)) =
      Θ.tr (x ⊙ₗ m) ((((μ⁻¹ • rotInRight (dagger i)) ⊙ₗₘ rotIn (dagger g)) ≫
        (((αₗ x' ((sᘁ : C)ᘁ : C) ((sᘁ : C) ⊙ₗ m')).hom ≫
          x' ⊴ₗ actCap (ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C)) m') ≫ η) ≫ dagger p) ≫ dagger ξ) := by
  have h := rotIn_comp_actCap (dagger i) (dagger g)
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHom,
    IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso, dagger_actCap hμ', Category.assoc,
    ActionLinear.smul_actionHom, ActionLinear.actionHomRight_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul]
  rw [reassoc_of% h, ← Category.assoc (dagger p), ← Category.assoc η, Θ.tr_comm]
  simp only [Category.assoc]

include hμ in
/-- The adjoint of a loop on both sides of a bulk edge that leaves the boundary. -/
private theorem adjoint_out_both (i : m' ⟶ s ⊙ₗ m) (p : s ⊗ (x ⊗ (sᘁ : C)) ⟶ x')
    (g : s ⊙ₗ n ⟶ n') (ξ : m ⟶ x ⊙ₗ n) (η : m' ⟶ x' ⊙ₗ n') :
    Θ.tr m' (η ≫ dagger (i ≫ (s ⊴ₗ (ξ ≫ x ⊴ₗ actCup (pivotalCoevaluation s) n ≫
        (αₗ x (sᘁ : C) (s ⊙ₗ n)).inv) ≫ (αₗ s (x ⊗ (sᘁ : C)) (s ⊙ₗ n)).inv) ≫ (p ⊙ₗₘ g))) =
      Θ.tr m ((rotIn (dagger i) ≫ ((sᘁ : C) ⊴ₗ (η ≫ x' ⊴ₗ actCup (pivotalCoevaluation (sᘁ : C)) n' ≫
        (αₗ x' ((sᘁ : C)ᘁ : C) ((sᘁ : C) ⊙ₗ n')).inv) ≫
          (αₗ (sᘁ : C) (x' ⊗ ((sᘁ : C)ᘁ : C)) ((sᘁ : C) ⊙ₗ n')).inv) ≫
          ((μ • rotOutBoth (dagger p)) ⊙ₗₘ rotOut (dagger g))) ≫ dagger ξ) := by
  have h := actCup_comp_rotOut (rotOutLeft (dagger p)) (dagger g)
  have h' := assoc_actCup (pivotalCoevaluation (sᘁ : C)) (sᘁ : C) x' n'
  rw [adjoint_out_left]
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso_inv, dagger_actCup hμ, Category.assoc,
    ActionLinear.smul_actionHom, ActionLinear.actionHomRight_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul]
  rw [← reassoc_of% h, rotOutBoth, comp_actionHom, actionHomRight_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h']

include hμ' in
/-- The adjoint of a loop on both sides of a bulk edge that comes into the boundary. -/
private theorem adjoint_in_both (i : x' ⟶ s ⊗ (x ⊗ (sᘁ : C))) (g : m' ⟶ s ⊙ₗ m)
    (p : s ⊙ₗ n ⟶ n') (ξ : x ⊙ₗ m ⟶ n) (η : x' ⊙ₗ m' ⟶ n') :
    Θ.tr (x' ⊙ₗ m') (η ≫ dagger ((i ⊙ₗₘ g) ≫ ((αₗ s (x ⊗ (sᘁ : C)) (s ⊙ₗ m)).hom ≫
        s ⊴ₗ (((αₗ x (sᘁ : C) (s ⊙ₗ m)).hom ≫ x ⊴ₗ actCap (ε_ s (sᘁ : C)) m) ≫ ξ)) ≫ p)) =
      Θ.tr (x ⊙ₗ m) ((((μ⁻¹ • rotInBoth (dagger i)) ⊙ₗₘ rotIn (dagger g)) ≫
        ((αₗ (sᘁ : C) (x' ⊗ ((sᘁ : C)ᘁ : C)) ((sᘁ : C) ⊙ₗ m')).hom ≫
          (sᘁ : C) ⊴ₗ (((αₗ x' ((sᘁ : C)ᘁ : C) ((sᘁ : C) ⊙ₗ m')).hom ≫
            x' ⊴ₗ actCap (ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C)) m') ≫ η)) ≫ rotOut (dagger p)) ≫
              dagger ξ) := by
  have h := rotIn_comp_actCap (rotInLeft (dagger i)) (dagger g)
  have h' := assoc_actCap (ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C)) (sᘁ : C) x' m'
  have hc := Θ.tr_comm ((rotInLeft (dagger i) ⊙ₗₘ dagger g) ≫ (αₗ (sᘁ : C) x' m').hom ≫
    (sᘁ : C) ⊴ₗ η ≫ rotOut (dagger p) ≫ dagger ξ)
    (x ⊴ₗ actCup (pivotalCoevaluation s) m ≫ (αₗ x (sᘁ : C) (s ⊙ₗ m)).inv)
  rw [adjoint_in_left]
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso, dagger_actCap hμ', Category.assoc,
    ActionLinear.smul_actionHom, ActionLinear.actionHomRight_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul] at hc ⊢
  rw [hc, ← reassoc_of% h, rotInBoth, actionHom_comp_left]
  simp only [Category.assoc, actionHomRight_comp] at h' ⊢
  rw [reassoc_of% h']

/-- No loop at a bulk edge that leaves the boundary. -/
private theorem adjoint_out_away (i : m' ⟶ m) (p : x ⟶ x') (e : n ⟶ n')
    (ξ : m ⟶ x ⊙ₗ n) (η : m' ⟶ x' ⊙ₗ n') :
    Θ.tr m' (η ≫ dagger (i ≫ ξ ≫ (p ⊙ₗₘ e))) =
      Θ.tr m ((dagger i ≫ η ≫ (dagger p ⊙ₗₘ dagger e)) ≫ dagger ξ) := by
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHom, Category.assoc]
  rw [Θ.tr_comm (dagger i)]
  simp only [Category.assoc]

/-- No loop at a bulk edge that comes into the boundary. -/
private theorem adjoint_in_away (i : x' ⟶ x) (e : m' ⟶ m) (p : n ⟶ n')
    (ξ : x ⊙ₗ m ⟶ n) (η : x' ⊙ₗ m' ⟶ n') :
    Θ.tr (x' ⊙ₗ m') (η ≫ dagger ((i ⊙ₗₘ e) ≫ ξ ≫ p)) =
      Θ.tr (x ⊙ₗ m) (((dagger i ⊙ₗₘ dagger e) ≫ η ≫ dagger p) ≫ dagger ξ) := by
  simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHom, Category.assoc]
  rw [Θ.tr_comm (dagger i ⊙ₗₘ dagger e)]
  simp only [Category.assoc]

include hμ hμ' in
/-- **The adjoint of a loop at a boundary vertex** is the loop of the dual colour, resolved by the
adjoint morphisms. -/
theorem boundaryPairing_boundaryLoopMap (split : Bool) {q : EdgeSides} {b₁ b₂ : Bool}
    (hq : IsBoundaryCorner split q b₁ b₂) (r : (x' ⟶ pulled q s x) × (pulled q s x ⟶ x'))
    (r₁ : (m' ⟶ boundaryPulled b₁ s m) × (boundaryPulled b₁ s m ⟶ m'))
    (r₂ : (n' ⟶ boundaryPulled b₂ s n) × (boundaryPulled b₂ s n ⟶ n'))
    (ξ : boundarySpin ℂ split x m n) (η : boundarySpin ℂ split x' m' n') :
    boundaryPairing Θ split (boundaryLoopMap ℂ split s q b₁ b₂ r r₁ r₂ ξ) η =
      boundaryPairing Θ split ξ (boundaryLoopMap ℂ split (sᘁ : C) q b₁ b₂ (adjPair μ q r)
        (boundaryAdjPair b₁ r₁) (boundaryAdjPair b₂ r₂) η) := by
  obtain ⟨l, r'⟩ := q
  cases split <;> obtain ⟨rfl, rfl⟩ := hq <;> cases l <;> cases r'
  exacts [adjoint_in_away Θ r.1 r₁.1 r₂.2 ξ η, adjoint_in_right Θ hμ' r.1 r₁.1 r₂.2 ξ η,
    adjoint_in_left Θ r.1 r₁.1 r₂.2 ξ η, adjoint_in_both Θ hμ' r.1 r₁.1 r₂.2 ξ η,
    adjoint_out_away Θ r₁.1 r.2 r₂.2 ξ η, adjoint_out_right Θ hμ r₁.1 r.2 r₂.2 ξ η,
    adjoint_out_left Θ r₁.1 r.2 r₂.2 ξ η, adjoint_out_both Θ hμ r₁.1 r.2 r₂.2 ξ η]

end Boundary

section Corners

universe w

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RightRigidCategory D]
  (t x y z : D)

variable (k) in
/-- A loop in the left corner of a vertex that splits. -/
private def leftSplit : (x ⟶ y ⊗ z) →ₗ[k] (t ⊗ x ⟶ (t ⊗ y) ⊗ z) :=
  splitLeft k t x y z true true

variable (k) in
/-- A loop in the right corner of a vertex that splits. -/
private def rightSplit : (x ⟶ y ⊗ z) →ₗ[k] (x ⊗ (tᘁ : D) ⟶ y ⊗ (z ⊗ (tᘁ : D))) :=
  splitRight k t x y z true true

variable (k) in
/-- A loop in the middle corner of a vertex that splits. -/
private def middleSplit [PivotalCategoryB D] :
    (x ⟶ y ⊗ z) →ₗ[k] (x ⟶ (y ⊗ (tᘁ : D)) ⊗ (t ⊗ z)) :=
  splitMiddle k t x y z true true

variable (k) in
/-- A loop in the left corner of a vertex that merges. -/
private def leftMerge : (y ⊗ z ⟶ x) →ₗ[k] ((t ⊗ y) ⊗ z ⟶ t ⊗ x) :=
  mergeLeft k t x y z true true

variable (k) in
/-- A loop in the right corner of a vertex that merges. -/
private def rightMerge : (y ⊗ z ⟶ x) →ₗ[k] (y ⊗ (z ⊗ (tᘁ : D)) ⟶ x ⊗ (tᘁ : D)) :=
  mergeRight k t x y z true true

variable (k) in
/-- A loop in the middle corner of a vertex that merges. -/
private def middleMerge : (y ⊗ z ⟶ x) →ₗ[k] ((y ⊗ (tᘁ : D)) ⊗ (t ⊗ z) ⟶ x) :=
  mergeMiddle k t x y z true true

variable {x y z}

/-- Loops on the left and on the right of a vertex that splits. -/
private theorem rightSplit_leftSplit (η : x ⟶ y ⊗ z) :
    rightSplit k t _ _ _ (leftSplit k t x y z η) =
      (α_ t x (tᘁ : D)).hom ≫ leftSplit k t _ _ _ (rightSplit k t x y z η) := by
  change (t ◁ η ≫ (α_ t y z).inv) ▷ (tᘁ : D) ≫ (α_ (t ⊗ y) z (tᘁ : D)).hom =
    (α_ t x (tᘁ : D)).hom ≫ t ◁ (η ▷ (tᘁ : D) ≫ (α_ y z (tᘁ : D)).hom) ≫
      (α_ t y (z ⊗ (tᘁ : D))).inv
  monoidal

/-- Loops in the middle and on the right of a vertex that splits. -/
private theorem rightSplit_middleSplit [PivotalCategoryB D] (η : x ⟶ y ⊗ z) :
    rightSplit k t _ _ _ (middleSplit k t x y z η) =
      middleSplit k t _ _ _ (rightSplit k t x y z η) ≫ (y ⊗ (tᘁ : D)) ◁ (α_ t z (tᘁ : D)).inv := by
  change (η ≫ y ◁ ((λ_ z).inv ≫ loopCap t ▷ z ≫ (α_ (tᘁ : D) t z).hom) ≫
      (α_ y (tᘁ : D) (t ⊗ z)).inv) ▷ (tᘁ : D) ≫ (α_ (y ⊗ (tᘁ : D)) (t ⊗ z) (tᘁ : D)).hom =
    ((η ▷ (tᘁ : D) ≫ (α_ y z (tᘁ : D)).hom) ≫ y ◁ ((λ_ (z ⊗ (tᘁ : D))).inv ≫
      loopCap t ▷ (z ⊗ (tᘁ : D)) ≫ (α_ (tᘁ : D) t (z ⊗ (tᘁ : D))).hom) ≫
        (α_ y (tᘁ : D) (t ⊗ (z ⊗ (tᘁ : D)))).inv) ≫ (y ⊗ (tᘁ : D)) ◁ (α_ t z (tᘁ : D)).inv
  monoidal

/-- Loops on the left and on the right of a vertex that merges. -/
private theorem rightMerge_leftMerge (η : y ⊗ z ⟶ x) :
    rightMerge k t _ _ _ (leftMerge k t x y z η) =
      leftMerge k t _ _ _ (rightMerge k t x y z η) ≫ (α_ t x (tᘁ : D)).inv := by
  change (α_ (t ⊗ y) z (tᘁ : D)).inv ≫ ((α_ t y z).hom ≫ t ◁ η) ▷ (tᘁ : D) =
    ((α_ t y (z ⊗ (tᘁ : D))).hom ≫ t ◁ ((α_ y z (tᘁ : D)).inv ≫ η ▷ (tᘁ : D))) ≫
      (α_ t x (tᘁ : D)).inv
  monoidal

/-- Loops in the middle and on the right of a vertex that merges. -/
private theorem rightMerge_middleMerge (η : y ⊗ z ⟶ x) :
    rightMerge k t _ _ _ (middleMerge k t x y z η) =
      (y ⊗ (tᘁ : D)) ◁ (α_ t z (tᘁ : D)).hom ≫ middleMerge k t _ _ _ (rightMerge k t x y z η) := by
  change (α_ (y ⊗ (tᘁ : D)) (t ⊗ z) (tᘁ : D)).inv ≫ (((α_ y (tᘁ : D) (t ⊗ z)).hom ≫
      y ◁ ((α_ (tᘁ : D) t z).inv ≫ ε_ t (tᘁ : D) ▷ z ≫ (λ_ z).hom)) ≫ η) ▷ (tᘁ : D) =
    (y ⊗ (tᘁ : D)) ◁ (α_ t z (tᘁ : D)).hom ≫ ((α_ y (tᘁ : D) (t ⊗ (z ⊗ (tᘁ : D)))).hom ≫
      y ◁ ((α_ (tᘁ : D) t (z ⊗ (tᘁ : D))).inv ≫ ε_ t (tᘁ : D) ▷ (z ⊗ (tᘁ : D)) ≫
        (λ_ (z ⊗ (tᘁ : D))).hom)) ≫ (α_ y z (tᘁ : D)).inv ≫ η ▷ (tᘁ : D)
  monoidal

variable {x' y' z' : D}

/-- Loops on the left and on the right of a vertex that splits, with its edges. -/
private theorem split_left_right (i : x' ⟶ (t ⊗ x) ⊗ (tᘁ : D)) (η : x ⟶ y ⊗ z) (p : t ⊗ y ⟶ y')
    (q : z ⊗ (tᘁ : D) ⟶ z') :
    i ≫ rightSplit k t _ _ _ (leftSplit k t x y z η) ≫ (p ⊗ₘ q) =
      (i ≫ (α_ t x (tᘁ : D)).hom) ≫ leftSplit k t _ _ _ (rightSplit k t x y z η) ≫ (p ⊗ₘ q) := by
  simp only [rightSplit_leftSplit, Category.assoc]

/-- Loops in the middle and on the right of a vertex that splits, with its edges. -/
private theorem split_middle_right [PivotalCategoryB D] (i : x' ⟶ x ⊗ (tᘁ : D)) (η : x ⟶ y ⊗ z)
    (p : y ⊗ (tᘁ : D) ⟶ y') (q : (t ⊗ z) ⊗ (tᘁ : D) ⟶ z') :
    i ≫ rightSplit k t _ _ _ (middleSplit k t x y z η) ≫ (p ⊗ₘ q) =
      i ≫ middleSplit k t _ _ _ (rightSplit k t x y z η) ≫
        (p ⊗ₘ ((α_ t z (tᘁ : D)).inv ≫ q)) := by
  rw [rightSplit_middleSplit, Category.assoc, whiskerLeft_comp_tensorHom]

/-- Three loops at a vertex that splits, with its edges. -/
private theorem split_left_middle_right [PivotalCategoryB D] (i : x' ⟶ (t ⊗ x) ⊗ (tᘁ : D))
    (η : x ⟶ y ⊗ z) (p : t ⊗ (y ⊗ (tᘁ : D)) ⟶ y') (q : (t ⊗ z) ⊗ (tᘁ : D) ⟶ z') :
    i ≫ rightSplit k t _ _ _ (leftSplit k t _ _ _ (middleSplit k t x y z η)) ≫ (p ⊗ₘ q) =
      (i ≫ (α_ t x (tᘁ : D)).hom) ≫
        leftSplit k t _ _ _ (middleSplit k t _ _ _ (rightSplit k t x y z η)) ≫
          (p ⊗ₘ ((α_ t z (tᘁ : D)).inv ≫ q)) := by
  have h : ∀ ψ : x ⊗ (tᘁ : D) ⟶ (y ⊗ (tᘁ : D)) ⊗ (t ⊗ (z ⊗ (tᘁ : D))),
      leftSplit k t _ _ _ (ψ ≫ (y ⊗ (tᘁ : D)) ◁ (α_ t z (tᘁ : D)).inv) ≫ (p ⊗ₘ q) =
        leftSplit k t _ _ _ ψ ≫ (p ⊗ₘ ((α_ t z (tᘁ : D)).inv ≫ q)) := fun ψ => by
    rw [← whiskerLeft_comp_tensorHom]
    change (t ◁ (ψ ≫ _) ≫ (α_ _ _ _).inv) ≫ _ = (t ◁ ψ ≫ (α_ _ _ _).inv) ≫ _
    simp
  rw [split_left_right, rightSplit_middleSplit, h]

/-- Loops on the left and on the right of a vertex that merges, with its edges. -/
private theorem merge_left_right (p : y' ⟶ t ⊗ y) (q : z' ⟶ z ⊗ (tᘁ : D)) (η : y ⊗ z ⟶ x)
    (i : (t ⊗ x) ⊗ (tᘁ : D) ⟶ x') :
    (p ⊗ₘ q) ≫ rightMerge k t _ _ _ (leftMerge k t x y z η) ≫ i =
      (p ⊗ₘ q) ≫ leftMerge k t _ _ _ (rightMerge k t x y z η) ≫ (α_ t x (tᘁ : D)).inv ≫ i := by
  simp only [rightMerge_leftMerge, Category.assoc]

/-- Loops in the middle and on the right of a vertex that merges, with its edges. -/
private theorem merge_middle_right (p : y' ⟶ y ⊗ (tᘁ : D)) (q : z' ⟶ (t ⊗ z) ⊗ (tᘁ : D))
    (η : y ⊗ z ⟶ x) (i : x ⊗ (tᘁ : D) ⟶ x') :
    (p ⊗ₘ q) ≫ rightMerge k t _ _ _ (middleMerge k t x y z η) ≫ i =
      (p ⊗ₘ (q ≫ (α_ t z (tᘁ : D)).hom)) ≫
        middleMerge k t _ _ _ (rightMerge k t x y z η) ≫ i := by
  rw [rightMerge_middleMerge, Category.assoc, tensorHom_comp_whiskerLeft_assoc]

/-- Three loops at a vertex that merges, with its edges. -/
private theorem merge_left_middle_right (p : y' ⟶ t ⊗ (y ⊗ (tᘁ : D)))
    (q : z' ⟶ (t ⊗ z) ⊗ (tᘁ : D)) (η : y ⊗ z ⟶ x) (i : (t ⊗ x) ⊗ (tᘁ : D) ⟶ x') :
    (p ⊗ₘ q) ≫ rightMerge k t _ _ _ (leftMerge k t _ _ _ (middleMerge k t x y z η)) ≫ i =
      (p ⊗ₘ (q ≫ (α_ t z (tᘁ : D)).hom)) ≫
        leftMerge k t _ _ _ (middleMerge k t _ _ _ (rightMerge k t x y z η)) ≫
          (α_ t x (tᘁ : D)).inv ≫ i := by
  have h : ∀ ψ : (y ⊗ (tᘁ : D)) ⊗ (t ⊗ (z ⊗ (tᘁ : D))) ⟶ x ⊗ (tᘁ : D),
      (p ⊗ₘ q) ≫ leftMerge k t _ _ _ ((y ⊗ (tᘁ : D)) ◁ (α_ t z (tᘁ : D)).hom ≫ ψ) =
        (p ⊗ₘ (q ≫ (α_ t z (tᘁ : D)).hom)) ≫ leftMerge k t _ _ _ ψ := fun ψ => by
    rw [← tensorHom_comp_whiskerLeft]
    change _ ≫ (α_ _ _ _).hom ≫ t ◁ (_ ≫ ψ) = (_ ≫ _) ≫ (α_ _ _ _).hom ≫ t ◁ ψ
    simp
  rw [merge_left_right, rightMerge_middleMerge, reassoc_of% h]

end Corners

section Bulk

variable (Θ : ModuleTrace ℂ C C)

/-- The trace of one spin at a bulk vertex times the adjoint of another. -/
def bulkPairing (split : Bool) {a b c : C} (ξ η : bulkSpin ℂ split a b c) : ℂ :=
  match split, ξ, η with
  | true, (ξ : a ⟶ b ⊗ c), (η : a ⟶ b ⊗ c) => Θ.tr a (η ≫ dagger ξ)
  | false, (ξ : b ⊗ c ⟶ a), (η : b ⊗ c ⟶ a) => Θ.tr (b ⊗ c) (η ≫ dagger ξ)

variable [IsUnitaryFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (hΘ : IsRightTrace Θ)
  {s a b c a' b' c' : C} {μ : ℂ} (hμ₀ : μ ≠ 0)

include hΘ in
/-- A loop on the right of a vertex that splits, on the other side of the pairing. -/
private theorem adjoint_split_right (i : a ⊗ (sᘁ : C) ⟶ a') (η : a' ⟶ b' ⊗ c') (p : b' ⟶ b)
    (g : c' ⟶ c ⊗ (sᘁ : C)) (ξ : a ⟶ b ⊗ c) {f : a ⟶ b ⊗ c}
    (hf : rotInRight i ≫ rightSplit ℂ (sᘁ : C) a' b' c' η ≫ (p ⊗ₘ rotOutRight g) = f) :
    Θ.tr (a ⊗ (sᘁ : C)) ((i ≫ η ≫ (p ⊗ₘ g)) ≫ dagger (rightSplit ℂ s a b c ξ)) =
      Θ.tr a (f ≫ dagger ξ) := by
  subst hf
  change Θ.tr (a ⊗ (sᘁ : C)) ((i ≫ η ≫ (p ⊗ₘ g)) ≫
      dagger (ξ ▷ (sᘁ : C) ≫ (α_ b c (sᘁ : C)).hom)) =
    Θ.tr a ((rotInRight i ≫ (η ▷ ((sᘁ : C)ᘁ : C) ≫ (α_ b' c' ((sᘁ : C)ᘁ : C)).hom) ≫
      (p ⊗ₘ rotOutRight g)) ≫ dagger ξ)
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
    Category.assoc]
  rw [Θ.tr_comm]
  simp only [Category.assoc]
  exact tr_split_right hΘ i η p g (dagger ξ)

include hΘ in
/-- A loop on the right of a vertex that merges, on the other side of the pairing. -/
private theorem adjoint_merge_right (p : b ⟶ b') (g : c ⊗ (sᘁ : C) ⟶ c') (η : b' ⊗ c' ⟶ a')
    (i : a' ⟶ a ⊗ (sᘁ : C)) (ξ : b ⊗ c ⟶ a) {f : b ⊗ c ⟶ a}
    (hf : (p ⊗ₘ rotInRight g) ≫ rightMerge ℂ (sᘁ : C) a' b' c' η ≫ rotOutRight i = f) :
    Θ.tr (b ⊗ (c ⊗ (sᘁ : C))) (((p ⊗ₘ g) ≫ η ≫ i) ≫ dagger (rightMerge ℂ s a b c ξ)) =
      Θ.tr (b ⊗ c) (f ≫ dagger ξ) := by
  subst hf
  change Θ.tr (b ⊗ (c ⊗ (sᘁ : C))) (((p ⊗ₘ g) ≫ η ≫ i) ≫
      dagger ((α_ b c (sᘁ : C)).inv ≫ ξ ▷ (sᘁ : C))) =
    Θ.tr (b ⊗ c) (((p ⊗ₘ rotInRight g) ≫ ((α_ b' c' ((sᘁ : C)ᘁ : C)).inv ≫
      η ▷ ((sᘁ : C)ᘁ : C)) ≫ rotOutRight i) ≫ dagger ξ)
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
    IsUnitaryFusion.dagger_associator_inv, Category.assoc]
  rw [Θ.tr_comm]
  simp only [Category.assoc]
  exact tr_merge_right hΘ p g η i (dagger ξ)

include hμ₀ in
omit [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] in
/-- Inverse factors at the single and at the right edge of a vertex that splits. -/
private theorem smul_split (i : a ⟶ a') (η : a' ⟶ b' ⊗ c') (p : b' ⟶ b) (g : c' ⟶ c) :
    (μ⁻¹ • i) ≫ η ≫ (p ⊗ₘ (μ • g)) = i ≫ η ≫ (p ⊗ₘ g) := by
  simp [tensorHom_def, smul_smul, hμ₀]

include hμ₀ in
omit [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] in
/-- Inverse factors at the single and at the right edge of a vertex that merges. -/
private theorem smul_merge (i : a' ⟶ a) (η : b' ⊗ c' ⟶ a') (p : b ⟶ b') (g : c ⟶ c') :
    (p ⊗ₘ (μ⁻¹ • g)) ≫ η ≫ (μ • i) = (p ⊗ₘ g) ≫ η ≫ i := by
  simp [tensorHom_def, smul_smul, hμ₀]

include hΘ hμ₀ in
/-- **The adjoint of a loop at a bulk vertex** is the loop of the dual colour, resolved by the
adjoint morphisms. -/
theorem bulkPairing_bulkLoopMap (hμ : dagger (pivotalCoevaluation s) = μ • ε_ s (sᘁ : C))
    (hμ' : dagger (ε_ s (sᘁ : C)) = μ⁻¹ • pivotalCoevaluation s) (split : Bool)
    {q₀ q₁ q₂ : EdgeSides} (hq : IsBulkCorner q₀ q₁ q₂)
    (r₀ : (a' ⟶ pulled q₀ s a) × (pulled q₀ s a ⟶ a'))
    (r₁ : (b' ⟶ pulled q₁ s b) × (pulled q₁ s b ⟶ b'))
    (r₂ : (c' ⟶ pulled q₂ s c) × (pulled q₂ s c ⟶ c'))
    (ξ : bulkSpin ℂ split a b c) (η : bulkSpin ℂ split a' b' c') :
    bulkPairing Θ split (bulkLoopMap ℂ split s q₀ q₁ q₂ r₀ r₁ r₂ ξ) η =
      bulkPairing Θ split ξ (bulkLoopMap ℂ split (sᘁ : C) q₀ q₁ q₂ (adjPair μ q₀ r₀)
        (adjPair μ q₁ r₁) (adjPair μ q₂ r₂) η) := by
  have : IsUnitaryModuleCategory C C := isUnitaryModuleCategory_regular
  obtain ⟨l, r⟩ := q₀
  obtain ⟨l', m⟩ := q₁
  obtain ⟨m', r'⟩ := q₂
  obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ m = m' ∧ r' = r := hq
  cases r'
  · cases split <;> cases l <;> cases m
    all_goals first
      | exact boundaryPairing_boundaryLoopMap Θ hμ hμ' true ⟨rfl, rfl⟩ r₁ r₀ r₂ ξ η
      | exact boundaryPairing_boundaryLoopMap Θ hμ hμ' false ⟨rfl, rfl⟩ r₁ r₂ r₀ ξ η
  · cases split <;> cases l <;> cases m
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' false (q := .away) ⟨rfl, rfl⟩ r₁ r₂ r₀
        (rightMerge ℂ s a b c ξ) η).trans (adjoint_merge_right Θ hΘ _ _ _ _ _
          (smul_merge hμ₀ _ _ _ _).symm)
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' false (q := .right) ⟨rfl, rfl⟩ r₁ r₂ r₀
        (rightMerge ℂ s a b c ξ) η).trans (adjoint_merge_right Θ hΘ _ _ _ _ _
          ((merge_middle_right _ _ _ _ _).trans (smul_merge hμ₀ _ _ _ _).symm))
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' false (q := .left) ⟨rfl, rfl⟩ r₁ r₂ r₀
        (rightMerge ℂ s a b c ξ) η).trans (adjoint_merge_right Θ hΘ _ _ _ _ _
          ((merge_left_right _ _ _ _ _).trans (smul_merge hμ₀ _ _ _ _).symm))
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' false (q := .both) ⟨rfl, rfl⟩ r₁ r₂ r₀
        (rightMerge ℂ s a b c ξ) η).trans (adjoint_merge_right Θ hΘ _ _ _ _ _
          ((merge_left_middle_right _ _ _ _ _).trans (smul_merge hμ₀ _ _ _ _).symm))
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' true (q := .away) ⟨rfl, rfl⟩ r₁ r₀ r₂
        (rightSplit ℂ s a b c ξ) η).trans (adjoint_split_right Θ hΘ _ _ _ _ _
          (smul_split hμ₀ _ _ _ _).symm)
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' true (q := .right) ⟨rfl, rfl⟩ r₁ r₀ r₂
        (rightSplit ℂ s a b c ξ) η).trans (adjoint_split_right Θ hΘ _ _ _ _ _
          ((split_middle_right _ _ _ _ _).trans (smul_split hμ₀ _ _ _ _).symm))
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' true (q := .left) ⟨rfl, rfl⟩ r₁ r₀ r₂
        (rightSplit ℂ s a b c ξ) η).trans (adjoint_split_right Θ hΘ _ _ _ _ _
          ((split_left_right _ _ _ _ _).trans (smul_split hμ₀ _ _ _ _).symm))
    · exact (boundaryPairing_boundaryLoopMap Θ hμ hμ' true (q := .both) ⟨rfl, rfl⟩ r₁ r₀ r₂
        (rightSplit ℂ s a b c ξ) η).trans (adjoint_split_right Θ hΘ _ _ _ _ _
          ((split_left_middle_right _ _ _ _ _).trans (smul_split hμ₀ _ _ _ _).symm))

end Bulk

end StringNet

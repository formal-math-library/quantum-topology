/-
The adjoint of a loop at a vertex, for the inner product of the spins.
-/
import Canon.Lemmas.StringNet.GappedBoundary.AdjointEdge
import Canon.Lemmas.StringNet.GappedBoundary.LoopResolution

/-!
# The adjoint of a loop at a vertex, for the inner product of the spins

The weights of the inner products of the spins turn into multiples of the morphisms at the edges.

* `StringNet.bulkSpinInner_bulkLoopMap`, `StringNet.boundarySpinInner_boundaryLoopMap`: the adjoint
  of a loop at a vertex.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open DaggerCategory
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

section Scale

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] {s : C}

/-- A loop at a bulk vertex with multiples of the morphisms at the edges. -/
theorem bulkLoopMap_smul (split : Bool) (q₀ q₁ q₂ : EdgeSides) {a b c a' b' c' : C}
    (z₀ z₁ z₂ : k) (r₀ : (a' ⟶ pulled q₀ s a) × (pulled q₀ s a ⟶ a'))
    (r₁ : (b' ⟶ pulled q₁ s b) × (pulled q₁ s b ⟶ b'))
    (r₂ : (c' ⟶ pulled q₂ s c) × (pulled q₂ s c ⟶ c')) :
    bulkLoopMap k split s q₀ q₁ q₂ (z₀ • r₀) (z₁ • r₁) (z₂ • r₂) =
      (z₀ * z₁ * z₂) • bulkLoopMap k split s q₀ q₁ q₂ r₀ r₁ r₂ := by
  cases split
  · refine LinearMap.ext fun ξ => ?_
    change ((z₁ • r₁.1) ⊗ₘ (z₂ • r₂.1)) ≫ mergeCorner k s a b c q₀ q₁ q₂ ξ ≫ (z₀ • r₀.2) =
      (z₀ * z₁ * z₂) • ((r₁.1 ⊗ₘ r₂.1) ≫ mergeCorner k s a b c q₀ q₁ q₂ ξ ≫ r₀.2)
    simp [tensorHom_def, smul_smul, mul_comm, mul_left_comm]
  · refine LinearMap.ext fun ξ => ?_
    change (z₀ • r₀.1) ≫ splitCorner k s a b c q₀ q₁ q₂ ξ ≫ ((z₁ • r₁.2) ⊗ₘ (z₂ • r₂.2)) =
      (z₀ * z₁ * z₂) • (r₀.1 ≫ splitCorner k s a b c q₀ q₁ q₂ ξ ≫ (r₁.2 ⊗ₘ r₂.2))
    simp [tensorHom_def, smul_smul, mul_comm, mul_left_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A loop at a boundary vertex with multiples of the morphisms at the edges. -/
theorem boundaryLoopMap_smul [ActionLinear k C M] (split : Bool) (q : EdgeSides) (b₁ b₂ : Bool)
    {x x' : C} {m n m' n' : M} (z z₁ z₂ : k) (r : (x' ⟶ pulled q s x) × (pulled q s x ⟶ x'))
    (r₁ : (m' ⟶ boundaryPulled b₁ s m) × (boundaryPulled b₁ s m ⟶ m'))
    (r₂ : (n' ⟶ boundaryPulled b₂ s n) × (boundaryPulled b₂ s n ⟶ n')) :
    boundaryLoopMap k split s q b₁ b₂ (z • r) (z₁ • r₁) (z₂ • r₂) =
      (z * z₁ * z₂) • boundaryLoopMap k split s q b₁ b₂ r r₁ r₂ := by
  cases split
  · refine LinearMap.ext fun ξ => ?_
    change ((z • r.1) ⊙ₗₘ (z₁ • r₁.1)) ≫ boundaryMergeCorner k s x m n q b₁ b₂ ξ ≫ (z₂ • r₂.2) =
      (z * z₁ * z₂) • ((r.1 ⊙ₗₘ r₁.1) ≫ boundaryMergeCorner k s x m n q b₁ b₂ ξ ≫ r₂.2)
    simp [actionHom_def, ActionLinear.smul_actionHomLeft, ActionLinear.actionHomRight_smul,
      smul_smul, mul_comm, mul_left_comm]
  · refine LinearMap.ext fun ξ => ?_
    change (z₁ • r₁.1) ≫ boundarySplitCorner k s x m n q b₁ b₂ ξ ≫ ((z • r.2) ⊙ₗₘ (z₂ • r₂.2)) =
      (z * z₁ * z₂) • (r₁.1 ≫ boundarySplitCorner k s x m n q b₁ b₂ ξ ≫ (r.2 ⊙ₗₘ r₂.2))
    simp [actionHom_def, ActionLinear.smul_actionHomLeft, ActionLinear.actionHomRight_smul,
      smul_smul, mul_comm, mul_left_comm]

end Scale

/-- The weights of a spin before and after a loop. -/
theorem spinWeight_mul {a b c a' b' c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    spinWeight a b c * (√a / √a' * (√b / √b') * (√c / √c')) = spinWeight a' b' c' := by
  have ha' := (Real.sqrt_pos.2 ha).ne'
  have hb' := (Real.sqrt_pos.2 hb).ne'
  have hc' := (Real.sqrt_pos.2 hc).ne'
  unfold spinWeight
  field_simp

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M] {Λ : ModuleTrace ℂ C C}
  (hΛ : ∀ i : SimpleClass C, Λ.tr i.out (𝟙 i.out) = (‖scalarDim ℂ i.out‖ : ℂ))
  {Θ : ModuleTrace ℂ C M} (hΘ : ∃ r : ℝ, 0 < r ∧
    ∀ i : SimpleClass M, Θ.tr i.out (𝟙 i.out) = ((r * boundaryDim C i.out : ℝ) : ℂ))
  {s : C} {μ : ℂ} (hμ₀ : μ ≠ 0) (hμ : dagger (pivotalCoevaluation s) = μ • ε_ s (sᘁ : C))
  (hμ' : dagger (ε_ s (sᘁ : C)) = μ⁻¹ • pivotalCoevaluation s)

include hΛ hμ hμ'

include hΘ in
/-- **The adjoint of a loop at a boundary vertex**, for the inner product of the spins. -/
theorem boundarySpinInner_boundaryLoopMap (split : Bool) {q : EdgeSides} {b₁ b₂ : Bool}
    (hq : IsBoundaryCorner split q b₁ b₂) {x x' : SimpleClass C} {m n m' n' : SimpleClass M}
    (r : (x'.out ⟶ pulled q s x.out) × (pulled q s x.out ⟶ x'.out))
    (r₁ : (m'.out ⟶ boundaryPulled b₁ s m.out) × (boundaryPulled b₁ s m.out ⟶ m'.out))
    (r₂ : (n'.out ⟶ boundaryPulled b₂ s n.out) × (boundaryPulled b₂ s n.out ⟶ n'.out))
    (ξ : boundarySpin ℂ split x.out m.out n.out) (η : boundarySpin ℂ split x'.out m'.out n'.out) :
    (boundarySpinInner split x'.out m'.out n'.out).inner
        (boundaryLoopMap ℂ split s q b₁ b₂ r r₁ r₂ ξ) η =
      (boundarySpinInner split x.out m.out n.out).inner ξ
        (boundaryLoopMap ℂ split (sᘁ : C) q b₁ b₂ (dimRatio Λ.tr x x' • adjPair μ q r)
          (dimRatio Θ.tr m m' • boundaryAdjPair b₁ r₁)
          (dimRatio Θ.tr n n' • boundaryAdjPair b₂ r₂) η) := by
  rw [boundaryLoopMap_smul, LinearMap.smul_apply, InnerProductSpace.Core.inner_smul_right',
    boundarySpinInner_inner hΛ hΘ, boundarySpinInner_inner hΛ hΘ,
    boundaryPairing_boundaryLoopMap Θ hμ hμ' split hq r r₁ r₂ ξ η, ← mul_assoc,
    ← spinWeight_mul (traceDim_pos (bulkTrace_pos hΛ) x) (traceDim_pos (boundaryTrace_pos hΘ) m)
      (traceDim_pos (boundaryTrace_pos hΘ) n)]
  simp only [dimRatio, ← Complex.ofReal_mul]
  rw [mul_comm (spinWeight _ _ _)]

include hμ₀ in
/-- **The adjoint of a loop at a bulk vertex**, for the inner product of the spins. -/
theorem bulkSpinInner_bulkLoopMap [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (hr : IsRightTrace Λ) (split : Bool) {q₀ q₁ q₂ : EdgeSides} (hq : IsBulkCorner q₀ q₁ q₂)
    {a b c a' b' c' : SimpleClass C}
    (r₀ : (a'.out ⟶ pulled q₀ s a.out) × (pulled q₀ s a.out ⟶ a'.out))
    (r₁ : (b'.out ⟶ pulled q₁ s b.out) × (pulled q₁ s b.out ⟶ b'.out))
    (r₂ : (c'.out ⟶ pulled q₂ s c.out) × (pulled q₂ s c.out ⟶ c'.out))
    (ξ : bulkSpin ℂ split a.out b.out c.out) (η : bulkSpin ℂ split a'.out b'.out c'.out) :
    (bulkSpinInner split a'.out b'.out c'.out).inner
        (bulkLoopMap ℂ split s q₀ q₁ q₂ r₀ r₁ r₂ ξ) η =
      (bulkSpinInner split a.out b.out c.out).inner ξ (bulkLoopMap ℂ split (sᘁ : C) q₀ q₁ q₂
        (dimRatio Λ.tr a a' • adjPair μ q₀ r₀) (dimRatio Λ.tr b b' • adjPair μ q₁ r₁)
        (dimRatio Λ.tr c c' • adjPair μ q₂ r₂) η) := by
  have hpos := traceDim_pos (bulkTrace_pos hΛ)
  rw [bulkLoopMap_smul, LinearMap.smul_apply, InnerProductSpace.Core.inner_smul_right',
    bulkSpinInner_inner hΛ, bulkSpinInner_inner hΛ,
    bulkPairing_bulkLoopMap Λ hr hμ₀ hμ hμ' split hq r₀ r₁ r₂ ξ η, ← mul_assoc,
    ← spinWeight_mul (hpos a) (hpos b) (hpos c)]
  simp only [dimRatio, ← Complex.ofReal_mul]
  rw [mul_comm (spinWeight _ _ _)]

end StringNet

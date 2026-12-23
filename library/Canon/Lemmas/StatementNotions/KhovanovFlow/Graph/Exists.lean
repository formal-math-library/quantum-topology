/-
A framed embedding of the cube flow category, and embeddings over it.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Edges
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Pullback
import Canon.StatementNotions.FlowFraming

/-!
# A framed embedding of the cube flow category, and embeddings over it

The Jacobi matrices and the numbers of the sheets of one step embed the cube flow category. The flow
category of a diagram on the cube is embedded over it, if the numbers of the sheets of the diagram
are added as further coordinates, multiplied by any number except zero.
-/

universe u

open CategoryTheory Burnside

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {x x' y y' : FlowCategory F}

/-- The Jacobi matrix and the numbers of the sheets of one step determine a morphism between two
given levels. -/
theorem eq_of_sheetPoint_eq (hN : b + n ≤ N) (f : x ⟶ y) (f' : x' ⟶ y')
    (hx : x.vertex.weight = x'.vertex.weight) (hy : y.vertex.weight = y'.vertex.weight)
    (hxy : y.vertex.weight < x.vertex.weight)
    (h₁ : sheetPoint F N b f.1 f.2 = sheetPoint F N b f'.1 f'.2)
    (h₂ : edgeNumber F N b f.1 f.2 = edgeNumber F N b f'.1 f'.2) :
    (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩ := by
  obtain ⟨γ, p⟩ := f
  obtain ⟨γ', p'⟩ := f'
  have h := eq_of_edgeNumber_eq hN (show x ⟶ y from (γ, p)) (show x' ⟶ y' from (γ', p')) hx hy hxy
    h₂
  obtain rfl : x = x' := congrArg Sigma.fst h
  have h := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : y = y' := congrArg Sigma.fst h
  obtain rfl : γ = γ' := eq_of_heq (Sigma.mk.inj h).2
  have h₃ := level_add_card b (show x ⟶ y from (γ, p))
  have h₄ := x.vertex.weight_le
  obtain rfl : p = p' := by
    refine Subtype.ext (funext fun c => ?_)
    by_cases hc : c ∈ dropped x.vertex y.vertex
    · exact eq_of_cubePoint_eq (by omega) (mem_permutohedron_iff.mp p.2).2
        (mem_permutohedron_iff.mp p'.2).2 h₁ hc
    · rw [p.2.1 c hc, p'.2.1 c hc]
  rfl

/-- The embedding of the cube flow category. -/
noncomputable def cubeEmbedding (n N b : ℕ) : ∀ ⦃x y : CubeFlowCategory.{u} n⦄, x.Sheet y →
    (Fin n → ℝ) → FlowSpace fun i => 1 + edgeCount (pointDiagram.{u} n) N b i :=
  graphPoint (sheetPoint _ N b) (edgeNumber _ N b) 1

/-- The frame of the embedding of the cube flow category. -/
noncomputable def cubeEmbeddingFrame (n N b : ℕ) : ∀ ⦃x y : CubeFlowCategory.{u} n⦄, x.Sheet y →
    (Fin n → ℝ) → (Σ i : Fin N, Fin (1 + edgeCount (pointDiagram.{u} n) N b i)) →
      FlowSpace fun i => 1 + edgeCount (pointDiagram.{u} n) N b i :=
  graphFrame b (sheetFrame _ N b)

theorem isImmersed_cubeEmbedding (hN : b + n ≤ N) : IsImmersed b (cubeEmbedding n N b) :=
  (isImmersed_sheetPoint hN).graph (isFlat_edgeNumber hN) 1

theorem isFrame_cubeEmbeddingFrame (hN : b + n ≤ N) :
    IsFrame b (cubeEmbedding n N b) (cubeEmbeddingFrame n N b) :=
  (isFrame_sheetFrame hN).graph (isImmersed_sheetPoint hN) (isFlat_edgeNumber hN) 1

/-- The numbers of the sheets of a diagram are flat for the pull-back of the embedding of the cube
flow category. -/
theorem isFlat_edgeNumber_pull (hN : b + n ≤ N) :
    IsFlat b (pull F (cubeEmbedding n N b)) (edgeNumber F N b) :=
  (isFlat_edgeNumber hN).graph (isImmersed_sheetPoint (F := F) hN)
    (IsFlat.pull (F := F) (isFlat_edgeNumber (F := pointDiagram.{u} n) hN)) 1

/-- The embedding of the cube flow category is an embedding. -/
theorem isEmbedding_cubeEmbedding (hN : b + n ≤ N) :
    FlowCategory.IsEmbedding (F := pointDiagram.{u} n) b fun _ _ f => cubeEmbedding n N b f.1 f.2 :=
  fun x y x' y' f f' hx hy hxy h => by
    have h := join_eq_join.1 h
    rw [one_smul, one_smul] at h
    exact eq_of_sheetPoint_eq hN f f' (add_left_cancel hx) (add_left_cancel hy)
      (lt_of_add_lt_add_left hxy) h.1 h.2

/-- With multiples of the numbers of the sheets of the diagram, the pull-back is an embedding. -/
theorem isEmbedding_graphPoint (hN : b + n ≤ N) {t : ℝ} (ht : t ≠ 0) :
    FlowCategory.IsEmbedding (F := F) b fun _ _ f =>
      graphPoint (pull F (cubeEmbedding n N b)) (edgeNumber F N b) t f.1 f.2 :=
  fun x y x' y' f f' hx hy hxy h => by
    have h := join_eq_join.1 h
    exact eq_of_sheetPoint_eq hN f f' (add_left_cancel hx) (add_left_cancel hy)
      (lt_of_add_lt_add_left hxy) (join_eq_join.1 h.1).1 (smul_right_injective _ ht h.2)

end StatementNotions.KhovanovFlow

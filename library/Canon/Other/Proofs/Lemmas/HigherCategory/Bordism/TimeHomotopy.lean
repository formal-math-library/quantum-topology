import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Homotopies from operations depending on a time

For simplicial sets whose simplices are families over topological simplices, an operation on
simplices depending on a continuous time, natural in the simplices, is a homotopy from its values
at time `0` to those at time `1`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

variable {A B : SSet.{0}}

/-- An operation with a time, natural in the simplex, joins its values at the times `0` and `1`
by a homotopy. -/
theorem isHomotopic_of_time {u v : A ⟶ B}
    (op : ∀ L : SimplexCategoryᵒᵖ, A.obj L →
      C(TopologicalSimplex L.unop.len, unitInterval) → B.obj L)
    (hop : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (a : A.obj L)
      (τ : C(TopologicalSimplex L.unop.len, unitInterval)),
      op L' (A.map f a) (τ.comp (TopologicalSimplex.map f.unop)) = B.map f (op L a τ))
    (h₀ : ∀ L a, op L a (ContinuousMap.const _ 0) = u.app L a)
    (h₁ : ∀ L a, op L a (ContinuousMap.const _ 1) = v.app L a) : IsHomotopic u v := by
  refine IsHomotopic.of_homotopy
    { app := fun L ↦ ↾fun x ↦ op L x.1 (Bordism.edgeParam x.2)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ }
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  · show op L' (A.map f x.1) (Bordism.edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
    rw [Bordism.edgeParam_map]
    exact hop f _ _
  · refine Eq.trans ?_ (h₀ L a)
    exact congrArg (op L a) (ContinuousMap.ext fun s ↦ Subtype.ext (Bordism.edgeParam_ι₀ a s))
  · refine Eq.trans ?_ (h₁ L a)
    exact congrArg (op L a) (ContinuousMap.ext fun s ↦ Subtype.ext (Bordism.edgeParam_ι₁ a s))

/-- The values of an operation with a time, natural in the simplex, at one fixed time. -/
def timeMap (op : ∀ L : SimplexCategoryᵒᵖ, A.obj L →
      C(TopologicalSimplex L.unop.len, unitInterval) → B.obj L)
    (hop : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (a : A.obj L)
      (τ : C(TopologicalSimplex L.unop.len, unitInterval)),
      op L' (A.map f a) (τ.comp (TopologicalSimplex.map f.unop)) = B.map f (op L a τ))
    (c : unitInterval) : A ⟶ B where
  app L := ↾fun a ↦ op L a (ContinuousMap.const _ c)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun a ↦ hop f a (ContinuousMap.const _ c)

/-- The values at times `0` and `1` of an operation with a time are homotopic. -/
theorem isHomotopic_timeMap (op : ∀ L : SimplexCategoryᵒᵖ, A.obj L →
      C(TopologicalSimplex L.unop.len, unitInterval) → B.obj L)
    (hop : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (a : A.obj L)
      (τ : C(TopologicalSimplex L.unop.len, unitInterval)),
      op L' (A.map f a) (τ.comp (TopologicalSimplex.map f.unop)) = B.map f (op L a τ)) :
    IsHomotopic (timeMap op hop 0) (timeMap op hop 1) :=
  isHomotopic_of_time op hop (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Canon

/-
Markings of a Heegaard splitting with the base point on the boundary circle.
-/
import Canon.Lemmas.Casson.PolygonLoop
import Canon.Lemmas.Walker.Marking.Change

/-!
# Markings with the base point on the boundary circle

The product of the commutators of a marking is freely homotopic to the boundary circle of its disc.
When the base point is moved along the path of this homotopy, the two become equal.

## Main result

* `ComparisonTheorems.Walker.exists_isMarking_based`: the moved marking has the same words.
-/

open FundamentalGroup
open Casson Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂}
  {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ} {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- Every marking can be moved along the surface so that its base point lies on the boundary circle,
which is the product of the commutators.  The words do not change. -/
theorem exists_isMarking_based (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    ∃ (c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) (ℓ 1)))
      (x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨ℓ 1, (ℓ 1).2.1.1⟩))
      (x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨ℓ 1, (ℓ 1).2.1.2⟩)),
      IsMarking o H₁ H₂ (ℓ 1) (ℓ 1).2.1 ψ (ℓ 1).2 ℓ c' x₁' x₂' ∧
        commutatorWord c' = circleClass ℓ ∧
        (∀ k, x₁'.repr (FundamentalGroup.map
            ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ (ℓ 1)
            (c' k)) = x₁.repr (FundamentalGroup.map
            ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
            (c k))) ∧
        ∀ k, x₂'.repr (FundamentalGroup.map
            ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ (ℓ 1)
            (c' k)) = x₂.repr (FundamentalGroup.map
            ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
            (c k)) := by
  obtain ⟨q, hq⟩ := hm.representsLoop_commutatorWord
  let i₁ : C(↥(puncturedSurface H₁ H₂ ψ), ↥H₁) :=
    ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩
  let i₂ : C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂) :=
    ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩
  let c' := c.map (fundamentalGroupMulEquivOfPath q)
  let x₁' := x₁.map (fundamentalGroupMulEquivOfPath (q.map i₁.continuous))
  let x₂' := x₂.map (fundamentalGroupMulEquivOfPath (q.map i₂.continuous))
  have h₁ : ∀ k, x₁'.repr (FundamentalGroup.map i₁ (ℓ 1) (c' k)) =
      x₁.repr (FundamentalGroup.map i₁ ⟨x₀, hψ⟩ (c k)) := fun k =>
    congrArg x₁.repr ((MulEquiv.symm_apply_eq _).2 (map_fundamentalGroupMulEquivOfPath i₁ q (c k)))
  have h₂ : ∀ k, x₂'.repr (FundamentalGroup.map i₂ (ℓ 1) (c' k)) =
      x₂.repr (FundamentalGroup.map i₂ ⟨x₀, hψ⟩ (c k)) := fun k =>
    congrArg x₂.repr ((MulEquiv.symm_apply_eq _).2 (map_fundamentalGroupMulEquivOfPath i₂ q (c k)))
  have hc : commutatorWord c' = circleClass ℓ := (commutatorWord_map _ _).trans hq
  refine ⟨c', x₁', x₂', ⟨hm.1, hm.2.1, ?_, ?_⟩, hc, h₁, h₂⟩
  · rw [fromPath_symm_polygonLoop, hc]
    exact representsLoop_circleClass ℓ
  · have h := hm.2.2.2
    unfold IsPositiveBasis at h ⊢
    convert h using 2
    ext r s
    simp only [homologyMatrix, exponentSum, Matrix.of_apply]
    rw [← h₁, ← h₂]

end ComparisonTheorems.Walker

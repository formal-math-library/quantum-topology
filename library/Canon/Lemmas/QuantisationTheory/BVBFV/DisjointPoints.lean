/-
The product of states on a disjoint union of finitely many points.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.PartProducts

/-!
# States on a disjoint union of points

If two maps of finite manifolds of dimension zero include two pieces whose images are
complementary, the tensor product of states makes the states of the whole the completed tensor
product of those of the pieces.  Orientations do not matter here.

## Main results

* `QuantisationTheory.BVBFV.isDenseTensorProduct_tensorState`: the monoidal property on points.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {N₁ N : Type}
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₁] [IsManifold (𝓡 0) ∞ N₁]
  [DiscreteTopology N₁] [CompactSpace N₁] [Finite N₁]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N]
  {ι : Type} {a₁ : Set N₁}

/-- On finitely many points every orientation is that of a part of any oriented manifold. -/
theorem exists_preserves_stateSpace_eq {j : N₁ → N} (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j)
    (oN₁ : Manifold.Orientation (𝓡 0) N₁) (oN : Manifold.Orientation (𝓡 0) N) :
    ∃ o : Manifold.Orientation (𝓡 0) N₁, o.Preserves oN j ∧
      stateSpace ι a₁ Empty Empty.elim oN₁ = stateSpace ι a₁ Empty Empty.elim o :=
  ⟨_, Manifold.Orientation.preserves_comap oN j (hj.of_le (by simp)) fun x =>
    ⟨fun _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, fun _ =>
      ⟨(0 : EuclideanSpace ℝ (Fin 0)), Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩⟩,
    Submodule.ext fun _ => (mem_stateSpace_iff_of_dim_zero _).trans
      (mem_stateSpace_iff_of_dim_zero _).symm⟩

variable {N₂ : Type}
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₂] [IsManifold (𝓡 0) ∞ N₂]
  [DiscreteTopology N₂] [CompactSpace N₂] [Finite N₂]
  [DiscreteTopology N] [CompactSpace N] [Finite N] {a₂ : Set N₂} {aPart : Set N}

/-- **The states of two complementary pieces of finitely many points multiply, by the tensor
product of states, to a completed tensor product.** -/
theorem isDenseTensorProduct_tensorState
    (j : N₁ → N) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j) (ha : a₁ = j ⁻¹' aPart)
    (oN₁ : Manifold.Orientation (𝓡 0) N₁) (oN : Manifold.Orientation (𝓡 0) N)
    (j₂ : N₂ → N) (hj₂ : ContMDiff (𝓡 0) (𝓡 0) ∞ j₂) (ha₂ : a₂ = j₂ ⁻¹' aPart)
    (oN₂ : Manifold.Orientation (𝓡 0) N₂) (hinj : Injective j) (hinj₂ : Injective j₂)
    (hrange : Set.range j₂ = (Set.range j)ᶜ) :
    IsDenseTensorProduct (stateSpace ι a₁ Empty Empty.elim oN₁)
      (stateSpace ι a₂ Empty Empty.elim oN₂) (stateSpace ι aPart Empty Empty.elim oN)
      (tensorState (restrictionMap j hj ha (fun r => r.elim) fun r => r.elim)
        (restrictionMap j₂ hj₂ ha₂ (fun r => r.elim) fun r => r.elim)) := by
  obtain ⟨o₁, ho₁, h₁⟩ := exists_preserves_stateSpace_eq (ι := ι) (a₁ := a₁) hj oN₁ oN
  obtain ⟨o₂, ho₂, h₂⟩ := exists_preserves_stateSpace_eq (ι := ι) (a₁ := a₂) hj₂ oN₂ oN
  rw [h₁, h₂]
  exact isDenseTensorProduct_tensorState_of_mul hj hinj ho₁ ha hj₂ hinj₂ ho₂ ha₂
    (isClopen_discrete _) (hrange ▸ isDenseTensorProduct_of_dim_zero oN (Set.range j))

end QuantisationTheory.BVBFV

end

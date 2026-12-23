/-
Convergent perturbations converge in every order on the slice.
-/
import Canon.Lemmas.SeibergWitten.Four.Slice.Parameters

/-!
# Convergent perturbations on the slice

For a sequence of smooth self-dual forms, given as forms, convergence in the smooth topology gives
convergence in every order of their values among the equations: the change of the constant on the
space of perturbations is continuous in every order.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.tendsto_embed_sliceValue`.
-/

open Module Set Filter UniformSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- **Forms converging in the smooth topology converge in every order among the values of the
equations.** -/
theorem tendsto_embed_sliceValue {α : Type*} {l : Filter α}
    {β : α → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {β₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ n, IsSmoothForm (𝓡 4) (β n)) (hsd : ∀ n, IsSelfDual g o (β n))
    (hβ₀ : IsSmoothForm (𝓡 4) β₀) (hsd₀ : IsSelfDual g o β₀)
    (h : Tendsto β l (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) β₀)) (m : ℕ) :
    Tendsto (fun n => A.solvable_sliceOperator.embed m (S.sliceValue 0 (hβ n) (hsd n))) l
      (𝓝 (A.solvable_sliceOperator.embed m (S.sliceValue 0 hβ₀ hsd₀))) := by
  let F : α → SelfDualForms g o := fun n => (⟨β n, hβ n, hsd n⟩ : selfDualFormsSubmodule g o)
  let F₀ : SelfDualForms g o := (⟨β₀, hβ₀, hsd₀⟩ : selfDualFormsSubmodule g o)
  have hF : Tendsto F l (𝓝 F₀) := SelfDualForms.tendsto_nhds.2 h
  have e : ∀ η : SelfDualForms g o, A.solvable_sliceOperator.embed m
      (S.sliceValue 0 η.isSmooth η.isSelfDual) =
        -A.solvable_sliceOperator.embed m (S.perturbation η) := fun η =>
    (neg_eq_iff_eq_neg (a := A.solvable_sliceOperator.embed m (S.perturbation η))
      (b := A.solvable_sliceOperator.embed m (S.sliceValue 0 η.isSmooth η.isSelfDual))).2
        ((congrArg (A.solvable_sliceOperator.embed m) (S.perturbation_apply η)).trans
          (LinearMap.map_neg _ _)) |>.symm
  refine (congrArg 𝓝 (e F₀)).symm ▸ ?_
  exact (((A.continuous_embed_perturbation m).tendsto F₀).comp hF).neg.congr
    fun n => (e (F n)).symm

end Manifold.SpincStructureFour.DeterminantConnection

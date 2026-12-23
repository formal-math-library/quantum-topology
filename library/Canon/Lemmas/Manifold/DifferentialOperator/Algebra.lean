/-
Further algebra of differential operators between bundles.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.Basic

/-!
# Further algebra of differential operators

## Main results

* `Manifold.IsDifferentialOperator.sub`, `Manifold.IsDifferentialOperator.sum`: differences and
  finite sums.
* `Manifold.isDifferentialOperator_of_pointwise`: pointwise linear maps have order zero.
* `Manifold.isDifferentialOperator_one_of_leibniz`: derivations have order one.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {D D₁ : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}

/-- The zero map has every order. -/
theorem IsDifferentialOperator.zero_map (m : ℕ) :
    IsDifferentialOperator m (0 : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) :=
  IsDifferentialOperator.mono (Nat.zero_le m) fun f => commutatorFun_zero f

/-- Differences keep the order. -/
theorem IsDifferentialOperator.sub {m : ℕ} (h : IsDifferentialOperator m D)
    (h₁ : IsDifferentialOperator m D₁) : IsDifferentialOperator m (D - D₁) := by
  have e : D - D₁ = D + (-1 : 𝕜) • D₁ := LinearMap.ext fun s => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul 𝕜 (D₁ s)).symm)
  exact e ▸ h.add (h₁.const_smul (-1))

/-- Finite sums keep the order. -/
theorem IsDifferentialOperator.sum {m : ℕ} {κ : Type*} (s : Finset κ)
    {P : κ → contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}
    (h : ∀ a ∈ s, IsDifferentialOperator m (P a)) : IsDifferentialOperator m (∑ a ∈ s, P a) :=
  Finset.sum_induction P _ (fun _ _ ha hb => ha.add hb) (.zero_map m) h

/-- A map acting pointwise by linear maps of the fibres has order zero. -/
theorem isDifferentialOperator_of_pointwise (L : ∀ x, V x →ₗ[𝕜] W x)
    (h : ∀ s x, (D s).1 x = L x (s.1 x)) : IsDifferentialOperator 0 D :=
  isDifferentialOperator_zero_iff.2 fun f s x => by
    rw [h, h, contMDiffSections.smulFun_apply, map_smul]

/-- A map satisfying the rule of Leibniz against smooth real functions, with some function as
the derivative of each, has order one. -/
theorem isDifferentialOperator_one_of_leibniz
    {X : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F V}
    (d : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ → M → ℝ)
    (h : ∀ f s x, (X (contMDiffSections.smulFun f s)).1 x =
      (f x : 𝕜) • (X s).1 x + (d f x : 𝕜) • s.1 x) : IsDifferentialOperator 1 X := fun f => by
  refine isDifferentialOperator_of_pointwise (fun x => (d f x : 𝕜) • LinearMap.id) fun s x => ?_
  change (X (contMDiffSections.smulFun f s)).1 x - (f x : 𝕜) • (X s).1 x = _
  rw [h, add_sub_cancel_left]
  rfl

end Manifold

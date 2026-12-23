/-
The growth of contact forms along their Reeb fields.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The growth of contact forms

On the segment from a one-form `α` to a one-form `β` the integrals over closed orbits change. They
grow at the rate `m` at most if the difference `β - α` on the vectors in the kernels of the two-forms
lies between zero and `m` times the forms of the segment.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsGrowthAt`: this condition at a point.

## Main results

* `SeibergWitten.HeegaardPlug.isGrowthAt_pullback_iff`: it is invariant under local diffeomorphisms.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α β α' β' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} {m m' : ℝ} {x : M}

variable (I) in
/-- On the segment from `α` to `β` the one-forms do not vanish on the kernels of their differentials at
the point `x`, and there they grow, at the rate `m` at most. -/
def IsGrowthAt (α β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (m : ℝ) (x : M) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : TangentSpace I x, w ≠ 0 →
    (∀ v, (1 - s) * extDeriv I α x ![w, v] + s * extDeriv I β x ![w, v] = 0) →
      let l := (1 - s) * α x ![w] + s * β x ![w]
      l ≠ 0 ∧ (β x ![w] - α x ![w]) * l ∈ Icc 0 (m * l ^ 2)

theorem IsGrowthAt.mono (h : IsGrowthAt I α β m x) (hm : m ≤ m') : IsGrowthAt I α β m' x :=
  fun s hs w hw hk => ⟨(h s hs w hw hk).1, (h s hs w hw hk).2.1,
    (h s hs w hw hk).2.2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

theorem IsGrowthAt.congr (h : IsGrowthAt I α β m x) (hα : ∀ᶠ y in 𝓝 x, α' y = α y)
    (hβ : ∀ᶠ y in 𝓝 x, β' y = β y) : IsGrowthAt I α' β' m x := by
  intro s hs w hw hk
  rw [extDeriv_congr_of_eventuallyEq hα, extDeriv_congr_of_eventuallyEq hβ] at hk
  rw [hα.self_of_nhds, hβ.self_of_nhds]
  exact h s hs w hw hk

/-- The growth is invariant under local diffeomorphisms. -/
theorem isGrowthAt_pullback_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {f : N → M} {x : N}
    (hf : IsLocalDiffeomorphAt I' I ∞ f x) (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) :
    IsGrowthAt I' (pullback I' I f α) (pullback I' I f β) m x ↔ IsGrowthAt I α β m (f x) := by
  have hf' : ∀ᶠ x' in 𝓝 x, ContMDiffAt I' I ∞ f x' := by
    obtain ⟨Φ, hx, hΦ⟩ := hf
    filter_upwards [Φ.open_source.mem_nhds hx] with x' hx'
    exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hx', hΦ⟩
  let A := hf.mfderivToContinuousLinearEquiv (by simp)
  have h1 (γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (v) :
      pullback I' I f γ x ![v] = γ (f x) ![A v] := by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have h2 (γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (hγ : IsSmoothForm I γ) (v v') :
      extDeriv I' (pullback I' I f γ) x ![v, v'] = extDeriv I γ (f x) ![A v, A v'] := by
    rw [extDeriv_pullback_apply hf' (hγ.differentiableWithinAt _), pullback_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [IsGrowthAt, h1, h2 α hα, h2 β hβ]
  refine forall₂_congr fun s _ => ⟨fun h w hw hk => ?_, fun h w hw hk => ?_⟩
  · simpa only [A.apply_symm_apply] using h (A.symm w) (by simpa using hw) fun v => by
      rw [A.apply_symm_apply]
      exact hk (A v)
  · refine h (A w) (by simpa using hw) fun v => ?_
    rw [← A.apply_symm_apply v]
    exact hk (A.symm v)

end SeibergWitten.HeegaardPlug

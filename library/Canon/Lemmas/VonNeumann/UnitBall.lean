import Canon.Lemmas.VonNeumann.VectorSum

/-!
# Completeness of the unit ball in the 2-norm

For a square-summable family `ξ` whose vector-sum functional is faithful on a von Neumann algebra
`N`, the image of the unit ball `{h ∈ N | ‖h‖ ≤ 1}` under `h ↦ (h ξ_i)_i` is closed in `ℓ²`
(`VonNeumannAlgebra.isClosed_image_ampApply_ball`): the unit ball of `N` is complete for the
2-norm of the functional.
-/

open scoped InnerProductSpace ComplexOrder ENNReal
open Filter Topology

namespace VonNeumannAlgebra

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the vector-sum functional of `ξ` is faithful on the von Neumann algebra `N`, the image of
the unit ball `{h ∈ N | ‖h‖ ≤ 1}` under `h ↦ (h ξ_i)_i` is closed in `ℓ²`. -/
theorem isClosed_image_ampApply_ball (N : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    (hf : ∀ a ∈ N, ampApply ξ a = 0 → a = 0) :
    IsClosed (ampApply ξ '' {h : H →L[ℂ] H | h ∈ N ∧ ‖h‖ ≤ 1}) := by
  apply IsSeqClosed.isClosed
  intro u η hu hlim
  choose h hh using hu
  have hN : ∀ n, h n ∈ N := fun n => (hh n).1.1
  have hnorm : ∀ n, ‖h n‖ ≤ 1 := fun n => (hh n).1.2
  have hu' : ∀ n, ampApply ξ (h n) = u n := fun n => (hh n).2
  have hcoord : ∀ i, Tendsto (fun n => h n (ξ i)) atTop (𝓝 (η i)) := by
    intro i
    have h2 := ((lp.evalCLM ℂ (fun _ : ι => H) 2 i).continuous.tendsto η).comp hlim
    have h3 : (fun n => h n (ξ i)) = (lp.evalCLM ℂ (fun _ : ι => H) 2 i) ∘ u := by
      funext n
      rw [Function.comp_apply, ← hu' n]
      rfl
    rw [h3]
    exact h2
  set D₀ := Submodule.span ℂ {x : H | ∃ a' ∈ N.commutant, ∃ i, x = a' (ξ i)} with hD₀
  have hconv : ∀ x ∈ D₀, ∃ y, Tendsto (fun n => h n x) atTop (𝓝 y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a', ha', i, rfl⟩ := hx
      refine ⟨a' (η i), ?_⟩
      have e : (fun n => h n (a' (ξ i))) = fun n => a' (h n (ξ i)) := by
        funext n
        have h2 := (mem_commutant_iff.mp ha') (h n) (hN n)
        exact congrArg (fun T : H →L[ℂ] H => T (ξ i)) h2
      rw [e]
      exact (a'.continuous.tendsto _).comp (hcoord i)
    | zero => exact ⟨0, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨w, hw⟩ := hz
      exact ⟨y + w, by simpa using hy.add hw⟩
    | smul c x _ hx =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨c • y, by simpa using hy.const_smul c⟩
  have hdense : Dense (D₀ : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact topologicalClosure_span_commutant_eq_top N ξ hf
  have hcauchy : ∀ x, CauchySeq fun n => h n x :=
    cauchySeq_apply_of_dense h hnorm hdense fun y hy => (hconv y hy).choose_spec.cauchySeq
  have hex : ∀ x, ∃ y, Tendsto (fun n => h n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hcauchy x)
  choose f hf' using hex
  have hpi : Tendsto (fun n x => h n x) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf'
  set g := continuousLinearMapOfTendsto h hpi with hg
  have hgt : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (g x)) := hf'
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · rw [← N.commutant_commutant, mem_commutant_iff]
    intro a' ha'
    ext x
    have l1 : Tendsto (fun n => a' (h n x)) atTop (𝓝 (a' (g x))) :=
      (a'.continuous.tendsto _).comp (hgt x)
    have l2 : Tendsto (fun n => h n (a' x)) atTop (𝓝 (g (a' x))) := hgt (a' x)
    have e : (fun n => a' (h n x)) = fun n => h n (a' x) := by
      funext n
      have h2 := (mem_commutant_iff.mp ha') (h n) (hN n)
      exact (congrArg (fun T : H →L[ℂ] H => T x) h2).symm
    rw [e] at l1
    exact tendsto_nhds_unique l1 l2
  · refine ContinuousLinearMap.opNorm_le_bound g zero_le_one fun x => ?_
    refine le_of_tendsto (hgt x).norm (Eventually.of_forall fun n => ?_)
    exact ((h n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg x))
  · ext i
    exact tendsto_nhds_unique (hgt (ξ i)) (hcoord i)

end VonNeumannAlgebra

/-
The eigenvectors of a self-adjoint operator with compact resolvent span a dense subspace.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic

/-!
# The eigenvectors of an operator with compact resolvent

The inverse of a bijective shift of a self-adjoint operator with compact resolvent is a compact
self-adjoint operator with the same eigenvectors, so these span a dense subspace.  If a power of the
inverse takes its values in a Banach space with a finer norm, finite sums of eigenvectors are dense
in its image for that norm as well.

## Main results

* `SpectralFlow.CompactResolvent.topologicalClosure_span_eigenvectors`: the density.
* `SpectralFlow.CompactResolvent.exists_sum_eigenvectors_near`: the density for a finer norm.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- **The eigenvectors span a dense subspace.** -/
theorem topologicalClosure_span_eigenvectors (h : CompactResolvent j T) :
    (Submodule.span ℝ {v | ∃ (a : X) (μ : ℝ), T a = μ • j a ∧ j a = v}).topologicalClosure = ⊤ := by
  obtain ⟨c, hc⟩ := h.exists_bijective
  set e := equivOfBijective hc
  set S : 𝓗 →L[ℝ] 𝓗 := j ∘L (e.symm : 𝓗 →L[ℝ] X)
  have hS : S.IsSymmetric := fun x y => by
    have h1 := h.symm_sub_smul c (e.symm x) (e.symm y)
    rw [← equivOfBijective_apply hc, ← equivOfBijective_apply hc, e.apply_symm_apply,
      e.apply_symm_apply] at h1
    exact h1.symm
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff,
    ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (h.isCompactOperator_comp_symm e) hS]
  refine Submodule.orthogonal_le (iSup_le fun μ v hv => Submodule.subset_span ?_)
  have hv' : j (e.symm v) = μ • v := End.mem_eigenspace_iff.1 hv
  have hT : T (e.symm v) = v + c • j (e.symm v) := by
    have h1 := e.apply_symm_apply v
    rw [equivOfBijective_apply, _root_.sub_apply, _root_.smul_apply] at h1
    exact sub_eq_iff_eq_add.1 h1
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [zero_smul] at hv'
    refine ⟨0, 0, by simp, ?_⟩
    rw [map_zero, ← e.apply_symm_apply v, h.injective (hv'.trans (map_zero j).symm), map_zero]
  · refine ⟨μ⁻¹ • e.symm v, c + μ⁻¹, ?_, ?_⟩
    · rw [map_smul, map_smul, hT, hv', smul_add, smul_comm μ⁻¹ c, inv_smul_smul₀ hμ, add_smul,
        add_comm]
    · rw [map_smul, hv', inv_smul_smul₀ hμ]

/-- **Finite sums of eigenvectors are dense for a finer norm.**  Let the image of a power of the
resolvent lie in the Banach space `Z`.  Then each element of the image is a limit in `Z` of finite
sums of eigenvectors. -/
theorem exists_sum_eigenvectors_near (h : CompactResolvent j T) {c : ℝ}
    (hc : Function.Bijective (T - c • j)) (N : ℕ) {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {i : Z →L[ℝ] 𝓗} (hi : Function.Injective i)
    (hZ : ∀ y, ∃ z, i z = ((j ∘L ((equivOfBijective hc).symm : 𝓗 →L[ℝ] X)) ^ N) y) {z₀ : Z} {y₀ : 𝓗}
    (hz₀ : i z₀ = ((j ∘L ((equivOfBijective hc).symm : 𝓗 →L[ℝ] X)) ^ N) y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → X) (μ : Fin n → ℝ) (z : Z), (∀ l, T (a l) = μ l • j (a l)) ∧
      i z = ∑ l, j (a l) ∧ ‖z - z₀‖ < ε := by
  set e := equivOfBijective hc
  set R : 𝓗 →L[ℝ] 𝓗 := (j ∘L (e.symm : 𝓗 →L[ℝ] X)) ^ N
  choose f hf using hZ
  set F : 𝓗 →ₗ[ℝ] Z :=
    { toFun := f
      map_add' := fun x y => hi (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun r x => hi (by rw [map_smul, hf, hf, map_smul, RingHom.id_apply]) }
  have hF : Continuous F := F.continuous_of_isClosed_graph <| by
    have : (F.graph : Set (𝓗 × Z)) = {p | i p.2 = R p.1} := Set.ext fun p =>
      ⟨fun hp => (congrArg i hp).trans (hf p.1), fun hp => hi (hp.trans (hf p.1).symm)⟩
    rw [this]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hz : F y₀ = z₀ := hi ((hf y₀).trans hz₀.symm)
  have hy₀ : y₀ ∈ closure (Submodule.span ℝ {v | ∃ (a : X) (μ : ℝ), T a = μ • j a ∧ j a = v} :
      Set 𝓗) := by
    rw [← Submodule.topologicalClosure_coe, h.topologicalClosure_span_eigenvectors]
    trivial
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.1 hy₀ _ (hF.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (F y₀) hε))
  obtain ⟨n, r, g, rfl⟩ := Submodule.mem_span_set'.1 hyD
  choose a μ haT haj using fun l => (g l).2
  have hS : ∀ l, (j ∘L (e.symm : 𝓗 →L[ℝ] X)) (j (a l)) = (μ l - c)⁻¹ • j (a l) := fun l => by
    have h1 : e (a l) = (μ l - c) • j (a l) := by
      rw [equivOfBijective_apply, _root_.sub_apply, _root_.smul_apply, haT, sub_smul]
    rcases eq_or_ne (μ l - c) 0 with h0 | h0
    · rw [h0, zero_smul] at h1
      have h2 : a l = 0 := by rw [← e.symm_apply_apply (a l), h1, map_zero]
      rw [h2, map_zero, map_zero, smul_zero]
    · have h2 : j (a l) = e ((μ l - c)⁻¹ • a l) := by rw [map_smul, h1, inv_smul_smul₀ h0]
      conv_lhs => rw [h2]
      simp
  have hR : ∀ (l) (m : ℕ), ((j ∘L (e.symm : 𝓗 →L[ℝ] X)) ^ m) (j (a l)) =
      (μ l - c)⁻¹ ^ m • j (a l) := fun l m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hS, smul_smul, pow_succ]
  refine ⟨n, fun l => (r l * (μ l - c)⁻¹ ^ N) • a l, μ, F (∑ l, r l • (g l : 𝓗)), fun l => ?_,
    ?_, ?_⟩
  · rw [map_smul, map_smul, haT, smul_comm]
  · rw [show i (F _) = R _ from hf _, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, ← haj, hR l N, smul_smul, map_smul]
  · rw [← dist_eq_norm, ← hz]
    exact hy

end SpectralFlow.CompactResolvent

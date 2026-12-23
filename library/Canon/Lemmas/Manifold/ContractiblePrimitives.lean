/-
Closed forms of positive degree on a contractible open set have primitives.
-/
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.DifferentialForm.PullbackAt
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.ClosedManifold
import Canon.Lemmas.SingularHomology.ContractibleCycles

/-!
# Closed forms on contractible manifolds

Let `M` be a σ-compact manifold without boundary.  If `M` is contractible as a topological space,
every smooth closed real form of positive degree is exact: all its periods vanish, and the de Rham
theorem applies.  The same holds for the forms on an open subset of a manifold that is
contractible.  No smoothness is asked of the contraction.

## Main results

* `Manifold.exists_extDeriv_eq_of_contractibleSpace`
* `Manifold.exists_extDeriv_eq_on_of_contractibleSpace`
-/

open Set TopologicalSpace SingularSubdivision
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open DeRhamPeriods FurtherNotions.WeightFiltration

variable {p : ℕ}

/-- The case of a manifold charted over a Euclidean space. -/
theorem exists_extDeriv_eq_euclidean {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ContractibleSpace M]
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (p + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (hd : extDeriv (𝓡 n) η = 0) :
    ∃ θ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) θ ∧ extDeriv (𝓡 n) θ = η := by
  have h := isPeriodDetermined_manifold (n := n) (M := M)
  have h0 : ∀ {k : ℕ} {r : SChain M k}, r ∈ chainsIn (∅ : Set M) k → r = 0 := fun {k r} hr =>
    Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
      hr hσ ⟨stdSimplex.vertex 0, rfl⟩
  have hc := mem_cocyclesOn_unrestricted.2 ⟨hη, hd⟩
  obtain ⟨θ, hθ, hθd⟩ := h.mem_coboundariesOn_univ hc fun z hz => by
    obtain ⟨w, hw⟩ := exists_sbdry_eq_of_contractibleSpace (h0 hz.2)
    exact schainIntegral_eq_zero_of_mem_relBoundaries
      (fun q U _ η _ r hr => by rw [h0 (chainsIn_mono inter_subset_right hr.2), map_zero])
      isOpen_univ hc
      (h.mem_relBoundaries_of_eq hz (zero_mem _) (by rw [add_zero, hw]))
  exact ⟨θ, isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ x (mem_univ x)).1,
    funext fun x => hθd x (mem_univ x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Every closed form of positive degree on a contractible manifold is exact.** -/
theorem exists_extDeriv_eq_of_contractibleSpace [SigmaCompactSpace M] [ContractibleSpace M]
    {η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hd : extDeriv I η = 0) :
    ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ, IsSmoothForm I θ ∧ extDeriv I θ = η := by
  obtain ⟨M', _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanSpace I rfl ∞ M
  have : T2Space M' := Φ.toHomeomorph.t2Space
  have : ContractibleSpace M' := Φ.toHomeomorph.symm.contractibleSpace
  have : SigmaCompactSpace M' := Φ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨θ, hθ, hθd⟩ := exists_extDeriv_eq_euclidean (hη.pullback Φ.symm.contMDiff) (by
    rw [extDeriv_pullback hη Φ.symm.contMDiff, hd, pullback_zero])
  refine ⟨pullback I _ Φ θ, hθ.pullback Φ.contMDiff, ?_⟩
  rw [extDeriv_pullback hθ Φ.contMDiff, hθd]
  funext x
  rw [← pullback_comp (Φ.symm.contMDiff.mdifferentiable (by simp))
    (Φ.contMDiff.mdifferentiable (by simp)), show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply,
    pullback_id]

/-- **Every closed form of positive degree on a contractible open set is exact there.** -/
theorem exists_extDeriv_eq_on_of_contractibleSpace {U : Set M} (hU : IsOpen U)
    [SigmaCompactSpace U] [ContractibleSpace U]
    {η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (hη : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x))
    (hd : ∀ x ∈ U, extDeriv I η x = 0) :
    ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      (∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x θ) (range I) (extChartAt I x x)) ∧
      ∀ x ∈ U, extDeriv I θ x = η x := by
  classical
  let V : Opens M := ⟨U, hU⟩
  have : SigmaCompactSpace V := ‹SigmaCompactSpace U›
  have : ContractibleSpace V := ‹ContractibleSpace U›
  have hext : ∀ {k : ℕ} {ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (x : V),
      ContDiffWithinAt ℝ ∞ (formInChartB I (x : M) ζ) (range I) (extChartAt I (x : M) x) →
      extDeriv I (pullback I I (Subtype.val : V → M) ζ) x =
        (show E [⋀^Fin (k + 1)]→L[ℝ] ℝ from extDeriv I ζ (x : M)) := fun x h => by
    rw [extDeriv_pullback_apply_of_contMDiffAt (contMDiff_subtype_val x)
      (h.differentiableWithinAt (by simp)), pullback_subtypeVal_apply]
  have hsm : ∀ {k : ℕ} {ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (x : V),
      ContDiffWithinAt ℝ ∞ (formInChartB I x (pullback I I (Subtype.val : V → M) ζ)) (range I)
        (extChartAt I x x) ↔
      ContDiffWithinAt ℝ ∞ (formInChartB I (x : M) ζ) (range I) (extChartAt I (x : M) x) :=
    fun {k ζ} x => by
      have h := formInChartB_pullback_subtypeVal_eventuallyEq V ζ x
      exact ⟨fun hx => hx.congr_of_eventuallyEq h.symm (h.symm.self_of_nhdsWithin
        (mem_range_self _)), fun hx => hx.congr_of_eventuallyEq h (h.self_of_nhdsWithin
        (mem_range_self _))⟩
  obtain ⟨θ, hθ, hθd⟩ := exists_extDeriv_eq_of_contractibleSpace (I := I)
    (η := pullback I I (Subtype.val : V → M) η)
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hsm x).2 (hη x x.2))
    (funext fun x => (hext x (hη x x.2)).trans (hd x x.2))
  set Θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ := fun y =>
    if h : y ∈ V then (show E [⋀^Fin p]→L[ℝ] ℝ from θ ⟨y, h⟩) else 0 with hΘ
  have hΘV : pullback I I (Subtype.val : V → M) Θ = θ := by
    funext y
    rw [pullback_subtypeVal_apply]
    exact dif_pos y.2
  have hΘs : ∀ x : V, ContDiffWithinAt ℝ ∞ (formInChartB I (x : M) Θ) (range I)
      (extChartAt I (x : M) x) := fun x => (hsm x).1 (by rw [hΘV]; exact hθ.contDiffWithinAt x)
  refine ⟨Θ, fun x hx => hΘs ⟨x, hx⟩, fun x hx => ?_⟩
  have h1 := hext ⟨x, hx⟩ (hΘs ⟨x, hx⟩)
  rw [hΘV, hθd, pullback_subtypeVal_apply] at h1
  exact h1.symm

end Manifold

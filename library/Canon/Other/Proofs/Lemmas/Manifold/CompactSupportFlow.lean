import Canon.Other.Proofs.Lemmas.Manifold.Flow

/-!
# The flow of a field that vanishes outside a compact set

A vector field on a boundaryless manifold which vanishes outside a compact set has integral curves
for all times through every point, and the resulting flow is continuous in time and initial point
together near time zero.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}

/-- A smooth field vanishing outside a compact set has a flow: integral curves for all times with
the group law, smooth in both variables near time zero. -/
theorem exists_flow_of_eq_zero (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, v x = 0) :
    ∃ Φ : ℝ → M → M, (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ x, IsMIntegralCurve (fun t => Φ t x) v) ∧
      ∀ x, ∀ᶠ q in 𝓝 ((0 : ℝ), x),
        ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) q := by
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hex : ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
    intro x
    by_cases hx : x ∈ K
    · have hinv : ∀ (γ : ℝ → M) (t₀ ε : ℝ), γ t₀ ∈ K →
          IsMIntegralCurveOn γ v (Ioo (t₀ - ε) (t₀ + ε)) →
          ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), γ t ∈ K := by
        intro γ t₀ ε ht₀ hγ t ht
        by_contra hout
        have hc : IsMIntegralCurve (fun _ : ℝ => γ t) v := isMIntegralCurve_const (h _ hout)
        have ht₀' : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith [ht.1,
          ht.2], by linarith [ht.1, ht.2]⟩
        have heq : γ t₀ = γ t := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht hv1 hγ
          (hc.isMIntegralCurveOn _) rfl ht₀'
        exact hout (heq ▸ ht₀)
      obtain ⟨γ, h0, hγ, -⟩ := exists_isMIntegralCurve_of_isCompact hv1 hK
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hinv hx
      exact ⟨γ, h0, hγ⟩
    · exact ⟨fun _ => x, rfl, isMIntegralCurve_const (h x hx)⟩
  choose γ hγ0 hγ using hex
  exact ⟨fun t x => γ x t, hγ0, integralFlow_add hv hγ0 hγ, hγ,
    eventually_contMDiffAt_flow hv hγ0 hγ⟩

/-- The flow of a field vanishing outside a compact set is smooth in time and initial point
together. -/
theorem contMDiff_flow_of_eq_zero {Φ : ℝ → M → M}
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) v)
    {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, v x = 0) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := by
  have hnear := eventually_contMDiffAt_flow hv h0 hΦ
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually
      (P := fun t x => ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) (t, x))
      (x₀ := (0 : ℝ)) fun x _ => hnear x)
  refine contMDiff_flow_of_small hv h0 hΦ hε fun t ht x => ?_
  by_cases hx : x ∈ K
  · exact (hεP (y := t) (by simpa [Real.dist_eq] using ht) x hx).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact (congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hv.of_le (by simp))
    (hΦ y) (isMIntegralCurve_const (h y hy)) (h0 y)) t)

end Canon

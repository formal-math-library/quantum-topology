/-
Hamilton's theorem on positive Ricci curvature from the short-time theory of Ricci flow.
-/
import Canon.Lemmas.RicciFlow.MaximalFlow
import Canon.Lemmas.Riemannian.PositiveRicci.ChartLimit
import Canon.Lemmas.Riemannian.PositiveRicci.DerivBound
import Canon.Lemmas.Riemannian.PositiveRicci.FlowLimit
import Canon.Lemmas.Riemannian.PositiveRicci.LimitInput
import Canon.Lemmas.Riemannian.PositiveRicci.LimitMetric
import Canon.Lemmas.Riemannian.PositiveRicci.PinchedFlow
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarBounds
import Canon.Lemmas.Riemannian.PositiveRicci.TimeLimit

/-!
# Hamilton's theorem from the short-time theory

* `Riemannian.Global.IsPinchedFlow.exists_chart_limit`: in a chart `R g` converges, as `t → T`, to
  a metric of constant curvature `1/6`.
* `Riemannian.exists_hasConstantCurvature_of_shortTime`: a closed connected 3-manifold of positive
  Ricci curvature has a metric of constant positive curvature, given short-time existence,
  uniqueness and blow-up of Ricci flows.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ d C : ℝ}

/-- In a chart `R g` converges, as `t → T`, to a metric of constant curvature `1/6`. -/
theorem Global.IsPinchedFlow.exists_chart_limit [ConnectedSpace M]
    (h : Global.IsPinchedFlow g T ρ d C) (hT : 0 < T)
    (hblow : ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x, B < curvatureNorm (g t) x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) :
    ∃ H, (∀ y ∈ e.target, Tendsto
        (fun t => Global.scal (g t) (e.symm y) • chartMetric (g t).inner e y) (𝓝[<] T) (𝓝 (H y))) ∧
      (∀ y ∈ e.target, ∀ v, v ≠ 0 → 0 < H y v v) ∧ ContDiffOn ℝ ∞ H e.target ∧
      ∀ y ∈ e.target, ∀ u v w,
        curvature H y u v w = (1 / 6 : ℝ) • (H y v w • u - H y u w • v) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hD := fun k hk => h.exists_derivSq_le k hk
  obtain ⟨C₁, hb⟩ := h.exists_hasScalarBounds hD
  obtain ⟨hψ, hψi, L, hL, hcmp⟩ := h.exists_comparable_of_bounds hb hT hblow x₀
  obtain ⟨H, hH⟩ := h.exists_tendstoUniformlyOn_of_bounds hb hT hblow e he
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using ⟨ht.1.le, ht.2⟩
  obtain ⟨hsc, hscpos, -⟩ := h.chart_bounds hL x₀ hcmp he
  have hHt : ∀ y ∈ e.target, Tendsto
      (fun t => Global.scal (g t) (e.symm y) • chartMetric (g t).inner e y) (𝓝[<] T) (𝓝 (H y)) :=
    fun y hy =>
      (hH {y} (singleton_subset_iff.2 hy) isCompact_singleton).tendsto_at (mem_singleton y)
  have hpos : ∀ y ∈ e.target, ∀ v, v ≠ 0 → 0 < H y v v := fun y hy v hv =>
    pos_of_tendsto_chartMetric (g 0) (r := fun t x => Global.scal (g t) x) (inv_pos.2 hL)
      (hev.mono fun t ht x w => ((hcmp t ht x).2.2 w).1) he hy (hHt y hy) hv
  have hlim := Coord.exists_limit_curvature (G := fun t => chartMetric (g t).inner e) (κ := 1 / 6)
    (T := T) (r := fun t => Coord.scal (chartMetric (g t).inner e))
    (Eventually.of_forall fun t => isMetricOn_chartMetric (g t) he)
    (hev.mono fun t ht =>
      ⟨Coord.contDiffOn_scal (isMetricOn_chartMetric (g t) he), hscpos t ht⟩)
    (h.tendstoUniformlyOn_logDeriv hT hL x₀ hψ hcmp hD he)
    (h.uniformCauchySeqOn_gamma hT hL x₀ hψ hcmp hψi hD he) ?_ hpos
    (h.tendsto_curvature_sub_isotropic hT hL x₀ hψ hcmp he)
  · exact ⟨H, hHt, hpos, hlim.1, hlim.2⟩
  · intro y hy
    obtain ⟨K, hKy, hKU, hKc⟩ := local_compact_nhds (e.open_target.mem_nhds hy)
    refine ⟨K, hKy, (hH K hKU hKc).congr (Eventually.of_forall fun t z hz => ?_)⟩
    show _ = Coord.scal (chartMetric (g t).inner e) z • chartMetric (g t).inner e z
    rw [hsc t z (hKU hz)]

/-- **Hamilton's theorem from the short-time theory.** If Ricci flows exist for short times, are
unique and have unbounded curvature at a finite maximal time, then a closed connected 3-manifold
with positive Ricci curvature has a metric of constant positive sectional curvature. -/
theorem exists_hasConstantCurvature_of_shortTime [ConnectedSpace M]
    (hex : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x),
      ∃ T > 0, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x),
        IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀)
    (huniq : ∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞
          (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t)
    (hblow : ∀ (T : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x)),
      IsMaximalRicciFlow g T → ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : M, B < curvatureNorm (g t) x)
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hg₀ : HasPositiveRicciCurvature g₀) :
    ∃ (g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (κ : ℝ), 0 < κ ∧ HasConstantCurvature g' κ := by
  obtain ⟨T₁, hT₁, g₁, hg₁, h10⟩ := hex g₀
  obtain ⟨ρ, d, C, hp⟩ := exists_isPinchedFlow hg₁ hT₁ (h10 ▸ hg₀)
  have hρ : ∀ x, ρ ≤ Global.scal g₀ x := fun x => by
    have := hp.rho_le_scal 0 ⟨le_rfl, hT₁⟩ x
    rwa [h10] at this
  obtain ⟨T, hT, -, g, hmax, h0⟩ := exists_isMaximalRicciFlow hex huniq g₀
    fun T' g' hg' h0' => time_le_of_le_scal hg' hp.rho_pos fun x => h0' ▸ hρ x
  obtain ⟨ρ', d', C', hq⟩ := exists_isPinchedFlow hmax.1 hT (h0 ▸ hg₀)
  obtain ⟨g', hg'⟩ := exists_hasConstantCurvature_of_tendsto (l := 𝓝[<] T) (g := g)
    (r := fun t x => Global.scal (g t) x) (κ := 1 / 6)
    fun e he => hq.exists_chart_limit hT (hblow T g hmax) he
  exact ⟨g', 1 / 6, by norm_num, hg'⟩

end Riemannian

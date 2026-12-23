/-
The DeTurck diffeomorphisms in the charts of the manifold.
-/
import Canon.Lemmas.RicciFlow.Pullback.Flow
import Canon.Lemmas.RicciFlow.Pullback.SquareTime
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The DeTurck diffeomorphisms in charts

Let `Ψ` be the flow of `-W` in the parameter `s`, with `t = s ^ 2`
(`Riemannian.DeTurck.IsFlowOn.exists_flow`). Between two charts `e` and `e'` the map at the time
`t` reads `y ↦ e' (Ψ (√t, e.symm y))`.

* `Riemannian.DeTurck.IsFlowOn.exists_localMap`: near each time and point it is smooth up to
  `t = 0` and moves with the velocity `-W`.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.DeTurck

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T : ℝ}

/-- The map at the time `t` between two charts. -/
noncomputable def localMap (Ψ : ℝ × M → M)
    (e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  e' (Ψ (√t, e.symm y))

/-- **The maps at the times `t` in charts**: near each time and point they are smooth, up to
`t = 0`, and move with the velocity `-W`. -/
theorem IsFlowOn.exists_localMap (hh : IsFlowOn b h T) (hT : 0 < T) {Ψ : ℝ × M → M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Ψ)
    (hΨe : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ∀ s ∈ Ioo (-√(T / 2)) (√(T / 2)), ∀ x, Ψ (s, x) ∈ e.source →
        HasDerivAt (fun σ => e (Ψ (σ, x)))
          ((2 * s) • velocityIn b h e (s ^ 2) (e (Ψ (s, x)))) s)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 (T / 2))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ e.target) :
    ∃ e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∃ (I : Set ℝ) (X' : Set (EuclideanSpace ℝ (Fin n))),
      I.OrdConnected ∧ I.Nontrivial ∧ I ⊆ Ico 0 (T / 2) ∧ t₀ ∈ I ∧
      I ∈ 𝓝[Ico 0 (T / 2)] t₀ ∧ IsOpen X' ∧ y₀ ∈ X' ∧ X' ⊆ e.target ∧
      (∀ t ∈ I, ∀ y ∈ X', Ψ (√t, e.symm y) ∈ e'.source) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => localMap Ψ e e' p.1 p.2)
        (I ×ˢ X') ∧
      ∀ t ∈ I, ∀ y ∈ X', HasDerivWithinAt (fun σ => localMap Ψ e e' σ y)
        (velocityIn b h e' t (localMap Ψ e e' t y)) I t := by
  set a := √(T / 2)
  set x₁ := Ψ (√t₀, e.symm y₀)
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) x₁
  have he' := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x₁
  refine ⟨e', he', ?_⟩
  -- the flow between the two charts
  set Q : ℝ × EuclideanSpace ℝ (Fin n) → M := fun p => Ψ (p.1, e.symm p.2)
  have hQ : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ Q
      ((univ : Set ℝ) ×ˢ e.target) := by
    refine hΨ.comp_contMDiffOn ?_
    exact (contDiff_fst.contMDiff.contMDiffOn).prodMk
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  set O : Set (ℝ × EuclideanSpace ℝ (Fin n)) := (Ioo (-a) a ×ˢ e.target) ∩ Q ⁻¹' e'.source
  have hO : IsOpen O :=
    (hQ.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)).isOpen_inter_preimage
      (isOpen_Ioo.prod e.open_target) e'.open_source
  set Ψe : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p => e' (Q p)
  have hΨc : ContDiffOn ℝ ∞ Ψe O :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he')).comp
        (hQ.mono fun p hp => ⟨mem_univ _, hp.1.2⟩) fun p hp => hp.2)
  have hΨd : ∀ p ∈ O, HasDerivAt (fun σ => Ψe (σ, p.2))
      ((2 * p.1) • velocityIn b h e' (p.1 ^ 2) (Ψe p)) p.1 := fun p hp =>
    hΨe e' he' p.1 hp.1.1 (e.symm p.2) hp.2
  have hsq : ∀ t ∈ Ico 0 (T / 2), √t ∈ Ioo (-a) a := fun t ht =>
    ⟨(neg_lt_zero.2 (Real.sqrt_pos.2 (half_pos hT))).trans_le (Real.sqrt_nonneg t),
      Real.sqrt_lt_sqrt ht.1 ht.2⟩
  have hp₀ : (√t₀, y₀) ∈ O :=
    ⟨⟨hsq t₀ ht₀, hy₀⟩, mem_chart_source (EuclideanSpace ℝ (Fin n)) x₁⟩
  obtain ⟨J, X', hJ, hX', hJmem, hy₀X, hJX⟩ := isOpen_prod_iff.1 hO (√t₀) y₀ hp₀
  have hXe : X' ⊆ e.target := fun y hy => (hJX (mk_mem_prod hJmem hy)).1.2
  obtain rfl | ht₀pos := ht₀.1.eq_or_lt
  · -- the initial time
    rw [Real.sqrt_zero] at hJmem
    obtain ⟨r₀, hr₀, hr₀J⟩ := Metric.isOpen_iff.1 hJ 0 hJmem
    set r := min r₀ a
    have hr : 0 < r := lt_min hr₀ (Real.sqrt_pos.2 (half_pos hT))
    have hra : r ^ 2 ≤ T / 2 := by
      have h1 := pow_le_pow_left₀ hr.le (min_le_right r₀ a) 2
      rwa [Real.sq_sqrt (half_pos hT).le] at h1
    have hJr : Ioo (-r) r ×ˢ X' ⊆ O := fun p hp => hJX ⟨hr₀J (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.2 hp.1).trans_le (min_le_left r₀ a)), hp.2⟩
    have hS : SquareTime.IsSolution
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => velocityIn b h e' p.1 p.2) e'.target T r X' Ψe :=
      { isOpen_space := e'.open_target
        isOpen_param := hX'
        radius_pos := hr
        sq_radius_le := by linarith
        contDiffOn_field := hh.contDiffOn_velocityIn hT he'
        contDiffOn_sol := hΨc.mono hJr
        mem := fun s hs y hy => e'.map_source (hJr (mk_mem_prod hs hy)).2
        equation := fun s hs y hy => hΨd (s, y) (hJr ⟨hs, hy⟩) }
    refine ⟨Ico 0 (r ^ 2), X', ordConnected_Ico, ?_, Ico_subset_Ico_right hra,
      left_mem_Ico.2 (by positivity), ?_, hX', hy₀X, hXe, ?_, hS.contDiffOn,
      fun t ht y hy => hS.hasDerivWithinAt ht hy⟩
    · exact ⟨0, left_mem_Ico.2 (by positivity), r ^ 2 / 2,
        ⟨by positivity, half_lt_self (by positivity)⟩, (half_pos (pow_pos hr 2)).ne⟩
    · exact nhdsWithin_mono _ Ico_subset_Ici_self (Ico_mem_nhdsGE (pow_pos hr 2))
    · exact fun t ht y hy => (hJr (mk_mem_prod (hS.sqrt_mem ht) hy)).2
  · -- a positive time
    have hN : Ioo 0 (T / 2) ∩ Real.sqrt ⁻¹' J ∈ 𝓝 t₀ :=
      inter_mem (Ioo_mem_nhds ht₀pos ht₀.2)
        (Real.continuous_sqrt.continuousAt.preimage_mem_nhds (hJ.mem_nhds hJmem))
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
    set I := Metric.ball t₀ δ
    have hmem : ∀ t ∈ I, ∀ y ∈ X', (√t, y) ∈ O := fun t ht y hy => hJX (mk_mem_prod (hδN ht).2 hy)
    refine ⟨I, X', ?_, ?_, fun t ht => Ioo_subset_Ico_self (hδN ht).1, Metric.mem_ball_self hδ,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₀ hδ), hX', hy₀X, hXe,
      fun t ht y hy => (hmem t ht y hy).2, ?_, ?_⟩
    · exact (convex_ball t₀ δ).ordConnected
    · refine ⟨t₀, Metric.mem_ball_self hδ, t₀ + δ / 2, ?_, by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    · refine hΨc.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) => (√p.1, p.2))
        (fun p hp => ?_) fun p hp => hmem p.1 hp.1 p.2 hp.2
      exact ((Real.contDiffAt_sqrt (hδN hp.1).1.1.ne').comp p contDiffAt_fst).prodMk
        contDiffAt_snd |>.contDiffWithinAt
    · intro t ht y hy
      have ht0 : 0 < t := (hδN ht).1.1
      have h1 := (hΨd (√t, y) (hmem t ht y hy)).scomp t (Real.hasDerivAt_sqrt ht0.ne')
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only
      rw [smul_smul, Real.sq_sqrt ht0.le, one_div_mul_cancel (by positivity), one_smul]
      rfl

end Riemannian.DeTurck

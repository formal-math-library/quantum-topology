import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Changing the height in a collar

A height on a collar of a closed manifold, zero on the boundary and rising from it, is extended to
a diffeomorphism of the collar that keeps the vertical lines and the points above a given level:
the height is continued with slope one soon after it starts, and the small difference is then
undone slowly.

## Main results

* `Canon.exists_heightChange`
-/

noncomputable section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

/-- The identity up to `a`, continued with slope falling from one to zero until `2 * a`. -/
def softClamp (a t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition ((s - a) / a))

section SoftClamp

variable {a : ℝ}

lemma continuous_slope (a : ℝ) :
    Continuous fun s : ℝ ↦ 1 - Real.smoothTransition ((s - a) / a) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp (by fun_prop))

lemma hasDerivAt_softClamp (a t : ℝ) :
    HasDerivAt (softClamp a) (1 - Real.smoothTransition ((t - a) / a)) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_slope a).intervalIntegrable _ _)
    ((continuous_slope a).stronglyMeasurableAtFilter _ _) (continuous_slope a).continuousAt

lemma contDiff_softClamp (a : ℝ) : ContDiff ℝ ∞ (softClamp a) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_softClamp a t).differentiableAt, ?_⟩
  rw [show deriv (softClamp a) = fun t ↦ 1 - Real.smoothTransition ((t - a) / a) from
    funext fun t ↦ (hasDerivAt_softClamp a t).deriv]
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a))

lemma monotone_softClamp (a : ℝ) : Monotone (softClamp a) :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_softClamp a t).differentiableAt) fun t ↦ by
    rw [(hasDerivAt_softClamp a t).deriv]
    linarith [Real.smoothTransition.le_one ((t - a) / a)]

lemma softClamp_of_le (ha : 0 < a) {t : ℝ} (ht : t ≤ a) : softClamp a t = t := by
  rw [softClamp, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ ?_]
  · simp
  · have : s ≤ a := hs.2.trans (max_le ha.le ht)
    show 1 - Real.smoothTransition ((s - a) / a) = 1
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),
      sub_zero]

lemma softClamp_nonneg (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ softClamp a t :=
  (softClamp_of_le ha ha.le).ge.trans (monotone_softClamp a ht)

lemma softClamp_le (ha : 0 < a) (t : ℝ) : softClamp a t ≤ 2 * a := by
  have h2 : softClamp a (2 * a) ≤ 2 * a := by
    calc softClamp a (2 * a) ≤ ∫ _ in (0 : ℝ)..2 * a, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((continuous_slope a).intervalIntegrable (μ := MeasureTheory.volume) _ _)
            intervalIntegrable_const fun s _ ↦ by
              linarith [Real.smoothTransition.nonneg ((s - a) / a)]
      _ = 2 * a := by simp
  rcases le_or_gt t (2 * a) with h | h
  · exact (monotone_softClamp a h).trans h2
  · refine le_of_eq_of_le ?_ h2
    have hz : (∫ s in (2 * a)..t, (1 - Real.smoothTransition ((s - a) / a))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
      · simp
      · rw [uIcc_of_le h.le] at hs
        show 1 - Real.smoothTransition ((s - a) / a) = 0
        rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith [hs.1])), sub_self]
    have := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * a) (c := t)
      ((continuous_slope a).intervalIntegrable _ _) ((continuous_slope a).intervalIntegrable _ _)
    rw [hz, add_zero] at this
    exact this.symm

end SoftClamp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The slices along the half line of a smooth function on a collar have derivatives, continuous
in the point and the height. -/
lemma heightDeriv_continuousOn {T : M × EuclideanHalfSpace 1 → ℝ}
    {O : Set (M × EuclideanHalfSpace 1)} (hO : IsOpen O)
    (hT : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ T O) :
    ContinuousOn (fun p : M × ℝ ↦ derivWithin (fun t ↦ T (p.1, halfLineMk t)) (Ici 0) p.2)
        {p | 0 ≤ p.2 ∧ (p.1, halfLineMk p.2) ∈ O} ∧
      ∀ p : M × ℝ, 0 ≤ p.2 → (p.1, halfLineMk p.2) ∈ O →
        DifferentiableWithinAt ℝ (fun t ↦ T (p.1, halfLineMk t)) (Ici 0) p.2 := by
  refine (forall_and (α := M × ℝ)
    (p := fun p ↦ p ∈ {p : M × ℝ | 0 ≤ p.2 ∧ (p.1, halfLineMk p.2) ∈ O} → ContinuousWithinAt
      (fun p : M × ℝ ↦ derivWithin (fun t ↦ T (p.1, halfLineMk t)) (Ici 0) p.2) _ p)
    (q := fun p ↦ 0 ≤ p.2 → (p.1, halfLineMk p.2) ∈ O →
      DifferentiableWithinAt ℝ (fun t ↦ T (p.1, halfLineMk t)) (Ici 0) p.2)).1 ?_
  intro p
  by_cases hp : 0 ≤ p.2 ∧ (p.1, halfLineMk p.2) ∈ O
  swap
  · exact ⟨fun h ↦ absurd h hp, fun h h' ↦ absurd ⟨h, h'⟩ hp⟩
  obtain ⟨x₀, t₀⟩ := p
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hh : ContinuousAt (fun r : E × ℝ ↦ (φ.symm r.1, halfLineMk r.2)) (φ x₀, t₀) :=
    ((continuousAt_extChartAt_symm x₀).comp (f := Prod.fst) (x := (φ x₀, t₀))
      continuousAt_fst).prodMk
      (continuous_halfLineMk.continuousAt.comp continuousAt_snd)
  have hev : ∀ᶠ r : E × ℝ in 𝓝 (φ x₀, t₀), r.1 ∈ φ.target ∧
      (φ.symm r.1, halfLineMk r.2) ∈ O := by
    refine (continuousAt_fst.eventually ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).and (hh.eventually (hO.mem_nhds ?_))
    show (φ.symm (φ x₀), halfLineMk t₀) ∈ O
    rw [hφ, extChartAt_to_inv]
    exact hp.2
  obtain ⟨V, W, hV, hxV, hW, htW, hVW⟩ := mem_nhds_prod_iff'.1 hev
  set S : Set (E × ℝ) := V ×ˢ (Ici (0 : ℝ) ∩ W)
  have hSu : UniqueDiffOn ℝ S := hV.uniqueDiffOn.prod ((uniqueDiffOn_Ici 0).inter hW)
  have hf : ContDiffOn ℝ ∞ (fun r : E × ℝ ↦ T (φ.symm r.1, halfLineMk r.2)) S := by
    refine (hT.comp ?_ fun r hr ↦ (hVW ⟨hr.1, hr.2.2⟩).2).contDiffOn
    exact ((contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
      fun r hr ↦ (hVW ⟨hr.1, hr.2.2⟩).1).prodMk
      (contMDiffOn_halfLineMk.comp contDiff_snd.contMDiff.contMDiffOn fun r hr ↦ hr.2.1)
  set f := fun r : E × ℝ ↦ T (φ.symm r.1, halfLineMk r.2)
  have hslice : ∀ y ∈ V, ∀ t ∈ Ici (0 : ℝ) ∩ W,
      HasDerivWithinAt (fun u ↦ T (φ.symm y, halfLineMk u)) (fderivWithin ℝ f S (y, t) (0, 1))
        (Ici 0) t := by
    intro y hy t ht
    have hd : HasDerivWithinAt (fun u ↦ T (φ.symm y, halfLineMk u))
        (fderivWithin ℝ f S (y, t) (0, 1)) (Ici 0 ∩ W) t :=
      ((hf.differentiableOn (by simp)) _ ⟨hy, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
        (f := fun u ↦ (y, u)) ((hasDerivWithinAt_const t _ y).prodMk (hasDerivWithinAt_id t _))
        fun u hu ↦ ⟨hy, hu⟩
    exact (hasDerivWithinAt_inter (hW.mem_nhds ht.2)).1 hd
  have hx₀ : φ x₀ ∈ V := hxV
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  swap
  · have := (hslice _ hx₀ t₀ ⟨hp.1, htW⟩).differentiableWithinAt
    rwa [hφ, extChartAt_to_inv] at this
  set U : Set (M × ℝ) := (φ.source ∩ φ ⁻¹' V) ×ˢ W
  have hU : IsOpen U :=
    ((continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hV).prod hW
  have hmem : (x₀, t₀) ∈ U := ⟨⟨mem_extChartAt_source x₀, hx₀⟩, htW⟩
  refine (continuousWithinAt_inter (hU.mem_nhds hmem)).1 ?_
  have hc : ContinuousOn (fun p : M × ℝ ↦ fderivWithin ℝ f S (φ p.1, p.2) (0, 1))
      ({p | 0 ≤ p.2 ∧ (p.1, halfLineMk p.2) ∈ O} ∩ U) := by
    refine ((hf.continuousOn_fderivWithin hSu (by simp)).clm_apply continuousOn_const).comp
      (((continuousOn_extChartAt x₀).comp continuousOn_fst fun p hp' ↦ hp'.2.1.1).prodMk
        continuousOn_snd) fun p hp' ↦ ⟨hp'.2.1.2, hp'.1.1, hp'.2.2⟩
  refine (hc.congr fun p hp' ↦ ?_) _ ⟨hp, hmem⟩
  have h := hslice _ hp'.2.1.2 p.2 ⟨hp'.1.1, hp'.2.2⟩
  rw [φ.left_inv hp'.2.1.1] at h
  exact h.derivWithin (uniqueDiffOn_Ici 0 _ hp'.1.1)

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- A height on a collar that is zero on the boundary and rises from it agrees near the boundary
with that of a diffeomorphism of the collar that keeps each vertical line, and the points above a
given level. -/
theorem exists_heightChange {T : M × EuclideanHalfSpace 1 → ℝ}
    {O : Set (M × EuclideanHalfSpace 1)} (hO : IsOpen O) (h0 : ∀ x, (x, 0) ∈ O)
    (hT : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ T O) (hT0 : ∀ x, T (x, 0) = 0)
    (hTd : ∀ x, 0 < derivWithin (fun t ↦ T (x, halfLineMk t)) (Ici 0) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : (M × EuclideanHalfSpace 1)
        ≃ₘ^∞⟮(𝓘(ℝ, E)).prod (𝓡∂ 1), (𝓘(ℝ, E)).prod (𝓡∂ 1)⟯ (M × EuclideanHalfSpace 1),
      (∀ q, (B q).1 = q.1) ∧ (∀ x, B (x, 0) = (x, 0)) ∧
      (∀ q, δ ≤ halfLineCoord q.2 → B q = q) ∧
      (∀ x, StrictMonoOn (fun t ↦ halfLineCoord (B (x, halfLineMk t)).2) (Ici 0)) ∧
      ∃ a > 0, ∀ q, halfLineCoord q.2 ≤ a → q ∈ O ∧ halfLineCoord (B q).2 = T q := by
  classical
  obtain ⟨hDc, hDd⟩ := heightDeriv_continuousOn hO hT
  set S : Set (M × ℝ) := {p | 0 ≤ p.2 ∧ (p.1, halfLineMk p.2) ∈ O}
  set D : M × ℝ → ℝ := fun p ↦ derivWithin (fun t ↦ T (p.1, halfLineMk t)) (Ici 0) p.2
  -- the slices are defined and rise up to some level
  obtain ⟨Ω, hΩ, hΩD⟩ : ∃ Ω : Set (M × ℝ), IsOpen Ω ∧
      D ⁻¹' Ioi 0 ∩ S = Ω ∩ S := (continuousOn_iff'.1 hDc _ isOpen_Ioi)
  have hO' : IsOpen {p : M × ℝ | (p.1, halfLineMk p.2) ∈ O} :=
    hO.preimage (continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd))
  obtain ⟨U, W, -, hW, hU, h0W, hUW⟩ := generalized_tube_lemma (isCompact_univ (X := M))
    (isCompact_singleton (x := (0 : ℝ))) (hΩ.inter hO') (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩
      have hS : (x, (0 : ℝ)) ∈ S :=
        ⟨le_rfl, show (x, halfLineMk 0) ∈ O by rw [halfLineMk_of_nonpos le_rfl]; exact h0 x⟩
      exact ⟨(hΩD.subset ⟨hTd x, hS⟩).1, hS.2⟩)
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  have hin : ∀ x, ∀ t ∈ Icc 0 (η / 2), (x, t) ∈ S ∧ 0 < D (x, t) := fun x t ht ↦ by
    have hb : t ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    have h := hUW (show (x, t) ∈ U ×ˢ W from ⟨hU (mem_univ x), hηW hb⟩)
    exact ⟨⟨ht.1, h.2⟩, (hΩD.superset ⟨h.1, ht.1, h.2⟩).1⟩
  obtain ⟨m, hm, hmD⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := η / 2)))
    |>.exists_forall_le' (hDc.mono fun p hp ↦ (hin p.1 p.2 hp.2).1) (a := 0)
      fun p hp ↦ (hin p.1 p.2 hp.2).2
  -- the level at which the difference to slope one is small
  let ρ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - δ / 2) / (δ / 2))
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := δ)).exists_bound_of_continuousOn
    (hρ.continuous_deriv (by simp)).continuousOn
  set μ := min 1 m / (2 * (|C| + 1))
  have hμ : 0 < μ := div_pos (lt_min one_pos hm) (by positivity)
  have hdiff : ContinuousOn (fun p : M × ℝ ↦ |T (p.1, halfLineMk p.2) - p.2|) S :=
    ((hT.continuousOn.comp (continuous_fst.prodMk
      (continuous_halfLineMk.comp continuous_snd)).continuousOn fun p hp ↦ hp.2).sub
        continuousOn_snd).abs
  obtain ⟨Ω', hΩ', hΩ'D⟩ := continuousOn_iff'.1 hdiff (Iio μ) isOpen_Iio
  obtain ⟨U', W', -, hW', hU', h0W', hUW'⟩ := generalized_tube_lemma (isCompact_univ (X := M))
    (isCompact_singleton (x := (0 : ℝ))) hΩ' (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩
      refine (hΩ'D.subset ⟨?_, (hin x 0 ⟨le_rfl, by linarith⟩).1⟩).1
      show |T (x, halfLineMk 0) - 0| < μ
      rw [halfLineMk_of_nonpos le_rfl, hT0, sub_zero, abs_zero]
      exact hμ)
  obtain ⟨η', hη', hη'W⟩ := Metric.mem_nhds_iff.1 (hW'.mem_nhds (h0W' rfl))
  set a := min (min (η / 4) (δ / 2)) (η' / 4)
  have ha : 0 < a := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have ha₁ : 2 * a ≤ η / 2 := by
    linarith [min_le_left (min (η / 4) (δ / 2)) (η' / 4), min_le_left (η / 4) (δ / 2)]
  have ha₂ : a ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ha₃ : 2 * a < η' := by linarith [min_le_right (min (η / 4) (δ / 2)) (η' / 4)]
  set k := softClamp a
  have hk : ∀ t, 0 ≤ t → k t ∈ Icc 0 (η / 2) := fun t ht ↦
    ⟨softClamp_nonneg ha ht, (softClamp_le ha t).trans ha₁⟩
  have hsmall : ∀ x t, 0 ≤ t → |T (x, halfLineMk (k t)) - k t| < μ := fun x t ht ↦
    (hΩ'D.superset ⟨hUW' (show (x, k t) ∈ U' ×ˢ W' from ⟨hU' (mem_univ x), hη'W (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hk t ht).1]
      linarith [softClamp_le ha t])⟩), (hin x _ (hk t ht)).1⟩).1
  -- the new height
  let τ : M → ℝ → ℝ := fun x t ↦ t + (1 - ρ t) * (T (x, halfLineMk (k t)) - k t)
  have hρ0 : ∀ t ≤ δ / 2, ρ t = 0 := fun t ht ↦ Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hρ1 : ∀ t, δ ≤ t → ρ t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hτδ : ∀ x t, δ ≤ t → τ x t = t := fun x t ht ↦ by simp [τ, hρ1 t ht]
  have hτa : ∀ x t, t ≤ a → τ x t = T (x, halfLineMk t) := fun x t ht ↦ by
    simp only [τ, k, softClamp_of_le ha ht, hρ0 t (ht.trans ha₂)]
    ring
  have hτ0 : ∀ x, τ x 0 = 0 := fun x ↦ by
    rw [hτa x 0 ha.le, halfLineMk_of_nonpos le_rfl, hT0]
  have hτd : ∀ x t, 0 ≤ t → ∃ d, 0 < d ∧ HasDerivWithinAt (τ x) d (Ici 0) t := by
    intro x t ht
    obtain ⟨hS, -⟩ := hin x _ (hk t ht)
    have hTk : HasDerivWithinAt (fun u ↦ T (x, halfLineMk (k u)))
        (D (x, k t) * (1 - Real.smoothTransition ((t - a) / a))) (Ici 0) t :=
      HasDerivWithinAt.comp t (h₂ := fun u ↦ T (x, halfLineMk u))
        (hDd (x, k t) hS.1 hS.2).hasDerivWithinAt
        (hasDerivAt_softClamp a t).hasDerivWithinAt fun u hu ↦ (hk u hu).1
    refine ⟨_, ?_, (hasDerivWithinAt_id t _).add
      (((hρ.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.const_sub 1).mul
        (hTk.sub (hasDerivAt_softClamp a t).hasDerivWithinAt))⟩
    set κ' := 1 - Real.smoothTransition ((t - a) / a)
    have hκ' : κ' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [Real.smoothTransition.le_one ((t - a) / a)],
      by linarith [Real.smoothTransition.nonneg ((t - a) / a)]⟩
    have hρt : ρ t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hD : m ≤ D (x, k t) := hmD (x, k t) ⟨mem_univ _, hk t ht⟩
    show 0 < 1 + (-deriv ρ t * (T (x, halfLineMk (k t)) - k t) +
      (1 - ρ t) * (D (x, k t) * κ' - κ'))
    rcases lt_or_ge δ t with htδ | htδ
    · have hev : ρ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds htδ) fun u hu ↦ hρ1 u (le_of_lt hu)
      have : deriv ρ t = 0 := by rw [hev.deriv_eq, deriv_const]
      rw [this, hρ1 t htδ.le]
      norm_num
    have h1 : |deriv ρ t| * |T (x, halfLineMk (k t)) - k t| ≤ (|C| + 1) * μ := by
      have : |deriv ρ t| ≤ C := hC t ⟨ht, htδ⟩
      exact mul_le_mul (by linarith [le_abs_self C]) (hsmall x t ht).le (abs_nonneg _)
        (by positivity)
    have h2 : (|C| + 1) * μ = min 1 m / 2 := by
      simp only [μ]
      field_simp
    have h3 : min 1 m ≤ 1 + κ' * (D (x, k t) - 1) := by
      have e : 1 + κ' * (D (x, k t) - 1) = (1 - κ') * 1 + κ' * D (x, k t) := by ring
      rw [e]
      nlinarith [min_le_left 1 m, min_le_right 1 m, hκ'.1, hκ'.2, hD]
    have h4 : min 1 m ≤ 1 + (1 - ρ t) * (D (x, k t) * κ' - κ') := by
      nlinarith [h3, min_le_left 1 m, hρt.1, hρt.2]
    have h5 := (abs_mul (deriv ρ t) (T (x, halfLineMk (k t)) - k t)).le.trans h1
    rw [h2, abs_le] at h5
    nlinarith [h4, h5.1, h5.2, lt_min one_pos hm]
  have hmono : ∀ x, StrictMonoOn (τ x) (Ici 0) := fun x ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · obtain ⟨d, -, hd⟩ := hτd x t ht
      exact hd.continuousWithinAt
    · rw [interior_Ici] at ht
      obtain ⟨d, hd0, hd⟩ := hτd x t (le_of_lt ht)
      rwa [(hd.hasDerivAt (Ici_mem_nhds ht)).deriv]
  have hτnn : ∀ x t, 0 ≤ t → 0 ≤ τ x t := fun x t ht ↦
    (hτ0 x).ge.trans ((hmono x).monotoneOn self_mem_Ici ht ht)
  have hτs : ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun q : M × EuclideanHalfSpace 1 ↦ τ q.1 (halfLineCoord q.2) := by
    have hh : ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        fun q : M × EuclideanHalfSpace 1 ↦ halfLineCoord q.2 :=
      contMDiff_halfLineCoord.comp contMDiff_snd
    have hkk : ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        fun q : M × EuclideanHalfSpace 1 ↦ k (halfLineCoord q.2) :=
      (contDiff_softClamp a).contMDiff.comp hh
    exact ContMDiff.add hh (((contDiff_const.sub hρ).contMDiff.comp hh).mul
      ((hT.comp_contMDiff (contMDiff_fst.prodMk (contMDiffOn_halfLineMk.comp_contMDiff hkk
        fun q ↦ (hk _ (halfLineCoord_nonneg _)).1))
          fun q ↦ (hin q.1 _ (hk _ (halfLineCoord_nonneg _))).1.2).sub hkk))
  -- the change of the collar
  let B : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := fun q ↦
    (q.1, halfLineMk (τ q.1 (halfLineCoord q.2)))
  have hBs : ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1)) ((𝓘(ℝ, E)).prod (𝓡∂ 1)) ∞ B :=
    contMDiff_fst.prodMk (contMDiffOn_halfLineMk.comp_contMDiff hτs fun q ↦
      hτnn _ _ (halfLineCoord_nonneg _))
  have hBh : ∀ q, halfLineCoord (B q).2 = τ q.1 (halfLineCoord q.2) := fun q ↦ by
    show halfLineCoord (halfLineMk _) = _
    rw [halfLineCoord_mk, max_eq_left (hτnn _ _ (halfLineCoord_nonneg _))]
  have hBδ : ∀ q, δ ≤ halfLineCoord q.2 → B q = q := fun q hq ↦ by
    show (q.1, halfLineMk (τ q.1 (halfLineCoord q.2))) = q
    rw [hτδ _ _ hq, halfLineMk_coord]
  have hbij : Bijective B := by
    refine ⟨fun q q' h ↦ ?_, fun y ↦ ?_⟩
    · have h₁ : (B q).1 = (B q').1 := congrArg Prod.fst h
      change q.1 = q'.1 at h₁
      have h₂ := congrArg (fun r : M × EuclideanHalfSpace 1 ↦ halfLineCoord r.2) h
      simp only [hBh, h₁] at h₂
      exact Prod.ext h₁ (halfLineCoord_injective ((hmono q'.1).injOn (halfLineCoord_nonneg _)
        (halfLineCoord_nonneg _) h₂))
    · set N := max (halfLineCoord y.2) δ
      have hc : ContinuousOn (τ y.1) (Icc 0 N) := fun t ht ↦ by
        obtain ⟨d, -, hd⟩ := hτd y.1 t ht.1
        exact hd.continuousWithinAt.mono Icc_subset_Ici_self
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc (hδ.le.trans (le_max_right _ _)) hc
        (show halfLineCoord y.2 ∈ Icc (τ y.1 0) (τ y.1 N) by
          rw [hτ0, hτδ _ _ (le_max_right _ _)]
          exact ⟨halfLineCoord_nonneg _, le_max_left _ _⟩)
      refine ⟨(y.1, halfLineMk t), Prod.ext rfl (halfLineCoord_injective ?_)⟩
      rw [hBh, halfLineCoord_mk, max_eq_left ht.1]
      exact he
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hclosed : IsClosedMap B := by
    intro Z hZ
    set K : Set (M × EuclideanHalfSpace 1) := univ ×ˢ (halfLineMk '' Icc 0 δ)
    have hK : IsCompact K :=
      isCompact_univ.prod (isCompact_Icc.image continuous_halfLineMk)
    have hsplit : B '' Z = B '' (Z ∩ K) ∪ (Z ∩ {q | δ ≤ halfLineCoord q.2}) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases le_total δ (halfLineCoord q.2) with h | h
        · exact Or.inr ((hBδ q h).symm ▸ ⟨hq, h⟩)
        · exact Or.inl ⟨q, ⟨hq, mem_univ _, halfLineCoord q.2, ⟨halfLineCoord_nonneg _, h⟩,
            halfLineMk_coord _⟩, rfl⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨hy, hyδ⟩)
        exacts [⟨q, hq.1, rfl⟩, ⟨y, hy, hBδ y hyδ⟩]
    rw [hsplit]
    exact ((hK.inter_left hZ).image hBs.continuous).isClosed.union
      (hZ.inter (isClosed_le continuous_const (continuous_halfLineCoord.comp continuous_snd)))
  have hd : ∀ q, Bijective (mfderiv ((𝓘(ℝ, E)).prod (𝓡∂ 1)) ((𝓘(ℝ, E)).prod (𝓡∂ 1)) B q) := by
    intro q
    set L : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ)
      (fun q : M × EuclideanHalfSpace 1 ↦ τ q.1 (halfLineCoord q.2)) q
    set Λ : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] E × EuclideanSpace ℝ (Fin 1) :=
      mfderiv ((𝓘(ℝ, E)).prod (𝓡∂ 1)) ((𝓘(ℝ, E)).prod (𝓡∂ 1)) B q
    have hfst : ∀ v, (Λ v).1 = v.1 := fun v ↦ by
      have h := mfderiv_comp q (mdifferentiableAt_fst (x := B q)) (hBs.mdifferentiable (by simp) q)
      rw [show (Prod.fst : M × EuclideanHalfSpace 1 → M) ∘ B = Prod.fst from rfl,
        mfderiv_fst, mfderiv_fst] at h
      exact (DFunLike.congr_fun h v).symm
    have hzero : ∀ v, Λ v = 0 → L v = 0 := fun v hv ↦ by
      have h := mfderiv_comp q ((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_snd
        |>.mdifferentiable (by simp) (B q)) (hBs.mdifferentiable (by simp) q)
      rw [show (halfLineCoord ∘ Prod.snd) ∘ B =
        fun q : M × EuclideanHalfSpace 1 ↦ τ q.1 (halfLineCoord q.2) from funext hBh] at h
      let D' : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv ((𝓘(ℝ, E)).prod (𝓡∂ 1)) 𝓘(ℝ)
        (halfLineCoord ∘ Prod.snd) (B q)
      exact (DFunLike.congr_fun h v).trans (show D' (Λ v) = 0 by rw [hv, map_zero])
    set t := halfLineCoord q.2
    have ht : (0 : ℝ) ≤ t := halfLineCoord_nonneg _
    obtain ⟨d, hd0, hdd⟩ := hτd q.1 t ht
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) t :=
      (uniqueDiffOn_Ici 0 t ht).uniqueMDiffWithinAt
    have hline : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t :=
      (contMDiffOn_halfLineMk (n := ∞) t ht).mdifferentiableWithinAt (by simp)
    set e : EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t (1 : ℝ)
    have he : L (0, e) = d := by
      have hq : (q.1, halfLineMk t) = q := by rw [halfLineMk_coord]
      have hs : MDifferentiableWithinAt 𝓘(ℝ) ((𝓘(ℝ, E)).prod (𝓡∂ 1))
          (fun u ↦ (q.1, halfLineMk u)) (Ici 0) t := mdifferentiableWithinAt_const.prodMk hline
      have h := mfderiv_comp_mfderivWithin_of_eq
        (g := fun q : M × EuclideanHalfSpace 1 ↦ τ q.1 (halfLineCoord q.2))
        (f := fun u ↦ (q.1, halfLineMk u)) (hτs.mdifferentiable (by simp) q) hs hu hq
      have heq : EqOn ((fun q : M × EuclideanHalfSpace 1 ↦ τ q.1 (halfLineCoord q.2)) ∘
          fun u ↦ (q.1, halfLineMk u)) (τ q.1) (Ici 0) := fun u hu' ↦ by
        show τ q.1 (halfLineCoord (halfLineMk u)) = _
        rw [halfLineCoord_mk, max_eq_left hu']
      rw [mfderivWithin_congr heq (heq ht), mfderivWithin_prodMk (f := fun _ : ℝ ↦ q.1)
        mdifferentiableWithinAt_const hline hu, mfderivWithin_const,
        mfderivWithin_eq_fderivWithin] at h
      exact (DFunLike.congr_fun h (1 : ℝ)).symm.trans
        ((fderivWithin_derivWithin (f := τ q.1)).trans
          (hdd.derivWithin (uniqueDiffOn_Ici 0 t ht)))
    have hi : Injective Λ := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      have h1 : v.1 = 0 := (hfst v).symm.trans (congrArg Prod.fst hv)
      refine Prod.ext h1 (by_contra fun h2 ↦ ?_)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin h2 e
      have : L (0, e) = 0 := by
        rw [← hc, show ((0 : E), c • v.2) = c • v from Prod.ext (by rw [Prod.smul_fst, h1,
          smul_zero]) rfl, map_smul, hzero v hv, smul_zero]
      linarith [he.symm.trans this]
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := Λ.toLinearMap)).1 hi⟩
  let e := (Equiv.ofBijective B hbij).toHomeomorphOfContinuousClosed hBs.continuous hclosed
  refine ⟨
    { toEquiv := e.toEquiv
      contMDiff_toFun := hBs
      contMDiff_invFun := contMDiffOn_univ.1 (contMDiffOn_of_rightInvOn isOpen_univ isOpen_univ
        hBs.contMDiffOn e.symm.continuous.continuousOn (mapsTo_univ _ _)
        (fun y _ ↦ e.apply_symm_apply y) fun y _ ↦ hd _) },
    fun _ ↦ rfl, fun x ↦ ?_, hBδ, fun x ↦ (hmono x).congr fun t ht ↦ ?_, a, ha,
    fun q hq ↦ ⟨?_, (hBh q).trans ?_⟩⟩
  · show (x, halfLineMk (τ x (halfLineCoord 0))) = (x, 0)
    rw [halfLineCoord_zero, hτ0, halfLineMk_of_nonpos le_rfl]
  · show τ x t = halfLineCoord (B (x, halfLineMk t)).2
    rw [hBh, halfLineCoord_mk, max_eq_left ht]
  · have h := (hin q.1 (halfLineCoord q.2)
      ⟨halfLineCoord_nonneg _, by linarith [ha.le]⟩).1.2
    rwa [halfLineMk_coord] at h
  · rw [hτa _ _ hq, halfLineMk_coord]

end Canon

end

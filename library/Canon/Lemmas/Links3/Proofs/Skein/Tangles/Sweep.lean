import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ChartPush
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Following tangent vectors of a surface with boundary

Every compact part of a surface with boundary has a map `E` from the tangent vectors to the surface
which follows the vectors: the curve `s ↦ E (s • v)` starts at the point of `v` with velocity `v`.
Interior points stay interior points.  Along arcs which run transversally from boundary to boundary,
vectors which vanish at the ends are followed smoothly; near an end the component of the vectors
across the boundary is divided by the distance from the boundary.

## Main definitions and results

* `Published3.Links.Tangles.exists_eq_sub_mul`: division by the distance from a line.
* `Published3.Links.Tangles.IsShadowFamily`: families of arcs with vectors along them.
* `Published3.Links.Tangles.IsFlowOut`, `Published3.Links.Tangles.exists_isFlowOut`: the map `E`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published3.Links.Tangles

open MeasureTheory in
/-- **Division by the distance from a line.**  A smooth function on a convex set `K` of the plane
which vanishes on the line `t = t₀` is `t - t₀` times a smooth function, whose values on the line
are the derivatives in the direction of `t`. -/
theorem exists_eq_sub_mul {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) {t₀ : ℝ}
    (hmem : ∀ z ∈ K, (z.1, t₀) ∈ K) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f K)
    (h0 : ∀ z ∈ K, f (z.1, t₀) = 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g K ∧ (∀ z ∈ K, f z = (z.2 - t₀) * g z) ∧
      ∀ z ∈ K, g (z.1, t₀) = fderivWithin ℝ f K (z.1, t₀) (0, 1) := by
  have hline : ∀ z ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, (z.1, t₀ + r * (z.2 - t₀)) ∈ K := by
    intro z hz r hr
    have h := hK (hmem z hz) hz (sub_nonneg.2 hr.2) hr.1 (by ring)
    convert h using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f K) K := hf.fderivWithin hKu (by simp)
  refine ⟨fun z => ∫ r in (0 : ℝ)..1, fderivWithin ℝ f K (z.1, t₀ + r * (z.2 - t₀)) (0, 1),
    ?_, fun z hz => ?_, fun z _ => by simp⟩
  · refine contDiffOn_intervalIntegral_of_convex hK hKu
      (ψ := fun z r => fderivWithin ℝ f K (z.1, t₀ + r * (z.2 - t₀)) (0, 1)) ?_
    have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1, t₀ + q.2 * (q.1.2 - t₀)) := by fun_prop
    exact (h1.comp h2.contDiffOn fun q hq => hline q.1 hq.1 q.2 hq.2).clm_apply contDiffOn_const
  · have hcs : ContinuousOn (fun r : ℝ => (z.1, t₀ + r * (z.2 - t₀))) (Icc (0 : ℝ) 1) := by
      fun_prop
    have hcont : ContinuousOn (fun r : ℝ => f (z.1, t₀ + r * (z.2 - t₀))) (Icc (0 : ℝ) 1) :=
      hf.continuousOn.comp hcs fun r hr => hline z hz r hr
    have hcd : ContinuousOn (fun r : ℝ => fderivWithin ℝ f K (z.1, t₀ + r * (z.2 - t₀)) (0, 1))
        (Icc (0 : ℝ) 1) :=
      (h1.continuousOn.comp hcs fun r hr => hline z hz r hr).clm_apply continuousOn_const
    have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt
        (fun r : ℝ => f (z.1, t₀ + r * (z.2 - t₀)))
        ((z.2 - t₀) * fderivWithin ℝ f K (z.1, t₀ + r * (z.2 - t₀)) (0, 1)) (Ioi r) r := by
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have h2 : HasFDerivWithinAt f (fderivWithin ℝ f K (z.1, t₀ + r * (z.2 - t₀))) K
          (z.1, t₀ + r * (z.2 - t₀)) :=
        ((hf.differentiableOn (by simp)) _ (hline z hz r hr')).hasFDerivWithinAt
      have h3 : HasDerivWithinAt (fun r : ℝ => (z.1, t₀ + r * (z.2 - t₀))) (0, z.2 - t₀)
          (Icc 0 1) r := by
        refine (HasDerivAt.prodMk (hasDerivAt_const r z.1) ?_).hasDerivWithinAt
        simpa using ((hasDerivAt_id r).mul_const (z.2 - t₀)).const_add t₀
      have h4 := h2.comp_hasDerivWithinAt r h3 fun r hr => hline z hz r hr
      have h5 : ((0 : ℝ), z.2 - t₀) = (z.2 - t₀) • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [h5, map_smul, smul_eq_mul] at h4
      exact (h4.hasDerivAt (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt
    have hint : IntervalIntegrable (fun r : ℝ => (z.2 - t₀) *
        fderivWithin ℝ f K (z.1, t₀ + r * (z.2 - t₀)) (0, 1)) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul hcd)
    have h6 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont hderiv
      hint
    rw [intervalIntegral.integral_const_mul] at h6
    rw [h6]
    simp [h0 z hz]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The vectors of a smooth family, read in a chart, vary smoothly. -/
theorem contDiffOn_chartVector {V : ℝ × ℝ → TangentBundle (𝓡∂ 2) F} {D : Set (ℝ × ℝ)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2).tangent ∞ V D) {x₀ : F}
    (hx : ∀ z ∈ D, (V z).proj ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    ContDiffOn ℝ ∞ (fun z => chartVector x₀ (V z)) D :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chartVector x₀).comp hV hx)

/-- Points of a smooth family, read in a chart, vary smoothly. -/
theorem contDiffOn_extChartAt_proj {V : ℝ × ℝ → TangentBundle (𝓡∂ 2) F} {D : Set (ℝ × ℝ)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2).tangent ∞ V D) {x₀ : F}
    (hx : ∀ z ∈ D, (V z).proj ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    ContDiffOn ℝ ∞ (fun z => extChartAt (𝓡∂ 2) x₀ (V z).proj) D :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := x₀)).comp
    ((Bundle.contMDiff_proj (IB := 𝓡∂ 2) (TangentSpace (𝓡∂ 2) : F → Type _)).comp_contMDiffOn hV)
    hx)

/-- A smooth family of arcs of the surface with vectors along them: the arcs run in the interior,
from boundary to boundary, which they meet transversally, and the vectors vanish at the ends. -/
structure IsShadowFamily (V : ℝ × ℝ → TangentBundle (𝓡∂ 2) F) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2).tangent ∞ V (Icc 0 1 ×ˢ Icc 0 1)
  isInteriorPoint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (V (u, t)).proj
  isBoundaryPoint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
    (𝓡∂ 2).IsBoundaryPoint (V (u, t)).proj
  vector_eq_zero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
    vec (V (u, t)) = 0
  transverse : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
    derivWithin (fun t' => extChartAt (𝓡∂ 2) (V (u, t)).proj (V (u, t')).proj 0) (Icc 0 1) t ≠ 0

/-- Transversality to the boundary can be read in any chart. -/
theorem derivWithin_extChartAt_ne_zero {x : ℝ → F} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t) (hb : (𝓡∂ 2).IsBoundaryPoint (x t))
    (h : derivWithin (fun t' => extChartAt (𝓡∂ 2) (x t) (x t') 0) (Icc 0 1) t ≠ 0) {x₀ : F}
    (hx₀ : x t ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    derivWithin (fun t' => extChartAt (𝓡∂ 2) x₀ (x t') 0) (Icc 0 1) t ≠ 0 := by
  set v : EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t (1 : ℝ) with hv
  have key : ∀ x₁ : F, x t ∈ (chartAt (EuclideanHalfSpace 2) x₁).source →
      derivWithin (fun t' => extChartAt (𝓡∂ 2) x₁ (x t') 0) (Icc 0 1) t =
        tangentCoordChange (𝓡∂ 2) (x t) x₁ (x t) v 0 := by
    intro x₁ h₁
    have h2 := (hasMFDerivAt_extChartAt (I := 𝓡∂ 2) h₁)
    have h3 := (HasMFDerivAt.comp_hasMFDerivWithinAt (g := extChartAt (𝓡∂ 2) x₁) (f := x) t h2
      hx.hasMFDerivWithinAt).hasFDerivWithinAt
    have h4 := ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt t h3).hasDerivWithinAt
    refine (h4.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).trans ?_
    rw [← mfderiv_chartAt_eq_tangentCoordChange h₁]
    rfl
  rw [key _ (mem_chart_source _ _), tangentCoordChange_self (mem_extChartAt_source _)] at h
  rw [key x₀ hx₀]
  set A := tangentCoordChange (𝓡∂ 2) (x t) x₀ (x t) with hA
  have h1 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have h2 : A (EuclideanSpace.single 1 1) 0 = 0 :=
    Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero (mem_chart_source _ _) hx₀ hb
      (by simp)
  have h3 : 0 < A (EuclideanSpace.single 0 1) 0 :=
    Manifold.BoundaryChartChange.tangentCoordChange_single_zero_pos (mem_chart_source _ _) hx₀ hb
  rw [h1, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h2]
  simpa using ⟨h, h3.ne'⟩


/-- Near each parameter of a family of arcs, the component across the boundary of the vectors is a
smooth multiple of the distance from the boundary, in every chart. -/
theorem IsShadowFamily.exists_quotient {V : ℝ × ℝ → TangentBundle (𝓡∂ 2) F}
    (hV : IsShadowFamily V) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ))) {x₀ : F}
    {O : Set F} (hO : IsOpen O) (hz₀O : (V z₀).proj ∈ O)
    (hOs : O ⊆ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    ∃ U ∈ 𝓝 z₀, (∀ z ∈ U ∩ Icc 0 1 ×ˢ Icc 0 1, (V z).proj ∈ O) ∧ ∃ q : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ q (U ∩ Icc 0 1 ×ˢ Icc 0 1) ∧ ∀ z ∈ U ∩ Icc 0 1 ×ˢ Icc 0 1,
        chartVector x₀ (V z) 0 = q z * extChartAt (𝓡∂ 2) x₀ (V z).proj 0 := by
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hD
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun z => (V z).proj) D :=
    (Bundle.contMDiff_proj (IB := 𝓡∂ 2) (TangentSpace (𝓡∂ 2) : F → Type _)).comp_contMDiffOn
      hV.contMDiffOn
  obtain ⟨r, hr, hrO⟩ : ∃ r > 0, ∀ z ∈ D, dist z z₀ ≤ r → (V z).proj ∈ O := by
    have h := (hproj.continuousOn z₀ hz₀).eventually (hO.mem_nhds hz₀O)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨r / 2, by positivity, fun z hz hd => h ⟨by
      rw [Metric.mem_ball]; linarith, hz⟩⟩
  -- a closed box about the parameter
  set a := max 0 (z₀.1 - r)
  set b := min 1 (z₀.1 + r)
  set c := max 0 (z₀.2 - r)
  set d := min 1 (z₀.2 + r)
  have hab : a < b := max_lt (lt_min one_pos (by linarith [hz₀.1.1]))
    (lt_min (by linarith [hz₀.1.2]) (by linarith))
  have hcd : c < d := max_lt (lt_min one_pos (by linarith [hz₀.2.1]))
    (lt_min (by linarith [hz₀.2.2]) (by linarith))
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d with hK
  have hKD : K ⊆ D := fun z hz => ⟨⟨(le_max_left _ _).trans hz.1.1, hz.1.2.trans (min_le_left _ _)⟩,
    ⟨(le_max_left _ _).trans hz.2.1, hz.2.2.trans (min_le_left _ _)⟩⟩
  have hKr : ∀ z ∈ K, dist z z₀ ≤ r := by
    intro z hz
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [(le_max_right 0 (z₀.1 - r)).trans hz.1.1]
    · linarith [hz.1.2.trans (min_le_right 1 (z₀.1 + r))]
    · linarith [(le_max_right 0 (z₀.2 - r)).trans hz.2.1]
    · linarith [hz.2.2.trans (min_le_right 1 (z₀.2 + r))]
  have hz₀K : z₀ ∈ K := ⟨⟨max_le hz₀.1.1 (by linarith), le_min hz₀.1.2 (by linarith)⟩,
    ⟨max_le hz₀.2.1 (by linarith), le_min hz₀.2.2 (by linarith)⟩⟩
  have hKO : ∀ z ∈ K, (V z).proj ∈ O := fun z hz => hrO z (hKD hz) (hKr z hz)
  have hKs : ∀ z ∈ K, (V z).proj ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := fun z hz =>
    hOs (hKO z hz)
  have hKc : Convex ℝ K := (convex_Icc a b).prod (convex_Icc c d)
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ D → z ∈ K := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz hzD
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt] at hz
    exact ⟨⟨max_le hzD.1.1 (by linarith [hz.1.1]), le_min hzD.1.2 (by linarith [hz.1.2])⟩,
      ⟨max_le hzD.2.1 (by linarith [hz.2.1]), le_min hzD.2.2 (by linarith [hz.2.2])⟩⟩
  have hVK := hV.contMDiffOn.mono hKD
  have hp : ContDiffOn ℝ ∞ (fun z => extChartAt (𝓡∂ 2) x₀ (V z).proj 0) K :=
    (contDiff_piLp_apply 2).comp_contDiffOn (contDiffOn_extChartAt_proj hVK hKs)
  have hw : ContDiffOn ℝ ∞ (fun z => chartVector x₀ (V z) 0) K :=
    (contDiff_piLp_apply 2).comp_contDiffOn (contDiffOn_chartVector hVK hKs)
  -- a smooth quotient on a neighbourhood within the box
  obtain ⟨m, g, h, hg, hh, hpg, hwh, hg0⟩ : ∃ m g h : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g K ∧
      ContDiffOn ℝ ∞ h K ∧ (∀ z ∈ K, extChartAt (𝓡∂ 2) x₀ (V z).proj 0 = m z * g z) ∧
      (∀ z ∈ K, chartVector x₀ (V z) 0 = m z * h z) ∧ g z₀ ≠ 0 := by
    by_cases hend : z₀.2 ∈ ({0, 1} : Set ℝ)
    · have hmem : ∀ z ∈ K, (z.1, z₀.2) ∈ K := fun z hz => ⟨hz.1, hz₀K.2⟩
      obtain ⟨g, hg, hpg, hgd⟩ := exists_eq_sub_mul hKc hKu hmem hp fun z hz =>
        (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (by
          rw [extChartAt_source]; exact hKs _ (hmem z hz))).1
          (hV.isBoundaryPoint z.1 (hKD hz).1 z₀.2 hend)
      obtain ⟨h, hh, hwh, -⟩ := exists_eq_sub_mul hKc hKu hmem hw fun z hz => by
        rw [chartVector_eq_zero (hV.vector_eq_zero z.1 (hKD hz).1 z₀.2 hend)]
        rfl
      refine ⟨fun z => z.2 - z₀.2, g, h, hg, hh, hpg, hwh, ?_⟩
      rw [show z₀ = (z₀.1, z₀.2) from rfl, hgd z₀ hz₀K]
      have h1 := ((hp.differentiableOn (by simp)) z₀ hz₀K).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun t : ℝ => (z₀.1, t)) (0, 1) (Icc c d) z₀.2 :=
        (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)).hasDerivWithinAt
      have h3 := h1.comp_hasDerivWithinAt z₀.2 h2
        (show MapsTo (fun t : ℝ => (z₀.1, t)) (Icc c d) K from fun t ht => ⟨hz₀K.1, ht⟩)
      have h4 : Icc c d ∈ 𝓝[Icc 0 1] z₀.2 := by
        rw [mem_nhdsWithin_iff_eventually]
        have hc : Continuous fun t : ℝ => (z₀.1, t) := by fun_prop
        filter_upwards [(hc.tendsto z₀.2).eventually hnear] with t ht hI
        exact (ht ⟨hz₀.1, hI⟩).2
      have h5 := (h3.mono_of_mem_nhdsWithin h4).derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ hz₀.2)
      have hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun t => (V (z₀.1, t)).proj) (Icc 0 1) z₀.2 :=
        ((hproj.comp (contDiff_prodMk_right z₀.1).contMDiff.contMDiffOn
          fun t ht => ⟨hz₀.1, ht⟩) z₀.2 hz₀.2).mdifferentiableWithinAt (by simp)
      intro h0
      exact derivWithin_extChartAt_ne_zero hz₀.2 hx (hV.isBoundaryPoint z₀.1 hz₀.1 z₀.2 hend)
        (hV.transverse z₀.1 hz₀.1 z₀.2 hend) (hOs hz₀O) (h5.trans h0)
    · refine ⟨fun _ => 1, _, _, hp, hw, fun z _ => (one_mul _).symm, fun z _ => (one_mul _).symm,
        fun h0 => ?_⟩
      have hI : z₀.2 ∈ Ioo (0 : ℝ) 1 := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hend
        exact ⟨lt_of_le_of_ne hz₀.2.1 (Ne.symm hend.1), lt_of_le_of_ne hz₀.2.2 hend.2⟩
      have h1 := hV.isInteriorPoint z₀.1 hz₀.1 z₀.2 hI
      rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint] at h1
      exact h1 ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        (by rw [extChartAt_source]; exact hOs hz₀O)).2 h0)
  have hU : ∀ᶠ z in 𝓝 z₀, z ∈ D → z ∈ K ∧ g z ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝[K] z₀, g z ≠ 0 := (hg.continuousOn z₀ hz₀K).eventually_ne hg0
    filter_upwards [hnear, eventually_nhdsWithin_iff.1 h1] with z h2 h3 hz
    exact ⟨h2 hz, h3 (h2 hz)⟩
  refine ⟨{z | z ∈ D → z ∈ K ∧ g z ≠ 0}, hU, fun z hz => hKO z (hz.1 hz.2).1, fun z => h z / g z,
    ?_, fun z hz => ?_⟩
  · exact (hh.mono fun z hz => (hz.1 hz.2).1).div (hg.mono fun z hz => (hz.1 hz.2).1)
      fun z hz => (hz.1 hz.2).2
  · rw [hwh z (hz.1 hz.2).1, hpg z (hz.1 hz.2).1]
    have := (hz.1 hz.2).2
    field_simp

/-- A map from the tangent vectors of the surface to the surface: vectors along arcs which run
transversally from boundary to boundary are followed smoothly, with `w` times the vectors as
velocities. -/
structure IsFlowOut (w : F → ℝ) (E : TangentBundle (𝓡∂ 2) F → F) : Prop where
  zero : ∀ p, vec p = 0 → E p = p.proj
  isInteriorPoint : ∀ p, (𝓡∂ 2).IsInteriorPoint p.proj → (𝓡∂ 2).IsInteriorPoint (E p)
  contMDiffAt : ∀ p : TangentBundle (𝓡∂ 2) F, (𝓡∂ 2).IsInteriorPoint p.proj →
    ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2) ∞ E p
  contMDiffOn : ∀ V, IsShadowFamily V → ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ 2) ∞
    (fun q => E (scale q.2 (V q.1))) ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ)
  velocity : ∀ p, (𝓡∂ 2).IsInteriorPoint p.proj →
    differential 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => E (scale s p)) 0 1 = w p.proj • vec p

/-- The vectors which are not moved. -/
theorem isFlowOut_proj : IsFlowOut (0 : F → ℝ) fun p => p.proj where
  zero _ _ := rfl
  isInteriorPoint _ h := h
  contMDiffAt p _ := Bundle.contMDiffAt_proj (TangentSpace (𝓡∂ 2) : F → Type _)
  contMDiffOn V hV := ((Bundle.contMDiff_proj (IB := 𝓡∂ 2)
    (TangentSpace (𝓡∂ 2) : F → Type _)).comp_contMDiffOn hV.contMDiffOn).comp
      contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
  velocity p _ := by
    have h0 : differential 𝓘(ℝ) (𝓡∂ 2) (fun _ : ℝ => p.proj) 0 = 0 := mfderiv_const
    rw [Pi.zero_apply, zero_smul]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h0

/-- A map from the tangent vectors to the surface is followed by a push in a chart. -/
theorem IsFlowOut.push {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F} (h : IsFlowOut w E) {x₀ : F}
    {δ : ℝ} {O : Set F} {T : EuclideanSpace ℝ (Fin 2) × F → F} (hT : IsChartPush x₀ δ O T)
    {φ : F → ℝ} (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ φ) (hφO : tsupport φ ⊆ O) :
    IsFlowOut (φ + w) fun p => T (φ p.proj • pushParameter x₀ δ p, E p) where
  zero p hp := by
    have h0 : pushParameter x₀ δ p = 0 := by
      rw [pushParameter, chartVector_eq_zero hp]
      ext i
      fin_cases i <;> simp
    rw [h0, smul_zero, hT.zero, h.zero p hp]
  isInteriorPoint p hp := hT.isInteriorPoint _ _ (h.isInteriorPoint p hp)
  contMDiffAt p hp := by
    have hπ : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞ fun p : TangentBundle (𝓡∂ 2) F => p.proj :=
      Bundle.contMDiff_proj (TangentSpace (𝓡∂ 2) : F → Type _)
    by_cases hps : p.proj ∈ tsupport φ
    · have h1 := (hφ.comp hπ).contMDiffAt.smul (contMDiffAt_pushParameter δ
        (hT.subset (hφO hps)) hp)
      exact hT.contMDiff.contMDiffAt.comp p (h1.prodMk (h.contMDiffAt p hp))
    · refine (h.contMDiffAt p hp).congr_of_eventuallyEq ?_
      filter_upwards [hπ.continuous.continuousAt.eventually_mem
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hps)] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, hT.zero]
  contMDiffOn V hV := by
    rintro ⟨z₀, s₀⟩ ⟨hz₀, -⟩
    have hE := h.contMDiffOn V hV (z₀, s₀) ⟨hz₀, mem_univ _⟩
    have hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun z => (V z).proj) (Icc 0 1 ×ˢ Icc 0 1) :=
      (Bundle.contMDiff_proj (IB := 𝓡∂ 2) (TangentSpace (𝓡∂ 2) : F → Type _)).comp_contMDiffOn
        hV.contMDiffOn
    by_cases hps : (V z₀).proj ∈ tsupport φ
    · obtain ⟨U, hU, hUO, q, hq, hqp⟩ := hV.exists_quotient hz₀ hT.isOpen (hφO hps) hT.subset
      set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hD
      set c : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z => !₂[q z / δ, chartVector x₀ (V z) 1 / δ]
        with hc
      have hcs : ContDiffOn ℝ ∞ c (U ∩ D) := by
        have hw := contDiffOn_chartVector (hV.contMDiffOn.mono inter_subset_right)
          fun z (hz : z ∈ U ∩ D) => hT.subset (hUO z hz)
        refine contDiffOn_euclidean.2 fun i => ?_
        fin_cases i
        · exact hq.div_const δ
        · exact ((contDiff_piLp_apply 2).comp_contDiffOn hw).div_const δ
      have hφV : ContDiffOn ℝ ∞ (fun z => φ (V z).proj) D :=
        contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn hπ)
      -- the coefficients agree with the smooth ones where it matters
      have heq : ∀ z ∈ U ∩ D, ∀ s : ℝ, T (φ (V z).proj • pushParameter x₀ δ (scale s (V z)),
          E (scale s (V z))) = T (s • φ (V z).proj • c z, E (scale s (V z))) := by
        intro z hz s
        by_cases hend : z.2 ∈ ({0, 1} : Set ℝ)
        · have hv := hV.vector_eq_zero z.1 hz.2.1 z.2 hend
          have hb : (𝓡∂ 2).IsBoundaryPoint (V z).proj := hV.isBoundaryPoint z.1 hz.2.1 z.2 hend
          have hv' : vec (scale s (V z)) = 0 := (congrArg (s • ·) hv).trans (smul_zero s)
          have h1 : chartVector x₀ (V z) = 0 := chartVector_eq_zero hv
          have h2 : E (scale s (V z)) = (V z).proj := h.zero _ hv'
          rw [h2, hT.isBoundaryPoint _ _ hb, hT.isBoundaryPoint _ _ hb]
          · simp [hc, h1]
          · simp [pushParameter, chartVector_eq_zero hv']
        · have hI : z.2 ∈ Ioo (0 : ℝ) 1 := by
            simp only [mem_insert_iff, mem_singleton_iff, not_or] at hend
            exact ⟨lt_of_le_of_ne hz.2.2.1 (Ne.symm hend.1), lt_of_le_of_ne hz.2.2.2 hend.2⟩
          have h0 : extChartAt (𝓡∂ 2) x₀ (V z).proj 0 ≠ 0 := fun h0 =>
            ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
              (hV.isInteriorPoint z.1 hz.2.1 z.2 hI)
              ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (by
                rw [extChartAt_source]; exact hT.subset (hUO z hz))).2 h0)
          have h1 : pushParameter x₀ δ (V z) = c z := by
            rw [pushParameter, hqp z hz, mul_div_cancel_right₀ _ h0]
          rw [pushParameter_scale, h1, smul_comm]
      have hnear : (U ∩ D) ×ˢ univ ∈ 𝓝[D ×ˢ univ] ((z₀, s₀) : (ℝ × ℝ) × ℝ) := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod (inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin)
          univ_mem
      have hmem : ((z₀, s₀) : (ℝ × ℝ) × ℝ) ∈ (U ∩ D) ×ˢ (univ : Set ℝ) :=
        ⟨⟨mem_of_mem_nhds hU, hz₀⟩, mem_univ _⟩
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin (s := (U ∩ D) ×ˢ univ) ?_ hnear
      refine ContMDiffWithinAt.congr (f := fun p : (ℝ × ℝ) × ℝ =>
        T (p.2 • φ (V p.1).proj • c p.1, E (scale p.2 (V p.1)))) ?_ (fun p hp => heq _ hp.1 _)
        (heq _ hmem.1 _)
      have h1 : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => p.2 • φ (V p.1).proj • c p.1)
          ((U ∩ D) ×ˢ univ) :=
        contDiffOn_snd.smul (((hφV.mono inter_subset_right).smul hcs).comp contDiffOn_fst
          fun p hp => hp.1)
      exact hT.contMDiff.contMDiffAt.comp_contMDiffWithinAt _ ((h1 _ hmem).contMDiffWithinAt.prodMk
        (hE.mono (prod_mono_left inter_subset_right)))
    · refine hE.congr_of_eventuallyEq ?_ ?_
      · have h1 := (hπ.continuousOn z₀ hz₀).eventually_mem
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hps)
        have h2 : Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1)
            (𝓝[(Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ] ((z₀, s₀) : (ℝ × ℝ) × ℝ))
            (𝓝[Icc 0 1 ×ˢ Icc 0 1] z₀) := by
          rw [nhdsWithin_prod_eq]
          exact tendsto_fst
        filter_upwards [h2.eventually h1] with p hp
        rw [show (scale p.2 (V p.1)).proj = (V p.1).proj from rfl,
          image_eq_zero_of_notMem_tsupport hp, zero_smul, hT.zero]
      · rw [show (scale s₀ (V z₀)).proj = (V z₀).proj from rfl,
          image_eq_zero_of_notMem_tsupport hps, zero_smul, hT.zero]
  velocity p hp := by
    have hβ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => E (scale s p)) 0 := by
      have h1 : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2).tangent ∞ (fun s : ℝ => scale s p) 0 :=
        (contMDiffWithinAt_univ.1 (contMDiffWithinAt_scale (s := univ) (V := fun _ : ℝ => p)
          contMDiffWithinAt_id contMDiffWithinAt_const))
      have h2 : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2) ∞ E (scale 0 p) := h.contMDiffAt _ hp
      exact (ContMDiffAt.comp (g := E) (f := fun s : ℝ => scale s p) 0 h2 h1).mdifferentiableAt
        (by simp)
    have h1 := differential_push hT.contMDiff hT.zero hβ (φ p.proj • pushParameter x₀ δ p)
    have h2 : (fun s : ℝ => T (φ (scale s p).proj • pushParameter x₀ δ (scale s p),
        E (scale s p))) = fun s : ℝ => T (s • φ p.proj • pushParameter x₀ δ p, E (scale s p)) := by
      funext s
      rw [pushParameter_scale, smul_comm]
      rfl
    rw [h2]
    refine h1.trans ?_
    have h3 : E (scale 0 p) = p.proj := h.zero _ (zero_smul ℝ (vec p))
    rw [h.velocity p hp, Pi.add_apply, add_smul, h3, map_smul]
    refine congrArg (· + _) ?_
    by_cases hφp : φ p.proj = 0
    · rw [hφp, zero_smul, zero_smul]
    · rw [hT.pushVec_pushParameter (hφO (subset_tsupport _ hφp)) hp]

/-- **Following vectors of a compact part of the surface.** -/
theorem exists_isFlowOut [T2Space F] {C : Set F} (hC : IsCompact C) :
    ∃ (w : F → ℝ) (E : TangentBundle (𝓡∂ 2) F → F), IsFlowOut w E ∧ ∀ x ∈ C, w x = 1 := by
  choose δ O T hT using exists_isChartPush (F := F)
  have hf : ∀ x₀ : F, ∃ f : SmoothBumpFunction (𝓡∂ 2) x₀, tsupport f ⊆ O x₀ := fun x₀ => by
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) x₀).mem_iff.1
      ((hT x₀).isOpen.mem_nhds (hT x₀).mem)
    exact ⟨f, hf⟩
  choose f hfO using hf
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun a => {x | f a x = 1})
    fun a _ => (f a).eventuallyEq_one
  suffices key : ∀ s : Finset F, ∃ (w : F → ℝ) (E : TangentBundle (𝓡∂ 2) F → F),
      IsFlowOut w E ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w ∧ ∀ a ∈ s, ∀ x, f a x = 1 → w x = 1 by
    obtain ⟨w, E, h, -, hw⟩ := key t
    refine ⟨w, E, h, fun x hx => ?_⟩
    obtain ⟨a, ha, hax⟩ := mem_iUnion₂.1 (ht hx)
    exact hw a ha x hax
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, _, isFlowOut_proj, contMDiff_const, by simp⟩
  | insert a s _ ih =>
    obtain ⟨w, E, h, hws, hw⟩ := ih
    have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun x => (1 - w x) * f a x :=
      (contMDiff_const.sub hws).mul (f a).contMDiff
    refine ⟨_, _, h.push (hT a) h1 ((closure_mono (support_mul_subset_right _ _)).trans (hfO a)),
      h1.add hws, fun b hb x hx => ?_⟩
    show (1 - w x) * f a x + w x = 1
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [hx]; ring
    · rw [hw b hb x hx]; ring

end Published3.Links.Tangles

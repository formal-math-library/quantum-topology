/-
Canonical neighbourhoods at the end time of a standard solution.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.CompleteComparison
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowGluing
import Canon.Lemmas.Riemannian.Surgery.Compactness.TimeConvergence
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.AllTimes
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapLimit

/-!
# Canonical neighbourhoods at the end time

Let a non-collapsed standard solution on `[0, T)`, `T < 1`, be a flow on `[0, T]` with bounded
curvature. The bounds of the slices and the closeness to the shrinking cylinder far out pass to the
time `T` by continuity, and so does non-collapsing with a worse constant, as `t R` does not
decrease and the metrics are comparable. So the last slice has canonical neighbourhoods with a
constant that depends neither on `T` nor on the bound of the curvature.

* `Riemannian.IsStandardSolution.exists_isNoncollapsedPast_end`: the past of the last slice.
* `Riemannian.IsStandardSolution.exists_isCanonicalAt_capCoord`: the same for the cap.
* `Riemannian.IsStandardSolution.exists_isCanonicalAt_end`: the canonical neighbourhoods.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.IsStandardSolution

open Coord StandardCap
open KappaSolutions (IsNoncollapsedPast)
open Surgery (IsCanonicalAt)

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T κ ρ ε : ℝ}

/-- An inequality before the end of an interval holds at the end. -/
theorem le_at_end {f f' : ℝ → ℝ} {a : ℝ} (ha : a < T) (hf : ContinuousOn f (Icc a T))
    (hf' : ContinuousOn f' (Icc a T)) (h : ∀ t ∈ Ico a T, f t ≤ f' t) : f T ≤ f' T :=
  ContinuousWithinAt.closure_le (by rw [closure_Ico ha.ne]; exact right_mem_Icc.2 ha.le)
    ((hf T (right_mem_Icc.2 ha.le)).mono Ico_subset_Icc_self)
    ((hf' T (right_mem_Icc.2 ha.le)).mono Ico_subset_Icc_self) h

/-- The non-negative curvature passes to the end time. -/
theorem nonneg_end (h : IsStandardSolution G T) (hflow : IsFlowOn G (Icc 0 T) univ) :
    ∀ t ∈ Icc 0 T, ∀ y u v, 0 ≤ G t y (curvature (G t) y u v v) u := by
  intro t ht y u v
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact h.nonneg t ⟨ht.1, hlt⟩ y u v
  have hnear := (SmoothLimit.tendstoNear_slices (f := fun _ : ℕ => G) (g := G) ordConnected_Icc
    (nontrivial_of_mem_mem_ne (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) h.pos.ne)
    isOpen_univ (fun b s _ hsub => Eventually.of_forall fun _ =>
      hflow.contDiffOn.mono (prod_mono hsub subset_rfl))
    (fun s _ => (hflow.isMetricOn s).contDiffOn)
    (fun l => (SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Icc h.pos) isOpen_univ
      hflow.contDiffOn l).continuousOn)
    (fun b s _ _ K _ _ l u hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu)
    ht (mem_univ y)).2
  have hlim := tendsto_apply_curvature hnear (Eventually.of_forall hflow.isMetricOn)
    (hflow.isMetricOn t) (mem_univ y) u v
  have hne := right_nhdsWithin_Ico_neBot h.pos
  exact ge_of_tendsto (hlim.mono_left (nhdsWithin_mono t Ico_subset_Icc_self))
    (eventually_mem_nhdsWithin.mono fun s hs => h.nonneg s hs y u v)

/-- `t R` does not decrease up to the end time. -/
theorem mul_scal_le_mul_scal_end (h : IsStandardSolution G T)
    (hflow : IsFlowOn G (Icc 0 T) univ) {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space 3) :
    t * scal (G t) y ≤ T * scal (G T) y := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · rfl
  have hS := (hflow.isMetricFamilyOn ordConnected_Icc (nontrivial_of_mem_mem_ne
    (left_mem_Icc.2 h.pos.le) (right_mem_Icc.2 h.pos.le) h.pos.ne)).contDiffOn_scal.continuousOn
  have hS' : ContinuousOn (fun s => scal (G s) y) (Icc 0 T) :=
    hS.comp (f := fun s => (s, y)) (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, mem_univ y⟩
  have hc : ContinuousOn (fun s => s * scal (G s) y) (Icc 0 T) := continuousOn_id.mul hS'
  exact le_at_end (T := T) (f := fun _ => t * scal (G t) y) (f' := fun s => s * scal (G s) y)
    hlt continuousOn_const
    (hc.mono (Icc_subset_Icc_left ht.1)) fun s hs => h.mul_scal_le_mul_scal ht.1 hs.1 hs.2 y

/-- **The past of the last slice**, non-collapsed with a worse constant. -/
theorem exists_isNoncollapsedPast_end (h : IsStandardSolution G T) (hκ : 0 ≤ κ)
    (hnc : IsNoncollapsedBelow κ ρ G T) (hflow : IsFlowOn G (Icc 0 T) univ) {K : ℝ}
    (hK : ∀ t ∈ Icc 0 T, ∀ y, derivSq (G t) 0 y ≤ K) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x),
      IsNoncollapsedPast (κ / 1728) ρ T g ∧ ∀ x, (g 0).inner x = G T x := by
  have hT := h.pos
  have hI : (Icc 0 T).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT.ne
  obtain ⟨g, hg, hgG⟩ := hflow.exists_metric_flow ordConnected_Icc hI
  have hnn := h.nonneg_end hflow
  have hsec : ∀ t ∈ Icc 0 T, KappaSolutions.HasNonnegSectionalCurvature (g t) := fun t ht => by
    intro x u v _
    rw [Global.chartG, chartMetric_of_inner_eq (hgG t ht) (chart_mem_atlas _ x)]
    exact (hflow.isMetricOn t).sectionalCurvature_nonneg_of_apply (mem_univ _) (hnn t ht _) u v
  have hscal : ∀ t ∈ Icc 0 T, ∀ y, Global.scal (g t) y = scal (G t) y := fun t ht y =>
    (global_scal_eq_and_derivSq_eq (hgG t ht) y).1
  have hmem : ∀ s ∈ Icc (-T) 0, T + s ∈ Icc 0 T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hTm : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have hnn0 : ∀ t y v, 0 ≤ G t y v v := fun t y v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((hflow.isMetricOn t).pos y (mem_univ y) v hv).le
  -- the metrics near the end are comparable
  have hdec : ∀ y v, ∀ t ∈ Icc 0 T, G T y v v ≤ G t y v v := fun y v t ht =>
    hflow.apply_le_apply (mem_univ y) (fun r hr => hnn r hr y) ht hTm ht.2 v
  obtain ⟨a, ha, hexp⟩ : ∃ a ∈ Ico 0 T, T / 2 ≤ a ∧
      Real.exp (2 * √(9 * K) * |a - T|) ≤ 4 := by
    refine ⟨max (T / 2) (T - 1 / (2 * √(9 * K) + 1)), ⟨le_max_of_le_left (by linarith),
      max_lt (by linarith) (sub_lt_self T (by positivity))⟩, le_max_left _ _, ?_⟩
    set a := max (T / 2) (T - 1 / (2 * √(9 * K) + 1))
    have ha : a ≤ T := max_le (by linarith) (sub_le_self T (by positivity))
    have h1 : 2 * √(9 * K) * |a - T| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ha)]
      calc 2 * √(9 * K) * (T - a) ≤ (2 * √(9 * K) + 1) * (1 / (2 * √(9 * K) + 1)) :=
            mul_le_mul (by linarith)
              (by linarith [le_max_right (T / 2) (T - 1 / (2 * √(9 * K) + 1))])
              (sub_nonneg.2 ha) (by positivity)
        _ = 1 := by field_simp
    exact (Real.exp_le_exp.2 h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hcmp : ∀ y v, G a y v v ≤ 4 * G T y v v := fun y v => by
    have hRic : ∀ s ∈ Icc 0 T, compSq (G s) (ricComp (G s)) y ≤ 9 * K := fun s hs => by
      refine (compSq_covIter_ricComp_le (hflow.isMetricOn s) (mem_univ y) 0).trans ?_
      push_cast
      linarith [hK s hs y]
    refine (hflow.apply_le_exp_mul subset_rfl (mem_univ y) hRic hTm (Ico_subset_Icc_self ha)
      v).trans
      (mul_le_mul_of_nonneg_right hexp.2 (hnn0 T y v))
  have hcomplete : IsComplete (g T) := by
    obtain ⟨Λ, hΛ, hexh⟩ := exists_exhaustion K a
    have hc := isComplete_of_inner_eq (hgG a (Ico_subset_Icc_self ha)) hΛ
      (hexh G T h ha.2 (fun t ht => hK t ⟨ht.1, ht.2.trans ha.2.le⟩) a (right_mem_Icc.2 ha.1))
    refine hc.of_inner_le two_pos (fun x v => ?_) fun x v => ?_
    · rw [hgG T hTm, hgG a (Ico_subset_Icc_self ha)]
      exact (hdec x v a (Ico_subset_Icc_self ha)).trans
        (le_mul_of_one_le_left (hnn0 a x v) (by norm_num))
    · rw [hgG T hTm, hgG a (Ico_subset_Icc_self ha)]
      exact (hcmp x v).trans (mul_le_mul_of_nonneg_right (by norm_num) (hnn0 T x v))
  refine ⟨fun s => g (T + s), ⟨?_, by simpa using hcomplete, fun s hs => hsec _ (hmem s hs),
    fun y s hs => ?_, ⟨9 * √K, fun y => ?_⟩, fun s hs y r hr hrρ hball => ?_⟩,
    fun x => by simpa using hgG T hTm x⟩
  · have h1 := (hg.comp_sub (-T)).mono (J := Icc (-T) 0)
      (fun s hs => by
        simp only [mem_preimage, sub_neg_eq_add, add_comm s]
        exact hmem s hs)
      ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (neg_nonpos.2 hT.le))
        (right_mem_Icc.2 (neg_nonpos.2 hT.le)) (neg_ne_zero.2 hT.ne'))
    simpa only [sub_neg_eq_add, add_comm _ T] using h1
  · rw [hscal _ (hmem s hs), add_zero, hscal T hTm]
    linarith [h.mul_scal_le_mul_scal_end hflow (hmem s hs) y]
  · rw [add_zero, hscal T hTm]
    exact (le_abs_self _).trans (abs_scal_le_of_derivSq_le (hflow.isMetricOn T) (hK T hTm y))
  · rcases (hmem s hs).2.lt_or_eq with hlt | heq
    · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_self hκ (by norm_num))
        (pow_nonneg hr.le 3))).trans
          (hnc _ ⟨(hmem s hs).1, hlt⟩ _ (hgG _ (hmem s hs)) y r hr hrρ hball)
    rw [heq] at hball ⊢
    have hac := Ico_subset_Icc_self ha
    have hsub : ball (g a) y (r / 6) ⊆ ball (g T) y r := by
      refine (ball_subset_ball_of_inner_le _ _ one_pos (fun x v => ?_) y (r / 6)).trans
        (Surgery.ball_subset_ball (by linarith))
      rw [hgG T hTm, hgG a hac, one_pow, one_mul]
      exact hdec x v a hac
    have hvol := hnc a ha _ (hgG a hac) y (r / 6) (by positivity) (by linarith) fun z hz => by
      have hR0 : 0 ≤ scal (G T) z :=
        (ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg (hflow.isMetricOn T) (mem_univ z)
          (hnn T hTm z)).1
      have hRT : scal (G T) z ≤ 9 * (r ^ 2)⁻¹ := by
        refine (le_abs_self _).trans ((abs_scal_le_of_derivSq_le (hflow.isMetricOn T)
          le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
        rw [← curvatureNormSq_eq_derivSq_zero (hflow.isMetricOn T) (mem_univ z),
          ← curvatureNorm_of_inner_eq (hgG T hTm) z]
        exact hball z (hsub hz)
      obtain ⟨hRa0, -, hRm⟩ := ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg
        (hflow.isMetricOn a) (mem_univ z) (hnn a hac z)
      have hRa : scal (G a) z ≤ 2 * scal (G T) z := by
        refine le_of_mul_le_mul_left ?_ (lt_of_lt_of_le (half_pos hT) hexp.1)
        refine (h.mul_scal_le_mul_scal_end hflow hac z).trans ?_
        linarith [mul_le_mul_of_nonneg_right hexp.1 hR0]
      rw [curvatureNorm_of_inner_eq (hgG a hac)]
      refine ((Real.sqrt_le_sqrt hRm).trans_eq (Real.sqrt_sq hRa0)).trans (hRa.trans ?_)
      rw [div_pow, inv_div, div_eq_mul_inv]
      linarith [inv_nonneg.2 (sq_nonneg r)]
    refine le_trans ?_ (measure_mono hsub)
    have hB := (Riemannian.isOpen_ball (g := g a) y (r / 6)).measurableSet
    have hle : Riemannian.volumeMeasure (g a) (ball (g a) y (r / 6)) ≤
        ENNReal.ofReal (√4 ^ 3) * Riemannian.volumeMeasure (g T) (ball (g a) y (r / 6)) := by
      rw [volumeMeasure_of_inner_eq (hgG a hac) hB, volumeMeasure_of_inner_eq (hgG T hTm) hB,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hB fun z _ => Global.gramDensity_le_ofReal_mul (c := 4)
        (hflow.isMetricOn T) (mem_univ z) (fun v w => (hflow.isMetricOn a).symm z v w)
        (by norm_num) (hnn0 a z) (hcmp z)
    have h8 : √(4 : ℝ) ^ 3 = 8 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      norm_num
    rw [h8] at hle
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal 8) (by simp)
      ENNReal.ofReal_ne_top).1 (le_trans ?_ (hvol.trans hle))
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Canonical neighbourhoods in the cap**, where the scalar curvature is positive. -/
theorem exists_isCanonicalAt_capCoord (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ y, g.inner y = capCoord y) →
      ∀ x, IsCanonicalAt g ε C x ∧ 0 < Global.scal g x := by
  obtain ⟨c₀, hc₀, hcap⟩ := exists_pos_le_scal_capCoord (n := 3) le_rfl
  obtain ⟨B₀, hB₀⟩ := exists_derivSq_capCoord_le (n := 3) 0
  obtain ⟨B₁, hB₁⟩ := exists_derivSq_capCoord_le (n := 3) 1
  obtain ⟨B₂, hB₂⟩ := exists_derivSq_capCoord_le (n := 3) 2
  obtain ⟨Z, N, η, hZ, hZ0, hη, hneck⟩ :=
    exists_isNeck_of_dilate_close (τ := 1 / 2) (by norm_num) (by norm_num) hε
  obtain ⟨D, hD⟩ := eventually_atTop.1 ((eventually_dilate_capCoord_eq
    (lam := fun r : ℝ => r) tendsto_id hZ0 hZ).and (eventually_ge_atTop 1))
  obtain ⟨C, hC, hslice⟩ := exists_isCanonicalAt_of_slice (τ := 1 / 2) (K := B₀) (C₁ := B₁)
    (C₂ := B₂) (ε := ε) (by norm_num) hc₀ (hD D le_rfl).2
  refine ⟨C, hC, fun g hg x => ⟨?_, ?_⟩⟩
  · refine hslice capCoord isMetricOn_capCoord 0 ⟨le_rfl, by norm_num⟩ g hg (fun y u v => ?_)
      (fun _ _ => le_rfl) hcap hB₀ hB₁ hB₂ (fun r hr => hneck capCoord isMetricOn_capCoord 0
        ⟨le_rfl, by norm_num⟩ g hg r (one_pos.trans_le (hD r hr).2) fun i _ z hz => ?_) x
    · refine le_trans ?_ (le_apply_curvature_capCoord y u v)
      refine mul_nonneg (by positivity) (mul_nonneg (rate_numbers_nonneg (sq_nonneg _)) ?_)
      have := real_inner_mul_inner_self_le u v
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
      nlinarith
    · have he : shrinking 0 = Surgery.cylinder := funext fun w => by simp [shrinking]
      rw [(((hD r hr).1 z hz).iteratedFDeriv ℝ i).eq_of_nhds, he, sub_self, norm_zero]
      exact hη.le
  · rw [(global_scal_eq_and_derivSq_eq hg x).1]
    exact hc₀.trans_le (hcap x)

/-- **Canonical neighbourhoods at the end time**, with one constant and positive scalar
curvature. -/
theorem exists_isCanonicalAt_end (hκ : 0 < κ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → IsNoncollapsedBelow κ ρ G T → T < 1 →
      IsFlowOn G (Icc 0 T) univ → (∃ K, ∀ t ∈ Icc 0 T, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ x, g.inner x = G T x) →
      ∀ x, IsCanonicalAt g ε C x ∧ 0 < Global.scal g x := by
  obtain ⟨C₁, L, hC₁, hL, hcan⟩ := KappaSolutions.exists_isCanonicalAt_of_past.{0}
    (show 0 < κ / 1728 by positivity) hε
  obtain ⟨C₂, Q₂, hC₂, hQ₂, hbd⟩ := exists_derivative_bounds_of_le_scal hκ hρ
  set Q := max (max (2 * L) (L / ρ ^ 2)) Q₂ with hQ
  have hQ0 : 0 < Q := lt_max_of_lt_right hQ₂
  obtain ⟨c, hc, hlow⟩ := exists_div_le_max_scal (C := C₂) hκ hρ hQ0
  set θ := max (1 / 2) (1 - c / Q)
  have hθ0 : (0 : ℝ) < θ := lt_max_of_lt_left (by norm_num)
  have hθ1 : θ < 1 := max_lt (by norm_num) (sub_lt_self 1 (div_pos hc hQ0))
  -- the data of the slices up to `θ`
  obtain ⟨K, hK⟩ := exists_derivSq_zero_le_of_noncollapsed hκ hρ hθ1
  obtain ⟨c₀, hc₀, hcap⟩ := exists_pos_le_scal_capCoord (n := 3) le_rfl
  obtain ⟨B₁, hB₁⟩ := exists_derivSq_le 3 1 K θ
  obtain ⟨B₂, hB₂⟩ := exists_derivSq_le 3 2 K θ
  obtain ⟨Z, N, η, hZ, hZ0, hη, hneck⟩ := exists_isNeck_of_dilate_close hθ0 hθ1 hε
  choose D hD using fun i : Fin (N + 1) => exists_forall_dilate_close (K := K) (τ := θ)
    (fun η hη => exists_derivSq_one_le K θ hη) hZ hZ0 i (ε := η) hη
  have hD1 : 1 ≤ 1 + ∑ i, |D i| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨C₃, hC₃, hslice⟩ := exists_isCanonicalAt_of_slice (τ := θ) (K := K) (C₁ := B₁)
    (C₂ := B₂) (ε := ε) hθ1 hc₀ hD1
  refine ⟨max C₁ C₃, hC₁.trans (le_max_left _ _), fun G T h hnc hT1 hflow hb g hg x => ?_⟩
  obtain ⟨K', hK'⟩ := hb
  have hT := h.pos
  have hTm : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have hF := hflow.isMetricFamilyOn ordConnected_Icc
    (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT.ne)
  have hline : ∀ (f : ℝ → Space 3 → ℝ) (y : Space 3),
      ContinuousOn (fun p : ℝ × Space 3 => f p.1 p.2) (Icc 0 T ×ˢ univ) →
      ContinuousOn (fun s => f s y) (Icc 0 T) := fun f y hc =>
    hc.comp (f := fun s => (s, y)) (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, mem_univ y⟩
  have hsc : ∀ y, ContinuousOn (fun s => scal (G s) y) (Icc 0 T) := fun y =>
    hline (fun s => scal (G s)) y hF.contDiffOn_scal.continuousOn
  have hlo : ∀ y, c₀ ≤ scal (G T) y := fun y =>
    le_at_end (T := T) (f := fun _ => c₀) (f' := fun t => scal (G t) y) hT
      continuousOn_const (hsc y)
      fun t ht => h.le_scal hcap ht y
  have hpos : 0 < Global.scal g x := by
    rw [(global_scal_eq_and_derivSq_eq hg x).1]
    exact hc₀.trans_le (hlo x)
  refine ⟨?_, hpos⟩
  rcases le_or_gt T θ with hle | hlt
  · -- before `θ` the bounds pass to the limit
    have hder : ∀ k B, (∀ t ∈ Ico 0 T, ∀ y, derivSq (G t) k y ≤ B) →
        ∀ y, derivSq (G T) k y ≤ B := fun k B hB y =>
      le_at_end (T := T) (f := fun t => derivSq (G t) k y) (f' := fun _ => B) hT
        (hline (fun s => derivSq (G s) k) y (hF.contDiffOn_derivSq k).continuousOn)
        continuousOn_const fun t ht => hB t ht y
    have hKt : ∀ t ∈ Ico 0 T, ∀ s ∈ Icc 0 t, ∀ y, derivSq (G s) 0 y ≤ K := fun t ht s hs =>
      hK G T h hnc s ⟨hs.1, hs.2.trans_lt ht.2⟩ (hs.2.trans (ht.2.le.trans hle))
    have hcap' : ∀ y v, G T y v v ≤ capCoord y v v := fun y v =>
      le_at_end (T := T) (f := fun t => G t y v v) (f' := fun _ => capCoord y v v) hT
        (((hflow.contDiffOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hs, mem_univ y⟩).clm_apply continuousOn_const).clm_apply continuousOn_const)
        continuousOn_const fun t ht => h.apply_le_capCoord ht y v
    refine (hslice (G T) (hflow.isMetricOn T) T ⟨hT.le, hle⟩ g hg (h.nonneg_end hflow T hTm) hcap'
      hlo (hder 0 K fun t ht => hKt t ht t (right_mem_Icc.2 ht.1))
      (hder 1 B₁ fun t ht => hB₁ G T h t (ht.2.le.trans hle) ht.2 (hKt t ht) t
        (right_mem_Icc.2 ht.1))
      (hder 2 B₂ fun t ht => hB₂ G T h t (ht.2.le.trans hle) ht.2 (hKt t ht) t
        (right_mem_Icc.2 ht.1))
      (fun r hr => hneck (G T) (hflow.isMetricOn T) T ⟨hT.le, hle⟩ g hg r
        (one_pos.trans_le (hD1.trans hr)) fun i hi z hz => ?_) x).mono hpos le_rfl
      (le_max_right _ _)
    have hr0 : r ≠ 0 := (one_pos.trans_le (hD1.trans hr)).ne'
    refine le_at_end (T := T) (f' := fun _ => η) (f := fun t =>
      ‖iteratedFDeriv ℝ i (dilate r (G t)) z - iteratedFDeriv ℝ i (shrinking t) z‖) hT
      (ContinuousOn.norm (ContinuousOn.sub (fun t ht =>
        ((hflow.dilate hr0).hasDerivWithinAt_iteratedFDeriv hT i ht
          (mem_univ z)).continuousWithinAt)
          (continuous_iteratedFDeriv_shrinking i (hZ0 hz)).continuousOn)) continuousOn_const
      fun t ht => ?_
    refine hD ⟨i, Nat.lt_succ_of_le hi⟩ G T h t (ht.2.le.trans hle) ht.2 (hKt t ht) r ?_ t
      (right_mem_Icc.2 ht.1) z hz
    exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _))).trans
        ((le_add_of_nonneg_left zero_le_one).trans hr)
  -- later the curvature is large
  obtain ⟨g', hpast, hg'⟩ := h.exists_isNoncollapsedPast_end hκ.le hnc hflow hK'
  obtain rfl : g = g' 0 := ContMDiffRiemannianMetric.ext_inner fun y v w => by rw [hg, hg']
  have hx : Q ≤ Global.scal (g' 0) x := by
    rw [(global_scal_eq_and_derivSq_eq hg x).1]
    by_contra! hlt'
    have h1 : c / (1 - T) ≤ max (scal (G T) x) Q :=
      le_at_end (T := T) (f := fun t => c / (1 - t)) (f' := fun t => max (scal (G t) x) Q) hT
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht =>
          (show (0 : ℝ) < 1 - t by linarith [ht.2]).ne')
        ((hsc x).sup continuousOn_const) fun t ht => hlow G T h hnc (fun s hs y hy =>
          (hbd G T h hnc s hs y ((le_max_right _ _).trans hy.le)).1) t ht x
    rw [max_eq_right hlt'.le, div_le_iff₀ (by linarith)] at h1
    have h2 : c / Q ≤ 1 - T := (div_le_iff₀' hQ0).2 h1
    linarith [le_max_right (1 / 2) (1 - c / Q)]
  refine (hcan (Space 3) g' ρ T
    ⟨Manifold.Orientation.ofModel (𝓡 3) (Module.finBasis ℝ (Space 3)).orientation⟩
    hρ hpast x ?_ ?_).mono hpos le_rfl (le_max_left _ _)
  · have h2L : 2 * L ≤ Global.scal (g' 0) x :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    nlinarith [mul_le_mul_of_nonneg_left ((le_max_left (1 / 2) (1 - c / Q)).trans hlt.le) hpos.le]
  · exact (div_le_iff₀ (pow_pos hρ 2)).1
      (((le_max_right _ _).trans (le_max_left _ _)).trans hx)

end Riemannian.IsStandardSolution

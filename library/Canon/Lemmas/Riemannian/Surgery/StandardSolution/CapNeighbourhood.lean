/-
Canonical neighbourhoods in standard solutions.
-/
import Canon.Lemmas.Riemannian.Cutoff.Chart
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarNeck
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.MetricDecrease
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.RadialControl
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Slice

/-!
# Standard solutions have canonical neighbourhoods

Up to a time `τ < 1` and with bounded curvature every point of a standard solution is on the
middle sphere of a neck or inside the ball that such a sphere bounds, which is a cap because the
scalar curvature stays above its initial minimum and the metrics decrease.

* `Riemannian.IsStandardSolution.le_scal`: the minimum principle for the scalar curvature.
* `Riemannian.IsStandardSolution.exists_isCanonicalAt_of_slice`: the neighbourhoods in one slice.
* `Riemannian.IsStandardSolution.exists_forall_isCanonicalAt`: the canonical neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord StandardCap

namespace StandardCap

variable {n : ℕ} {a : ℝ} {z : Space n}

/-- A stretch keeps the closed unit ball. -/
theorem norm_stretch_le_one (ha : 0 ≤ a) (hz : z ≠ 0) (h : ‖z‖ ≤ 1) : ‖stretch a z‖ ≤ 1 := by
  have h1 : Real.log (‖stretch a z‖ ^ 2) ≤ 0 := by
    rw [log_norm_sq_stretch a hz]
    exact mul_nonpos_of_nonneg_of_nonpos ha
      (Real.log_nonpos (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h))
  rw [Real.log_nonpos_iff (sq_nonneg _)] at h1
  nlinarith [norm_nonneg (stretch a z)]

/-- A stretch by a positive factor keeps the outside of the unit ball. -/
theorem one_lt_norm_stretch (ha : 0 < a) (h : 1 < ‖z‖) : 1 < ‖stretch a z‖ := by
  have hz : z ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
  have h1 : 0 < Real.log (‖stretch a z‖ ^ 2) := by
    rw [log_norm_sq_stretch a hz]
    exact mul_pos ha (Real.log_pos (one_lt_pow₀ h two_ne_zero))
  have h2 := (Real.log_pos_iff (sq_nonneg _)).1 h1
  nlinarith [norm_nonneg (stretch a z)]

end StandardCap

namespace IsStandardSolution

/-- **Minimum principle.** The scalar curvature of a standard solution stays above every lower
bound of its initial values. -/
theorem le_scal {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T c : ℝ}
    (h : IsStandardSolution G T) (hc : ∀ y : Space 3, c ≤ scal capCoord y) {t : ℝ}
    (ht : t ∈ Ico 0 T) (y : Space 3) : c ≤ scal (G t) y := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact h.initial ▸ hc y
  obtain ⟨K, hK⟩ := h.bounded t ht.2 0
  obtain ⟨L, hL⟩ := exists_lap_radius_le 3 K t
  have hI : (Icc (0 : ℝ) t).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.ne
  have hF := h.isFlowOn_Icc ht.2
  have hS : ∀ s, ContDiff ℝ ∞ (scal (G s)) := fun s =>
    contDiffOn_univ.1 (contDiffOn_scal (h.isFlowOn.isMetricOn s))
  refine sub_nonpos.1 (nonpos_of_exhaustion (v := fun s z => c - scal (G s) z)
    (v' := fun s z => -(lap (G s) (scal (G s)) z + 2 * tensorInner (G s) (ric (G s)) (ric (G s)) z))
    (B := c) (L := 0) (fun s _ => h.isFlowOn.isMetricOn s) contDiff_radius radius_nonneg
    isCompact_radius_le (fun s hs z => (hL G T h t le_rfl ht.2 hK s hs z).1)
    (continuousOn_const.sub (hF.isMetricFamilyOn ordConnected_Icc hI).contDiffOn_scal.continuousOn)
    (fun s _ => contDiff_const.sub (hS s))
    (fun s hs z => ?_) (fun s hs z => ?_) (fun s hs z _ => ?_) (fun z => ?_)
    (right_mem_Icc.2 h0.le) y)
  · exact sub_le_self c (ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg
      (h.isFlowOn.isMetricOn s) (mem_univ z) (h.nonneg s ⟨hs.1, hs.2.trans_lt ht.2⟩ z)).1
  · exact ((hF.hasDerivWithinAt_scal ordConnected_Icc hI (Ioc_subset_Icc_self hs)
      (mem_univ z)).mono (Icc_subset_Icc_right hs.2)).const_sub c
  · have he : lap (G s) (fun x => c - scal (G s) x) z = -lap (G s) (scal (G s)) z := by
      rw [show (fun x => c - scal (G s) x) = (fun _ => c) - scal (G s) from rfl,
        lap_sub isOpen_univ contDiffOn_const (hS s).contDiffOn (mem_univ z), lap_const, zero_sub]
    rw [he, zero_mul, add_zero, neg_le_neg_iff]
    linarith [tensorInner_self_nonneg (h.isFlowOn.isMetricOn s) (mem_univ z) (ric (G s))]
  · rw [h.initial]
    linarith [hc z]

/-- As the metrics decrease, they stay below the cap. -/
theorem apply_le_capCoord {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T : ℝ}
    (h : IsStandardSolution G T) {t : ℝ} (ht : t ∈ Ico 0 T) (y v : Space 3) :
    G t y v v ≤ capCoord y v v := by
  refine ((h.isFlowOn_Icc ht.2).apply_le_apply (mem_univ _)
    (fun r hr => h.nonneg r ⟨hr.1, hr.2.trans_lt ht.2⟩ _) (left_mem_Icc.2 ht.1)
    (right_mem_Icc.2 ht.1) ht.1 _).trans (le_of_eq ?_)
  rw [h.initial]

/-- Where the metric is at most the cap, two points of a closed ball of coordinates are nearer
than any bound of the lengths of its segments in the cap. -/
theorem mem_ball_of_capCoord_le {m : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    (hg : ∀ y, g.inner y = m y) (hle : ∀ y v, m y v v ≤ capCoord y v v) {D Λ s : ℝ}
    {x z : Space 3} (hx : x ∈ Metric.closedBall 0 D) (hz : z ∈ Metric.closedBall 0 D)
    (hΛ : ∀ w ∈ Metric.closedBall (0 : Space 3) D, capCoord w (z - x) (z - x) ≤ Λ)
    (hs : √Λ < s) : z ∈ ball g x s := by
  have hdist := riemannianEDist_chart_symm_le g (e := OpenPartialHomeomorph.refl (Space 3))
    (by simp) (convex_closedBall (0 : Space 3) D) (subset_univ _) hx hz (a := √Λ) fun w hw => by
      refine Real.sqrt_le_sqrt ?_
      rw [chartMetric_of_inner_eq hg (by simp)]
      exact (hle _ _).trans (hΛ w hw)
  exact lt_of_le_of_lt hdist
    ((ENNReal.ofReal_lt_ofReal_iff ((Real.sqrt_nonneg _).trans_lt hs)).2 hs)

/-- The closed ball of radius `r` is a cap when the stretch makes its boundary the middle of a
neck. -/
theorem isCapPoint_of_isNeck_stretch
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    {ε Q C r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hφ : Surgery.IsNeck g ε Q fun z => r • stretch a z) {x : Space 3} (hx : ‖x‖ < r)
    (hK : ∀ z ∈ Metric.closedBall (0 : Space 3) r, Q ≤ C * Global.scal g z ∧
      Global.scal g z ≤ C * Q ∧ z ∈ ball g x (C / √Q)) :
    Surgery.IsCapPoint g ε C x := by
  refine ⟨_, Q, _, hφ, ?_, Or.inl ?_, ?_, ?_, hK⟩
  · rw [interior_closedBall _ hr.ne']
    exact mem_ball_zero_iff.2 hx
  · refine ⟨fun z => r • (z : Space 3),
      ((Homeomorph.smulOfNeZero r hr.ne').isEmbedding).comp Topology.IsEmbedding.subtypeVal,
      ?_, ?_⟩
    · rw [← image_univ, show (fun z : Metric.closedBall (0 : Space 3) 1 => r • (z : Space 3)) =
        (fun z => r • z) ∘ Subtype.val from rfl, image_comp, image_univ, Subtype.range_val,
        image_smul, smul_closedBall r (0 : Space 3) zero_le_one, smul_zero, Real.norm_eq_abs,
        abs_of_pos hr, mul_one]
    · have hunit : ∀ z : Space 3, ‖z‖ = 1 → stretch a z = z := fun z hz => by
        simp [stretch, stretchFactor, hz]
      ext w
      simp only [mem_range, mem_image, Subtype.exists]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, by rw [hunit z (mem_sphere_zero_iff_norm.1 hz)]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, by rw [hunit z (mem_sphere_zero_iff_norm.1 hz)]⟩
  · rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le
      (norm_stretch_le_one ha.le (Surgery.ne_zero_of_mem_shell hz) hz1)
  · rw [disjoint_left]
    rintro _ ⟨z, ⟨-, hz1⟩, rfl⟩ hmem
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hmem
    exact (one_lt_norm_stretch ha hz1).not_ge
      (le_of_mul_le_mul_left (hmem.trans_eq (mul_one r).symm) hr)

/-- The two derivative bounds of a canonical neighbourhood, from bounds of the derivatives of the
curvature and a positive lower bound of the scalar curvature. -/
theorem derivative_bounds {G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    (hg : ∀ y, g.inner y = G y) (hm : IsMetricOn G univ) {x : Space 3}
    (hsec : ∀ u v, 0 ≤ G x (curvature G x u v v) u) {c C₁ C₂ C : ℝ} (hc : 0 < c)
    (hlo : c ≤ scal G x) (h1 : derivSq G 1 x ≤ C₁) (h2 : derivSq G 2 x ≤ C₂)
    (hC1 : 3 ^ 4 * C₁ / c ^ 3 ≤ C) (hC2 : 3 ^ 3 * √C₂ / c ^ 2 + 1 ≤ C) :
    Global.gradInner g (Global.scal g) (Global.scal g) x ≤ C * Global.scal g x ^ 3 ∧
      |Global.lap g (Global.scal g) x + 2 * Global.ricNormSq g x| ≤
        C * Global.scal g x ^ 2 := by
  have hR : ∀ z, Global.scal g z = scal G z := fun z => by
    rw [Global.scal, (Global.chartG_eq_of_inner hg z).1, (Global.chartG_eq_of_inner hg z).2]
  have hfun : Global.scal g = scal G := funext hR
  refine ⟨?_, ?_⟩
  · have hC0 : 0 ≤ C := (div_nonneg (mul_nonneg (by norm_num)
      ((compSq_nonneg hm (mem_univ x) _).trans h1)) (pow_nonneg hc.le 3)).trans hC1
    rw [Global.gradInner, (Global.chartG_eq_of_inner hg x).1,
      (Global.chartG_eq_of_inner hg x).2, chartAt_self_eq, hR x, hfun]
    refine (gradInner_scal_le_derivSq_one hm (mem_univ x)).trans ?_
    calc (3 : ℝ) ^ 4 * derivSq G 1 x ≤ 3 ^ 4 * C₁ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 ^ 4 * C₁ / c ^ 3 * c ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero 3 hc.ne')).symm
      _ ≤ C * scal G x ^ 3 :=
          mul_le_mul hC1 (pow_le_pow_left₀ hc.le hlo 3) (by positivity) hC0
  · rw [Global.lap, Global.ricNormSq, (Global.chartG_eq_of_inner hg x).1,
      (Global.chartG_eq_of_inner hg x).2, chartAt_self_eq, hR x, hfun]
    have hlap : |lap G (scal G) x| ≤ 3 ^ 3 * √C₂ :=
      (Real.abs_le_sqrt ((sq_lap_scal_le hm (mem_univ x)).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity)))).trans_eq (by
          rw [Real.sqrt_mul (by positivity), show ((3 : ℕ) : ℝ) ^ 6 = (3 ^ 3) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 ^ 3)])
    obtain ⟨-, hT2, -⟩ :=
      ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg hm (mem_univ x) hsec
    have hp : 0 ≤ 3 ^ 3 * √C₂ / c ^ 2 := by positivity
    calc _ ≤ |lap G (scal G) x| + |2 * tensorInner G (ric G) (ric G) x| := abs_add_le _ _
      _ ≤ 3 ^ 3 * √C₂ / c ^ 2 * c ^ 2 + scal G x ^ 2 := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne'),
            abs_of_nonneg (mul_nonneg two_pos.le (tensorInner_self_nonneg hm (mem_univ x) _))]
          linarith
      _ ≤ (3 ^ 3 * √C₂ / c ^ 2 + 1) * scal G x ^ 2 := by
          rw [add_mul, one_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hc.le hlo 2) hp) _
      _ ≤ C * scal G x ^ 2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)

/-- **Canonical neighbourhoods in a slice.** A metric on `ℝ³` with non-negative curvature that is
at most the cap, has `c ≤ R` and bounds of `|Rm|²`, `|∇Rm|²` and `|∇²Rm|²`, and has the necks of
scale `1 / (1 - t)` about the spheres of radius at least `D`, has canonical neighbourhoods, with
constant independent of the metric and of `t ≤ τ`. -/
theorem exists_isCanonicalAt_of_slice {τ c K C₁ C₂ D ε : ℝ} (hτ : τ < 1) (hc : 0 < c)
    (hD1 : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, IsMetricOn m univ →
      ∀ t ∈ Icc 0 τ, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ y, g.inner y = m y) →
      (∀ y u v, 0 ≤ m y (curvature m y u v v) u) → (∀ y v, m y v v ≤ capCoord y v v) →
      (∀ y, c ≤ scal m y) → (∀ y, derivSq m 0 y ≤ K) → (∀ y, derivSq m 1 y ≤ C₁) →
      (∀ y, derivSq m 2 y ≤ C₂) →
      (∀ r, D ≤ r → Surgery.IsNeck g ε (1 / (1 - t)) fun z => r • stretch √(1 - t) z) →
      ∀ x, Surgery.IsCanonicalAt g ε C x := by
  -- the lengths of segments in the cap
  have hcont : ContinuousOn (fun p : Space 3 × Space 3 × Space 3 =>
      capCoord p.1 (p.2.1 - p.2.2) (p.2.1 - p.2.2))
      (Metric.closedBall 0 D ×ˢ Metric.closedBall 0 D ×ˢ Metric.closedBall 0 D) := by
    have h := (contDiffOn_univ.1 isMetricOn_capCoord.contDiffOn).continuous
      (f := capCoord (E := Space 3))
    exact (((h.comp continuous_fst).clm_apply
      (continuous_snd.fst.sub continuous_snd.snd)).clm_apply
        (continuous_snd.fst.sub continuous_snd.snd)).continuousOn
  obtain ⟨Λ, hΛ⟩ := ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _))).bddAbove_image hcont
  obtain ⟨C, hC1, hCQ, hCS, hCd, hCg, hCl⟩ : ∃ C : ℝ, 1 ≤ C ∧ 1 / (1 - τ) / c ≤ C ∧
      9 * √K ≤ C ∧ √Λ * √(1 / (1 - τ)) < C ∧ 3 ^ 4 * |C₁| / c ^ 3 ≤ C ∧
      3 ^ 3 * √|C₂| / c ^ 2 + 1 ≤ C := by
    refine ⟨|1 / (1 - τ) / c| + 9 * √K + √Λ * √(1 / (1 - τ)) + |3 ^ 4 * |C₁| / c ^ 3| +
      (3 ^ 3 * √|C₂| / c ^ 2 + 1) + 1, ?_⟩
    have h1 := le_abs_self (1 / (1 - τ) / c)
    have h2 := le_abs_self (3 ^ 4 * |C₁| / c ^ 3)
    have h3 := abs_nonneg (1 / (1 - τ) / c)
    have h4 := abs_nonneg (3 ^ 4 * |C₁| / c ^ 3)
    have h5 : 0 ≤ 3 ^ 3 * √|C₂| / c ^ 2 := by positivity
    have h6 : 0 ≤ √Λ * √(1 / (1 - τ)) := by positivity
    have h7 : 0 ≤ 9 * √K := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨C, hC1, fun m hm t ht g hg hsec hle hlo h0 h1d h2d hφ x => ?_⟩
  have hτ0 : (0 : ℝ) < 1 - τ := by linarith
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  refine ⟨?_, derivative_bounds hg hm (hsec x) hc (hlo x) ((h1d x).trans (le_abs_self _))
    ((h2d x).trans (le_abs_self _)) hCg hCl⟩
  rcases le_or_gt D ‖x‖ with hx | hx
  · have hx0 : ‖x‖ ≠ 0 := by linarith
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
    refine Or.inl ⟨_, _, hφ ‖x‖ hx, ‖x‖⁻¹ • x, h1, ?_⟩
    simp [stretch, stretchFactor, h1, smul_smul, hx0]
  refine Or.inr (Or.inl (isCapPoint_of_isNeck_stretch (by linarith) (Real.sqrt_pos.2 ht1)
    (hφ D le_rfl) hx fun z hz => ?_))
  have hR : Global.scal g z = scal m z := by
    rw [Global.scal, (Global.chartG_eq_of_inner hg z).1, (Global.chartG_eq_of_inner hg z).2]
  have hQ : (1 : ℝ) ≤ 1 / (1 - t) := (one_le_div ht1).2 (by linarith [ht.1])
  have hQτ : 1 / (1 - t) ≤ 1 / (1 - τ) := one_div_le_one_div_of_le hτ0 (by linarith [ht.2])
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]
    refine hQτ.trans ((div_mul_cancel₀ _ hc.ne').symm.le.trans ?_)
    exact mul_le_mul hCQ (hlo z) hc.le (by linarith)
  · rw [hR]
    exact ((le_abs_self _).trans (abs_scal_le_of_derivSq_le hm (h0 z))).trans
      (hCS.trans (le_mul_of_one_le_right (by linarith) hQ))
  · refine mem_ball_of_capCoord_le hg hle (mem_closedBall_zero_iff.2 hx.le) hz
      (fun w hw => hΛ ⟨(w, z, x), ⟨hw, hz, mem_closedBall_zero_iff.2 hx.le⟩, rfl⟩) ?_
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by linarith))]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQτ) (Real.sqrt_nonneg _)) hCd

/-- **Canonical neighbourhoods of standard solutions.** For `τ < 1` and `ε > 0` every point at a
time `t ≤ τ` of a standard solution with `|Rm|² ≤ K` up to `t` has a canonical neighbourhood with
parameters `ε` and `C`, the constant independent of the solution and of the time. -/
theorem exists_forall_isCanonicalAt {τ K : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ t ∈ Ico 0 T, t ≤ τ →
      (∀ s ∈ Icc 0 t, ∀ y, derivSq (G s) 0 y ≤ K) →
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ y, g.inner y = G t y) →
      ∀ x, Surgery.IsCanonicalAt g ε C x := by
  obtain ⟨D, hD1, hD⟩ := exists_forall_isNeck (K := K) hτ hτ1 hε
  obtain ⟨c, hc, hcap⟩ := exists_pos_le_scal_capCoord (n := 3) le_rfl
  obtain ⟨C₁, hC₁⟩ := exists_derivSq_le 3 1 K τ
  obtain ⟨C₂, hC₂⟩ := exists_derivSq_le 3 2 K τ
  obtain ⟨C, hC1, hC⟩ := exists_isCanonicalAt_of_slice (τ := τ) (K := K) (C₁ := C₁) (C₂ := C₂)
    (ε := ε) hτ1 hc hD1
  refine ⟨C, hC1, fun G T h t htT htτ hK g hg x => ?_⟩
  have ht : t ∈ Icc 0 t := right_mem_Icc.2 htT.1
  exact hC (G t) (h.isFlowOn.isMetricOn t) t ⟨htT.1, htτ⟩ g hg (h.nonneg t htT)
    (h.apply_le_capCoord htT) (h.le_scal hcap htT) (hK t ht)
    (hC₁ G T h t htτ htT.2 hK t ht) (hC₂ G T h t htτ htT.2 hK t ht)
    (hD G T h t htτ htT.2 hK t ht g hg) x

end IsStandardSolution

end Riemannian

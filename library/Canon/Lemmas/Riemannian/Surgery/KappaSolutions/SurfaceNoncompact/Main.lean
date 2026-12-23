/-
There are no noncompact kappa solutions of dimension two.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Annuli
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Backwards
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Growth
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.InnerArea
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.TotalCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Harnack

/-!
# Kappa solutions on noncompact surfaces

By the trace Harnack inequality a noncompact surface kappa solution would have `R d² ≤ A` at
time `0`, so area at least `θ s²` in all balls by noncollapsing, and finite total curvature `M`.
Then the curvature on the annulus at distance `r` is `o(r⁻²)` from shortly before time `0` back
to time `-N r²`, so the curvature mass in the disc of radius `r` stays near `M` and its area at
time `-N r²` is at least a multiple of `N M r²`.  It is at most `C r²` with `C` independent of
`N`: so `M = 0`.

* `Riemannian.KappaSolutions.IsKappaSolution.false_of_noncompact_surface`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Filter MeasureTheory Set

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

/-- A positive number below `1`, with a quarter as bound on one multiple and `T / 8` on
another. -/
private theorem exists_pos_le_one {B k T : ℝ} (hB : 0 < B) (hk : 0 ≤ k) (hT : 0 < T) :
    ∃ δ > 0, δ ≤ 1 ∧ B * δ ≤ 1 / 4 ∧ k * δ ≤ T / 8 := by
  refine ⟨min 1 (min (1 / (4 * B)) (T / (8 * (k + 1)))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hB.le).trans
      (le_of_eq ?_)
    field_simp
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hk).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- With `N = 8 C / T + 2` a mass above `5 T / 8` over the time span `(N - δ) r²` contradicts an
area of at most `2 C r²`. -/
private theorem false_of_mass_le {r δ ε k T C N : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε) (hk : 0 ≤ k) (hC : 0 ≤ C) (hT : 0 < T) (hN : N = 8 * C / T + 2)
    (hεk : k * N * ε ≤ T / 8)
    (h : (N - δ) * r ^ 2 * (5 * T / 8) ≤
      C * 2 * r ^ 2 + ε * k / r ^ 2 * ((N - δ) * r ^ 2) ^ 2 / 2) : False := by
  have h5 : T * (N - 2) = 8 * C := by rw [hN]; field_simp; ring
  have hNδ : 0 ≤ N - δ := by nlinarith
  have h2 : (N - δ) * (5 * T / 8) ≤ C * 2 + T / 16 * (N - δ) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hr 2)
    have e : ε * k / r ^ 2 * ((N - δ) * r ^ 2) ^ 2 / 2 =
        r ^ 2 * ((N - δ) * (ε * k * (N - δ)) / 2) := by field_simp
    have h3 : ε * k * (N - δ) ≤ T / 8 :=
      (mul_le_mul_of_nonneg_left (show N - δ ≤ N by linarith) (mul_nonneg hε hk)).trans
        (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg r) hNδ)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hδ1 hT.le]

section Area

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- The area of a disc about `p` grows at most quadratically, with the unit disc as reference. -/
theorem volumeMeasure_closedBall_two_mul_le {h₀ : ContMDiffRiemannianMetric (𝓡 2) ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : M => TangentSpace (𝓡 2) x)}
    [PreconnectedSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
        ⟨h₀.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hc : IsComplete h₀) (hK : HasNonnegSectionalCurvature h₀) (p : M) {r : ℝ} (hr : 1 ≤ r) :
    Riemannian.volumeMeasure h₀ (Metric.closedBall p (2 * r)) ≤
      ENNReal.ofReal (4 * (Riemannian.volumeMeasure h₀).real (Metric.closedBall p 1) * r ^ 2) := by
  have := properSpace_of_isComplete h₀ hc hd
  have hr0 : 0 < r := one_pos.trans_le hr
  have := hK.pow_mul_volumeMeasure_closedBall_le hc hd p (1 / (2 * r))
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩ (2 * r)
  rw [one_div_mul_cancel (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_comm,
    ← ENNReal.le_div_iff_mul_le (Or.inl (by simp [hr0.ne']))
      (Or.inl ENNReal.ofReal_ne_top)] at this
  refine this.trans_eq ?_
  rw [← ENNReal.ofReal_toReal (volumeMeasure_compact_lt_top h₀
    (isCompact_closedBall p 1)).ne, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  simp only [Measure.real]
  field_simp
  ring

end Area

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

omit [T2Space M] [PreconnectedSpace M] in
/-- Curvature at most `B / r²`, and at most `ε / r²` before time `-δ r²`, lets a tangent vector
grow at most twofold back to time `-N r²` if `B δ` and `N ε` are at most a quarter. -/
theorem IsKappaSolution.inner_le_two_mul (h : IsKappaSolution κ g) {r δ ε B N : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδΛ : B * δ ≤ 1 / 4) (hε : 0 < ε) (hεΛ : N * ε ≤ 1 / 4) (hB : 0 ≤ B)
    {t : ℝ} (ht0 : -(N * r ^ 2) ≤ t) (ht : t ≤ 0) {w : M}
    (hB0 : ∀ s ≤ 0, Global.scal (g s) w ≤ B / r ^ 2)
    (hε0 : ∀ s ≤ -(δ * r ^ 2), Global.scal (g s) w ≤ ε / r ^ 2)
    (v : TangentSpace (𝓡 2) w) : (g t).inner w v v ≤ 2 * (g 0).inner w v v := by
  have hg := h.flow
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le zero_le_two two_ne_zero).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h0 := Global.inner_apply_self_nonneg (h := g 0) w v
  set t₁ := max t (-(δ * r ^ 2))
  have ht₁ : t₁ ≤ 0 := max_le ht (neg_nonpos.2 (by positivity))
  have e2 : (g t).inner w v v ≤ Real.exp (1 / 4) * (g t₁).inner w v v := by
    rcases le_total t (-(δ * r ^ 2)) with hle | hle
    · rw [show t₁ = -(δ * r ^ 2) from max_eq_right hle]
      refine (hg.inner_le_exp_scal_mul hle (Icc_subset_Iic_self.trans (Iic_subset_Iic.2
        (neg_nonpos.2 (by positivity)))) (fun u hu => hε0 u hu.2) v).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
          (Global.inner_apply_self_nonneg (h := g _) w v))
      calc ε / r ^ 2 * (-(δ * r ^ 2) - t) ≤ ε / r ^ 2 * (N * r ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = ε * N := by field_simp
        _ ≤ 1 / 4 := by linarith [mul_comm ε N]
    · rw [show t₁ = t from max_eq_left hle]
      exact le_mul_of_one_le_left (Global.inner_apply_self_nonneg (h := g t) w v)
        (Real.one_le_exp (by norm_num))
  have e1 : (g t₁).inner w v v ≤ Real.exp (1 / 4) * (g 0).inner w v v := by
    refine (hg.inner_le_exp_scal_mul ht₁ Icc_subset_Iic_self (fun u hu => hB0 u hu.2)
      v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0)
    calc B / r ^ 2 * (0 - t₁) ≤ B / r ^ 2 * (δ * r ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_right t (-(δ * r ^ 2))]) (by positivity)
      _ = B * δ := by field_simp
      _ ≤ 1 / 4 := hδΛ
  refine (e2.trans (mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by norm_num at hexp ⊢; exact hexp) h0

/-- **No kappa solution of dimension two is noncompact.** -/
theorem IsKappaSolution.false_of_noncompact_surface [NoncompactSpace M]
    (h : IsKappaSolution κ g) : False := by
  have hH := fun t (ht : t ≤ (0 : ℝ)) (x : M) => h.gradInner_scal_le (by norm_num) ht x
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g 0)
  subst hm
  have hg := h.flow
  have hc := h.isComplete 0 le_rfl
  have hK := h.nonneg 0 le_rfl
  have := properSpace_of_isComplete (g 0) hc hd
  obtain ⟨p, hp⟩ := h.scal_pos 0 le_rfl
  have hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z := fun t ht => (h.nonneg t ht).scal_nonneg
  have hrate : ∀ t ≤ 0, ∀ z,
      0 ≤ Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z :=
    fun t ht z => h.rate_nonneg (by norm_num) ht z
  have hlap : ∀ t ≤ 0, ∀ z,
      -Global.scal (g t) z ^ 2 ≤ Global.lap (g t) (Global.scal (g t)) z := fun t ht z => by
    have := hrate t ht z
    rw [Global.ricNormSq_eq_sq_div_two] at this
    linarith
  have hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z :=
    fun s t hst ht z => h.monotoneOn_scal_of_le_three (by norm_num) z (hst.trans ht) ht hst
  have hinner : ∀ t ≤ 0, ∀ (z : M) (v : TangentSpace (𝓡 2) z),
      (g 0).inner z v v ≤ (g t).inner z v v := fun t ht => h.inner_le ht le_rfl
  -- quadratic decay, area lower bound, area upper bounds
  obtain ⟨A, hA⟩ := exists_forall_scal_mul_dist_sq_le hg hd (hK.isNonnegCurved hc hd) hR hrate hH
    hmono p
  have hA0 : 0 ≤ A := (mul_nonneg (hR 0 le_rfl p) (sq_nonneg _)).trans (hA p)
  obtain ⟨θ, hθ, hθ0⟩ := h.exists_mul_sq_le_volumeMeasure_ball hd hA
  obtain ⟨C, hC, hCI⟩ := exists_volumeMeasure_closedBall_le_of_inner_le hd hc hK hθ hθ0
  have hI : ∀ t ≤ 0, ∀ r > 0, ∀ L : ℝ, 1 ≤ L →
      (∀ w, r / 2 ≤ dist p w → dist p w ≤ 2 * r → ∀ v : TangentSpace (𝓡 2) w,
        (g t).inner w v v ≤ L * (g 0).inner w v v) →
      Riemannian.volumeMeasure (g t) (Metric.closedBall p r) ≤ ENNReal.ofReal (C * L * r ^ 2) :=
    fun t ht r hr L hL hle => hCI (g t) (h.isComplete t ht) (h.nonneg t ht)
      (fun x s hs => h.mul_sq_le_volumeMeasure_ball_of_zero hθ0 ht x hs) p r L hr (one_pos.trans_le hL) hle
  set μ := Riemannian.volumeMeasure (g 0)
  set a := 4 * μ.real (Metric.closedBall p 1)
  have ha0 : 0 ≤ a := by positivity
  have ha : ∀ r, 1 ≤ r → μ (Metric.closedBall p (2 * r)) ≤ ENNReal.ofReal (a * r ^ 2) :=
    fun r hr => volumeMeasure_closedBall_two_mul_le hd hc hK p hr
  have hint := integrable_scal_of_area_le hg hd hR hlap hmono hinner hA ha0 hC ha hI
  -- the total curvature
  obtain ⟨T, hTe⟩ : ∃ T, ∫ x, Global.scal (g 0) x ∂μ = T := ⟨_, rfl⟩
  have hT : 0 < T := by
    refine hTe ▸ (integral_pos_iff_support_of_nonneg (hR 0 le_rfl) hint).2 ?_
    exact volumeMeasure_pos_of_isOpen (g 0)
      ((Global.contMDiff_scal (g 0)).continuous.isOpen_support) ⟨p, hp.ne'⟩
  obtain ⟨N, hNe⟩ : ∃ N, N = 8 * C / T + 2 := ⟨_, rfl⟩
  have hN : 2 ≤ N := hNe ▸ le_add_of_nonneg_left (div_nonneg (by linarith) hT.le)
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * (3 * cutoffConst) ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ mul_nonneg (by norm_num) (sq_nonneg _)
  obtain ⟨B, hBe⟩ : ∃ B, B = 64 * A + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by linarith
  obtain ⟨δ, hδ, hδ1, hδΛ, hδm⟩ :=
    exists_pos_le_one (k := B * (b + B) * (2 * a)) hB (by positivity) hT
  obtain ⟨ε, hε, hε1, hεΛ, hεm⟩ :=
    exists_pos_le_one (k := (b + 1) * (2 * a) * N) (show 0 < N by linarith) (by positivity) hT
  -- a large radius
  obtain ⟨r₀, hr₀⟩ := exists_forall_scal_le_div_sq hg hd hR hrate hH hmono hA hθ
    (fun x s hs => by rw [← ball_eq_metricBall hd]; exact hθ0 x s hs) hint
    (show 0 < 4 * δ by positivity) (show 0 < ε / 4 by positivity)
  have hcov : AECover μ atTop fun r : ℝ => Metric.ball p (r / 2) :=
    { ae_eventually_mem := ae_of_all _ fun x => by
        filter_upwards [eventually_gt_atTop (2 * dist x p)] with r hr
        rw [Metric.mem_ball]
        linarith
      measurableSet := fun _ => Metric.isOpen_ball.measurableSet }
  obtain ⟨r, hrT, hr1, hrr₀⟩ := ((hTe ▸
    hcov.integral_tendsto_of_countably_generated hint).eventually
    (lt_mem_nhds (show 3 * T / 4 < T by linarith)) |>.and
      ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2 * r₀)))).exists
  have hr : 0 < r := one_pos.trans_le hr1
  obtain ⟨φ, hφ, hφ01, hφ1, hφs, hflux⟩ := exists_cutoff_flux_le (g 0) hd p hr
  have hφc : HasCompactSupport φ := (isCompact_closedBall p r).of_isClosed_subset
    (isClosed_tsupport φ) hφs
  -- the annulus
  have hB0 : ∀ s ≤ 0, ∀ w, r / 8 ≤ dist p w → Global.scal (g s) w ≤ B / r ^ 2 := fun s hs w hw => by
    have hw0 : 0 < dist p w := lt_of_lt_of_le (by positivity) hw
    refine (hmono s 0 hs le_rfl w).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc Global.scal (g 0) w * r ^ 2 ≤ Global.scal (g 0) w * (64 * dist p w ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (hR 0 le_rfl w)
      _ ≤ 64 * A := by linarith [hA w]
      _ ≤ B := by linarith
  have hε0 : ∀ s ≤ -(δ * r ^ 2), ∀ w, r / 8 ≤ dist p w → Global.scal (g s) w ≤ ε / r ^ 2 :=
    fun s hs w hw => by
    have h1 := hr₀ (r / 2) (by linarith) w (by linarith)
    rw [show -(4 * δ * (r / 2) ^ 2) = -(δ * r ^ 2) by ring] at h1
    refine (hmono s _ hs (neg_nonpos.2 (by positivity)) w).trans (h1.trans_eq ?_)
    field_simp
    ring
  have hΛle : ∀ t, -(N * r ^ 2) ≤ t → t ≤ 0 → ∀ w, r / 8 ≤ dist p w →
      ∀ v : TangentSpace (𝓡 2) w, (g t).inner w v v ≤ 2 * (g 0).inner w v v :=
    fun t ht0 ht w hw v => h.inner_le_two_mul hr hδ hδΛ hε hεΛ hB.le ht0 ht
      (fun u hu => hB0 u hu w hw) (fun u hu => hε0 u hu w hw) v
  have hL : ∀ s, -(N * r ^ 2) ≤ s → s ≤ 0 → ∀ D > 0,
      (∀ w, r / 8 ≤ dist p w → Global.scal (g s) w ≤ D / r ^ 2) →
      |∫ x, Global.gradInner (g s) φ (Global.scal (g s)) x
        ∂(Riemannian.volumeMeasure (g s))| ≤ D * (b + D) * (2 * a) / r ^ 2 :=
    fun s hs0 hs D hD hDle => by
    refine (hflux (g s) (hinner s hs) _ (Global.contMDiff_scal (g s)) (hR s hs) (hlap s hs)
      (D / r ^ 2) (by positivity) fun x hx _ => hDle x (by linarith)).trans ?_
    have hv := volumeMeasure_annulus_le (g := g) (t := s) (Λ := 2) hr zero_le_two
      (fun x hx _ v => hΛle s hs0 hs x hx.le v) (ha r hr1) ha0
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    rw [hb]
    field_simp
  -- the mass stays large
  set mass := fun s => ∫ x, φ x * Global.scal (g s) x ∂(Riemannian.volumeMeasure (g s))
  have hm0 : 3 * T / 4 ≤ mass 0 := by
    refine hrT.le.trans ?_
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (g := fun x => φ x *
      Global.scal (g 0) x) fun x hx => by
        show _ = φ x * _
        rw [hφ1 x (by rw [dist_comm]; exact hx), one_mul]]
    exact setIntegral_le_integral (Global.integrable_of_hasCompactSupport _
      (hφ.continuous.mul (Global.contMDiff_scal (g 0)).continuous) hφc.mul_right)
      (ae_of_all _ fun x => mul_nonneg (hφ01 x).1 (hR 0 le_rfl x))
  set t₁ := -(δ * r ^ 2)
  have ht₁ : t₁ ≤ 0 := neg_nonpos.2 (by positivity)
  have hNδ : -(N * r ^ 2) ≤ t₁ := neg_le_neg (mul_le_mul_of_nonneg_right (by linarith)
    (sq_nonneg r))
  have hm1 : 5 * T / 8 ≤ mass t₁ := by
    have hvar := (convex_Icc t₁ 0).norm_image_sub_le_of_norm_hasDerivWithin_le (f := mass)
      (C := B * (b + B) * (2 * a) / r ^ 2)
      (fun s hs => (hg.hasDerivWithinAt_integral_mul_scal hφ hφc
        (show s ∈ Iic (0 : ℝ) from hs.2)).mono Icc_subset_Iic_self)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_neg]
        exact hL s (hNδ.trans hs.1) hs.2 B (by positivity) fun w hw => hB0 s hs.2 w hw)
      (left_mem_Icc.2 ht₁) (right_mem_Icc.2 ht₁)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht₁)] at hvar
    have e : B * (b + B) * (2 * a) / r ^ 2 * (0 - t₁) = B * (b + B) * (2 * a) * δ := by
      simp only [t₁]
      field_simp
      ring
    linarith [(abs_le.1 hvar).2]
  have harea : ∫ x, φ x ∂(Riemannian.volumeMeasure (g (-(N * r ^ 2)))) ≤ C * 2 * r ^ 2 := by
    set ν := Riemannian.volumeMeasure (g (-(N * r ^ 2)))
    have ht : -(N * r ^ 2) ≤ 0 := neg_nonpos.2 (by positivity)
    have hfin : ν (Metric.closedBall p r) < ⊤ :=
      volumeMeasure_compact_lt_top _ (isCompact_closedBall p r)
    have h1 := hI _ ht r hr 2 one_le_two fun w hw _ v =>
      hΛle _ le_rfl ht w (by linarith) v
    calc ∫ x, φ x ∂ν = ∫ x in Metric.closedBall p r, φ x ∂ν :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
            image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)).symm
      _ ≤ ∫ _ in Metric.closedBall p r, (1 : ℝ) ∂ν := setIntegral_mono_on
          (Global.integrable_of_hasCompactSupport _ hφ.continuous hφc).integrableOn
          (integrableOn_const hfin.ne) Metric.isClosed_closedBall.measurableSet
          fun x _ => (hφ01 x).2
      _ = ν.real (Metric.closedBall p r) := by simp
      _ ≤ C * 2 * r ^ 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hmass := hg.mul_integral_mul_scal_le (L := ε * (b + 1) * (2 * a) / r ^ 2) hNδ
    (fun s hs => hs.2.trans ht₁) hφ hφc fun s hs => by
      refine (hL s hs.1 (hs.2.trans ht₁) ε hε fun w hw => hε0 s hs.2 w hw).trans ?_
      gcongr
  have hpos : 0 ≤ ∫ x, φ x ∂(Riemannian.volumeMeasure (g t₁)) :=
    integral_nonneg fun x => (hφ01 x).1
  -- the comparison
  have hq : t₁ - -(N * r ^ 2) = (N - δ) * r ^ 2 := by simp only [t₁]; ring
  rw [hq] at hmass
  have h1 : (N - δ) * r ^ 2 * (5 * T / 8) ≤
      C * 2 * r ^ 2 + ε * (b + 1) * (2 * a) / r ^ 2 * ((N - δ) * r ^ 2) ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ (N - δ) * r ^ 2 by
      exact mul_nonneg (by linarith) (sq_nonneg r))
    linarith
  exact false_of_mass_le (k := (b + 1) * (2 * a)) hr hδ hδ1 hε.le (by positivity) hC hT hNe hεm
    (by rwa [← mul_assoc])

end Riemannian.KappaSolutions

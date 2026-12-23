/-
A surface flow with quadratic decay and positive area ratio has finite total curvature.
-/
import Canon.Lemmas.Riemannian.Cutoff.Gradient
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Conformal
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.CurvatureMass

/-!
# Finite total curvature

For a cutoff `φ` of the ball of radius `r` at time `0` the mass `m = ∫ φ R` changes at most by
`O(r⁻²)` in unit time while `R = O(r⁻²)` near the sphere of radius `r`, and the area `∫ φ` grows
backwards at the rate `m`.  If the area of the ball at time `-r²` is `O(r²)`, this bounds `m`
independently of `r`.

* `Riemannian.volumeMeasure_le_mul_of_inner_le`: volumes under `h ≤ C g` on an open set.
* `Riemannian.exists_cutoff_flux_le`: cutoffs with a bound for `∫ ⟨dφ, du⟩` by the values of `u`
  on an annulus.
* `Riemannian.KappaSolutions.integrable_scal_of_area_le`: finite total curvature.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Filter MeasureTheory Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A function constant near a point has no gradient there. -/
theorem Global.gradInner_eq_zero_of_eventuallyEq_const
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {f : M → ℝ} {x : M} {c : ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ => c) (h : M → ℝ) : Global.gradInner g f h x = 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hl : e.symm (Global.chartPt x) = x := e.left_inv (mem_chart_source _ x)
  have hev : ∀ᶠ z in 𝓝 (e.symm (Global.chartPt x)), f z = c := by
    rw [hl]
    exact hf
  have h0 : f ∘ e.symm =ᶠ[𝓝 (Global.chartPt x)] fun _ => c :=
    (e.symm.continuousAt (Global.chartPt_mem x)).eventually hev
  rw [Global.gradInner, Coord.gradInner]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Coord.pd_congr h0, Coord.pd_const, zero_mul, mul_zero]

/-- Where `h ≤ C g` on an open set, compact subsets have at most `C ^ (n / 2)` times the volume. -/
theorem volumeMeasure_le_mul_of_inner_le
    {g h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x ∈ U, ∀ v : TangentSpace (𝓡 n) x, h.inner x v v ≤ C * g.inner x v v) :
    Riemannian.volumeMeasure h K ≤
      ENNReal.ofReal (√C) ^ n * Riemannian.volumeMeasure g K := by
  have := volumeMeasure_image_le (g := g) (h := h) (Φ := OpenPartialHomeomorph.ofSet U hU)
    contMDiffOn_id (Real.sqrt_nonneg C) (fun x hx v => by
      rw [Real.sq_sqrt hC, Global.comapForm_apply]
      show h.inner x (mfderiv (𝓡 n) (𝓡 n) id x v) (mfderiv (𝓡 n) (𝓡 n) id x v) ≤ _
      rw [mfderiv_id]
      exact hle x hx v) hK hKU
  simpa using this

/-- **Cutoffs of annuli.** On a complete manifold there is, for each radius, a cutoff `φ` of the
ball about `p` such that for every metric `h` at least `g` and every `u ≥ 0` with `Δu ≥ -u²` the
flux `∫ ⟨dφ, du⟩` is bounded by the bound of `u` on the annulus between `r / 4` and `2 r`. -/
theorem exists_cutoff_flux_le [ProperSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (p : M) {r : ℝ} (hr : 0 < r) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ x, dist p x < r / 2 → φ x = 1) ∧ tsupport φ ⊆ Metric.closedBall p r ∧
      ∀ (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x)),
        (∀ (x : M) (v : TangentSpace (𝓡 n) x), g.inner x v v ≤ h.inner x v v) →
        ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 ≤ u x) →
        (∀ x, -u x ^ 2 ≤ Global.lap h u x) → ∀ B > 0,
        (∀ x, r / 4 ≤ dist p x → dist p x ≤ 2 * r → u x ≤ B) →
        |∫ x, Global.gradInner h φ u x ∂(Riemannian.volumeMeasure h)| ≤
          B * (3 * (3 * cutoffConst / r) ^ 2 + B) *
            (Riemannian.volumeMeasure h).real {x | r / 4 ≤ dist p x ∧ dist p x ≤ 2 * r} := by
  have hball : ∀ s, ball g p s = Metric.ball p s := ball_eq_metricBall hd p
  have hcl : ∀ s, IsCompact (closure (ball g p s)) := fun s => by
    rw [hball]
    exact (isCompact_closedBall p s).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨φ, hφ, hφ01, hφ1, hφs, hφd⟩ := exists_contMDiff_cutoff_ball g p hr (hcl r)
  obtain ⟨ψ₂, hψ₂, hψ₂01, hψ₂1, hψ₂s, hψ₂d⟩ :=
    exists_contMDiff_cutoff_ball g p (show 0 < 2 * r by linarith) (hcl _)
  obtain ⟨ψ₁, hψ₁, hψ₁01, hψ₁1, hψ₁s, hψ₁d⟩ :=
    exists_contMDiff_cutoff_ball g p (half_pos hr) (hcl _)
  rw [hball] at hφs hψ₂s hψ₁s
  simp only [hball, Metric.mem_ball, dist_comm _ p] at hφ1 hψ₂1 hψ₁1
  refine ⟨φ, hφ, hφ01, hφ1, hφs.trans Metric.ball_subset_closedBall,
    fun h hgh u hu hu0 hlap B hB huB => ?_⟩
  set K := {x : M | r / 4 ≤ dist p x ∧ dist p x ≤ 2 * r}
  have hK : IsCompact K := (isCompact_closedBall p (2 * r)).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
      (isClosed_le (continuous_const.dist continuous_id) continuous_const))
    fun x hx => by rw [Metric.mem_closedBall, dist_comm]; exact hx.2
  set ψ : M → ℝ := fun x => ψ₂ x * (1 - ψ₁ x)
  have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ := hψ₂.mul (contMDiff_const.sub hψ₁)
  have hψK : tsupport ψ ⊆ K := fun x hx => by
    have h1 : x ∈ tsupport ψ₂ := tsupport_mul_subset_left (g := fun x => 1 - ψ₁ x) hx
    refine ⟨?_, by have := Metric.mem_ball.1 (hψ₂s h1); rw [dist_comm]; exact this.le⟩
    by_contra hlt
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [(isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds
      (not_le.1 hlt)] with z hz
    simp [ψ, hψ₁1 z (by linarith [show dist p z < r / 4 from hz])]
  have hφK : ∀ x ∉ K, ∀ f : M → ℝ, Global.gradInner h φ f x = 0 := fun x hx f => by
    by_cases hx1 : x ∈ tsupport φ
    · have hlt : dist p x < r / 4 := by
        by_contra hge
        exact hx ⟨not_lt.1 hge, by
          have := Metric.mem_ball.1 (hφs hx1)
          rw [dist_comm]
          linarith⟩
      exact Global.gradInner_eq_zero_of_eventuallyEq_const h (c := 1) (by
        filter_upwards [(isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds
          hlt] with z hz using hφ1 z (by linarith [show dist p z < r / 4 from hz])) f
    · exact Global.gradInner_eq_zero_of_notMem_tsupport h f hx1
  have hψ1 : ∀ x, Global.gradInner h φ φ x = 0 ∨ ψ x = 1 := fun x => by
    by_cases hx1 : x ∈ tsupport φ
    · by_cases hx2 : dist p x < r / 2
      · exact Or.inl (Global.gradInner_eq_zero_of_eventuallyEq_const h (c := 1) (by
          filter_upwards [(isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds
            hx2] with z hz using hφ1 z hz) φ)
      · refine Or.inr ?_
        have h1 := Metric.mem_ball.1 (hφs hx1)
        have h2 : ψ₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx2 (by
          have := Metric.mem_ball.1 (hψ₁s h')
          rwa [dist_comm])
        have h3 : ψ₂ x = 1 := hψ₂1 x (by rw [dist_comm]; linarith)
        simp [ψ, h2, h3]
    · exact Or.inl (Global.gradInner_eq_zero_of_notMem_tsupport h φ hx1)
  have hψle : ∀ x, |ψ x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_nonneg (hψ₂01 x).1, abs_of_nonneg (by linarith [(hψ₁01 x).2])]
    exact mul_le_one₀ (hψ₂01 x).2 (by linarith [(hψ₁01 x).2]) (by linarith [(hψ₁01 x).1])
  have hc0 := cutoffConst_pos
  have hgrad : ∀ {f : M → ℝ}, (∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      ∀ v : EuclideanSpace ℝ (Fin n),
        |fderiv ℝ (f ∘ e.symm) y v| ≤ 3 * cutoffConst / r * √(chartMetric g.inner e y v v)) →
      ∀ x, Global.gradInner h f f x ≤ (3 * cutoffConst / r) ^ 2 := fun hf x =>
    Coord.gradInner_self_le_sq_of_abs_fderiv_le
      (isMetricOn_chartMetric h (chart_mem_atlas _ x)) (mem_chart_target _ x) fun v =>
      (hf _ (chart_mem_atlas _ x) _ (mem_chart_target _ x) v).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgh _ _)) (by positivity))
  refine Global.abs_integral_gradInner_le h hφ hψ hu hu0 hlap hK hφK hψK hB
    (fun x hx => huB x hx.1 hx.2) hψ1 hψle (hgrad fun e he y hy v => ?_)
    (hgrad fun e he y hy v => ?_)
  · refine (hφd e he y hy v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    gcongr
    linarith
  · have d2 : DifferentiableAt ℝ (ψ₂ ∘ e.symm) y :=
      (contDiffAt_comp_chart_symm he hy (hψ₂ _)).differentiableAt (by simp)
    have d1 : DifferentiableAt ℝ (ψ₁ ∘ e.symm) y :=
      (contDiffAt_comp_chart_symm he hy (hψ₁ _)).differentiableAt (by simp)
    rw [show ψ ∘ e.symm = fun z => (ψ₂ ∘ e.symm) z * (1 - (ψ₁ ∘ e.symm) z) from rfl,
      fderiv_fun_mul d2 (d1.const_sub 1), fderiv_const_sub]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul,
      Function.comp_apply]
    set S := √(chartMetric g.inner e y v v)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hψ₂01 _).1,
      abs_of_nonneg (sub_nonneg.2 (hψ₁01 _).2)]
    have e1 := (mul_le_of_le_one_left (abs_nonneg _) (hψ₂01 (e.symm y)).2).trans (hψ₁d e he y hy v)
    have e2 := (mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self 1 (hψ₁01 (e.symm y)).1)).trans (hψ₂d e he y hy v)
    refine (add_le_add e1 e2).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hS
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hr]
    nlinarith [mul_pos hc0 (mul_pos hr hr)]

/-- A nonnegative continuous function with bounded integrals over the balls about a point is
integrable. -/
theorem _root_.MeasureTheory.integrable_of_forall_ball_integral_le {X : Type*} [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Continuous f) {p : X}
    {C : ℝ} (h : ∀ k : ℕ, ∫ x in Metric.ball p (k + 1), f x ∂μ ≤ C) : Integrable f μ := by
  have hcov : AECover μ atTop fun k : ℕ => Metric.ball p ((k : ℝ) + 1) :=
    { ae_eventually_mem := ae_of_all _ fun x => by
        obtain ⟨k, hk⟩ := exists_nat_gt (dist x p)
        exact eventually_atTop.2 ⟨k, fun j hj => Metric.mem_ball.2
          (by linarith [(Nat.cast_le (α := ℝ)).2 hj])⟩
      measurableSet := fun _ => Metric.isOpen_ball.measurableSet }
  refine hcov.integrable_of_integral_bounded_of_nonneg_ae C (fun k => ?_) (ae_of_all _ hf0)
    (Eventually.of_forall h)
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall p _)).mono_set
    Metric.ball_subset_closedBall

namespace KappaSolutions

variable {S : Type*} [MetricSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [MeasurableSpace S] [BorelSpace S]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : S => TangentSpace (𝓡 2) x)}

/-- Near the sphere of radius `r` the slices up to the time `-τ` are at most `exp (B τ)` times the
last one if `R ≤ B` there, so the area of the annulus is as well. -/
theorem volumeMeasure_annulus_le [ProperSpace S] {p : S} {r a Λ t : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (hle : ∀ x, r / 8 < dist p x → dist p x < 3 * r → ∀ v : TangentSpace (𝓡 2) x,
      (g t).inner x v v ≤ Λ * (g 0).inner x v v)
    (ha : Riemannian.volumeMeasure (g 0) (Metric.closedBall p (2 * r)) ≤
      ENNReal.ofReal (a * r ^ 2)) (ha0 : 0 ≤ a) :
    (Riemannian.volumeMeasure (g t)).real {x | r / 4 ≤ dist p x ∧ dist p x ≤ 2 * r} ≤
      Λ * a * r ^ 2 := by
  have hc : Continuous fun x : S => dist p x := continuous_const.dist continuous_id
  have hK : IsCompact {x : S | r / 4 ≤ dist p x ∧ dist p x ≤ 2 * r} :=
    (isCompact_closedBall p (2 * r)).of_isClosed_subset
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
      fun x hx => by rw [Metric.mem_closedBall, dist_comm]; exact hx.2
  have h1 := volumeMeasure_le_mul_of_inner_le (g := g 0) (h := g t)
    (U := {x : S | r / 8 < dist p x ∧ dist p x < 3 * r})
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)) hK
    (fun x hx => ⟨lt_of_lt_of_le (by linarith) hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩) hΛ
    fun x hx v => hle x hx.1 hx.2 v
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hΛ] at h1
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_)
  rw [mul_assoc, ENNReal.ofReal_mul hΛ]
  exact mul_le_mul' le_rfl ((measure_mono fun x hx => by
    rw [Metric.mem_closedBall, dist_comm]; exact hx.2).trans ha)

/-- **Finite total curvature.** An ancient surface flow with `R ≥ 0` growing in time and
`R d² ≤ A` at time `0`, whose balls have area `O(r²)` at time `-r²`, has finite total curvature at
time `0`. -/
theorem integrable_scal_of_area_le [ProperSpace S] (hg : IsRicciFlowOn g (Iic 0))
    (hd : letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : S, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z)
    (hlap : ∀ t ≤ 0, ∀ z, -Global.scal (g t) z ^ 2 ≤ Global.lap (g t) (Global.scal (g t)) z)
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z)
    (hinner : ∀ t ≤ 0, ∀ (z : S) (v : TangentSpace (𝓡 2) z),
      (g 0).inner z v v ≤ (g t).inner z v v)
    {p : S} {A a C : ℝ} (hA : ∀ z, Global.scal (g 0) z * dist p z ^ 2 ≤ A) (ha0 : 0 ≤ a)
    (hC : 0 ≤ C)
    (ha : ∀ r, 1 ≤ r → Riemannian.volumeMeasure (g 0) (Metric.closedBall p (2 * r)) ≤
      ENNReal.ofReal (a * r ^ 2))
    (hI : ∀ t ≤ 0, ∀ r > 0, ∀ L : ℝ, 1 ≤ L →
      (∀ w, r / 2 ≤ dist p w → dist p w ≤ 2 * r → ∀ v : TangentSpace (𝓡 2) w,
        (g t).inner w v v ≤ L * (g 0).inner w v v) →
      Riemannian.volumeMeasure (g t) (Metric.closedBall p r) ≤ ENNReal.ofReal (C * L * r ^ 2)) :
    Integrable (Global.scal (g 0)) (Riemannian.volumeMeasure (g 0)) := by
  have hA0 : 0 ≤ A := (mul_nonneg (hR 0 le_rfl p) (sq_nonneg _)).trans (hA p)
  set B := 64 * A + 1
  set Λ := Real.exp B
  set c := B * (3 * (3 * cutoffConst) ^ 2 + B) * (Λ * a)
  set μ := Riemannian.volumeMeasure (g 0)
  have hBpos : 0 < B := by positivity
  have hΛ1 : 1 ≤ Λ := Real.one_le_exp hBpos.le
  -- the mass in the half ball
  have key : ∀ r, 1 ≤ r → ∫ x in Metric.ball p (r / 2), Global.scal (g 0) x ∂μ ≤
      C * Λ + c / 2 := fun r hr1 => by
    have hr : 0 < r := one_pos.trans_le hr1
    obtain ⟨φ, hφ, hφ01, hφ1, hφs, hflux⟩ := exists_cutoff_flux_le (g 0) hd p hr
    have hφc : HasCompactSupport φ := (isCompact_closedBall p r).of_isClosed_subset
      (isClosed_tsupport φ) hφs
    have hann : ∀ w, r / 8 ≤ dist p w → Global.scal (g 0) w ≤ B / r ^ 2 := fun w hw => by
      have hw0 : 0 < dist p w := lt_of_lt_of_le (by positivity) hw
      rw [le_div_iff₀ (by positivity)]
      calc Global.scal (g 0) w * r ^ 2 ≤ Global.scal (g 0) w * (64 * dist p w ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (hR 0 le_rfl w)
        _ ≤ 64 * A := by linarith [hA w]
        _ ≤ B := by simp only [B]; linarith
    have hΛle : ∀ t, -r ^ 2 ≤ t → t ≤ 0 → ∀ w, r / 8 ≤ dist p w →
        ∀ v : TangentSpace (𝓡 2) w, (g t).inner w v v ≤ Λ * (g 0).inner w v v :=
      fun t ht0 ht w hw v => by
        refine (hg.inner_le_exp_scal_mul ht Icc_subset_Iic_self (fun u hu =>
          (hmono u 0 hu.2 le_rfl w).trans (hann w hw)) v).trans ?_
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
          (Global.inner_apply_self_nonneg (h := g 0) w v)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hBpos.le
    have hL : ∀ s ∈ Icc (-r ^ 2) 0, |∫ x, Global.gradInner (g s) φ (Global.scal (g s)) x
        ∂(Riemannian.volumeMeasure (g s))| ≤ c / r ^ 2 := fun s hs => by
      refine (hflux (g s) (hinner s hs.2) _ (Global.contMDiff_scal (g s)) (hR s hs.2)
        (hlap s hs.2) (B / r ^ 2) (by positivity) fun x hx _ =>
          (hmono s 0 hs.2 le_rfl x).trans (hann x (by linarith))).trans ?_
      have hv := volumeMeasure_annulus_le (g := g) (t := s) (Λ := Λ) hr (by positivity)
        (fun x hx _ v => hΛle s hs.1 hs.2 x hx.le v) (ha r hr1) ha0
      refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
      simp only [c]
      field_simp
    have hmass := hg.mul_integral_mul_scal_le (neg_nonpos.2 (sq_nonneg r)) Icc_subset_Iic_self
      hφ hφc hL
    have harea : ∫ x, φ x ∂(Riemannian.volumeMeasure (g (-r ^ 2))) ≤ C * Λ * r ^ 2 := by
      set ν := Riemannian.volumeMeasure (g (-r ^ 2))
      have hfin : ν (Metric.closedBall p r) < ⊤ :=
        volumeMeasure_compact_lt_top _ (isCompact_closedBall p r)
      have h1 := hI _ (neg_nonpos.2 (sq_nonneg r)) r hr Λ hΛ1 fun w hw _ v =>
        hΛle _ le_rfl (neg_nonpos.2 (sq_nonneg r)) w (by linarith) v
      calc ∫ x, φ x ∂ν = ∫ x in Metric.closedBall p r, φ x ∂ν :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
              image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)).symm
        _ ≤ ∫ _ in Metric.closedBall p r, (1 : ℝ) ∂ν := setIntegral_mono_on
            (Global.integrable_of_hasCompactSupport _ hφ.continuous hφc).integrableOn
            (integrableOn_const hfin.ne) Metric.isClosed_closedBall.measurableSet
            fun x _ => (hφ01 x).2
        _ = ν.real (Metric.closedBall p r) := by simp
        _ ≤ C * Λ * r ^ 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have hpos : 0 ≤ ∫ x, φ x ∂μ := integral_nonneg fun x => (hφ01 x).1
    have hsmall : ∫ x in Metric.ball p (r / 2), Global.scal (g 0) x ∂μ ≤
        ∫ x, φ x * Global.scal (g 0) x ∂μ := by
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (g := fun x => φ x *
        Global.scal (g 0) x) fun x hx => by
          show _ = φ x * _
          rw [hφ1 x (by rw [dist_comm]; exact hx), one_mul]]
      exact setIntegral_le_integral (Global.integrable_of_hasCompactSupport _
        (hφ.continuous.mul (Global.contMDiff_scal (g 0)).continuous) hφc.mul_right)
        (ae_of_all _ fun x => mul_nonneg (hφ01 x).1 (hR 0 le_rfl x))
    refine hsmall.trans (le_of_mul_le_mul_left ?_ (pow_pos hr 2))
    simp only [sub_neg_eq_add, zero_add] at hmass
    have e : c / r ^ 2 * (r ^ 2) ^ 2 / 2 = r ^ 2 * (c / 2) := by field_simp
    linarith
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun _ hK => volumeMeasure_compact_lt_top (g 0) hK⟩
  refine integrable_of_forall_ball_integral_le (hR 0 le_rfl) (Global.contMDiff_scal _).continuous
    (p := p) (C := C * Λ + c / 2) fun k => ?_
  have := key (2 * (k + 1)) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at this

end KappaSolutions

end Riemannian

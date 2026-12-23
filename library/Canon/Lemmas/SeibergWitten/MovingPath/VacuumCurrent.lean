/-
The curvature of solutions for large moving fields, and that of the vacua of the limit field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumDifference
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumPath
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord

/-!
# The curvatures of solutions and of vacua

Solutions for large moving fields have vortices, and the two-forms of their zeros tend to a current.
Off the zeros of the limit field, their curvatures tend to that of the vacua of the limit field, up
to this current and the derivative of the motion of the limit field.

## Main results

* `SeibergWitten.MovingPath.continuousAt_of_isVacuumData`
* `SeibergWitten.MovingPath.IsLargeSequence.tendsto_integral_sub_vacuum`
* `SeibergWitten.MovingPath.IsLargeSequence.eventually_abs_integral_sub_vacuum_le`: a bound.
-/

open EmbeddedContact Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- The length of a field is smooth near the support of a form that vanishes near the zeros. -/
private theorem exists_smooth_length {F₀ X : ℝ → Y → Fin 3 → ℝ}
    (hF : IsSmoothFunctionFamily F₀) (hX0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    ∃ l₀ : ℝ → Y → ℝ, IsSmoothFunctionFamily l₀ ∧ (∀ t y, 0 < l₀ t y) ∧
      ∀ p ∈ PathForm.closedSupport (X, 0),
        ∀ᶠ q in 𝓝 p, l₀ q.1 q.2 = √(F₀ q.1 q.2 ⬝ᵥ F₀ q.1 q.2) := by
  obtain ⟨c, hc, hX0⟩ := hX0
  obtain ⟨g, hg, hg0, hg1⟩ := exists_length (Real.sqrt_pos.2 (half_pos hc))
  rw [Real.sq_sqrt (half_pos hc).le] at hg1
  have h1 := hF.continuous.dotProduct hF.continuous
  refine ⟨fun t y => g (F₀ t y), hg.contMDiff.comp hF, fun t y => hg0 _, fun p hp => ?_⟩
  have h2 : c ≤ F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 := by
    by_contra! e1
    exact notMem_tsupport_iff_eventuallyEq.2 ((h1.continuousAt.eventually_lt_const e1).mono
      fun q hq => by simp [hX0 _ _ hq]) hp
  exact (h1.continuousAt.eventually_const_lt ((half_lt_self hc).trans_le h2)).mono
    fun q hq => hg1 _ hq.le

omit [CompactSpace Y] [T2Space Y] in
/-- The motion of a field is smooth. -/
private theorem isSmoothFunctionFamily_motion {w : ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily w) {l₀ : ℝ → Y → ℝ} (hl₀ : IsSmoothFunctionFamily l₀)
    (hl₀' : ∀ t y, 0 < l₀ t y) : IsSmoothFunctionFamily (motion l₀ w) :=
  (hl₀.inv₀ fun p => (hl₀' p.1 p.2).ne').smul hw.deriv

omit [CompactSpace Y] [T2Space Y] in
/-- The exterior derivative on the slices vanishes off the support. -/
theorem frameCurl_path_eq_zero {a : ℝ → Y → Fin 3 → ℝ} {K : Set (ℝ × Y)} (hK : IsClosed K)
    (h : ∀ p ∉ K, a p.1 p.2 = 0) {p : ℝ × Y} (hp : p ∉ K) (k : Fin 3) :
    frameCurl he (fun i y => a p.1 y i) k p.2 = 0 := by
  have h1 : ∀ᶠ y in 𝓝 p.2, a p.1 y = 0 :=
    ((Continuous.prodMk_right p.1).continuousAt.eventually (hK.isOpen_compl.mem_nhds hp)).mono
      fun y hy => h _ hy
  rw [frameCurl_congr he (μ' := fun _ _ => 0) fun i => h1.mono fun y hy => congrFun hy i]
  simp [frameCurl, frameDeriv_fun_const]

/-- The exterior derivative on the slices is symmetric. -/
private theorem integral_dotProduct_frameCurl_comm [MeasurableSpace Y] [BorelSpace Y]
    {a b : ℝ → Y → Fin 3 → ℝ} {K : Set (ℝ × Y)} (hK : IsCompact K)
    (ha : IsSmoothFunctionFamily a) (hb : IsSmoothFunctionFamily b) (h0 : ∀ p ∉ K, a p.1 p.2 = 0) :
    ∫ p : ℝ × Y, a p.1 p.2 ⬝ᵥ (fun k => frameCurl he (fun i y => b p.1 y i) k p.2)
        ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, (fun k => frameCurl he (fun i y => a p.1 y i) k p.2) ⬝ᵥ b p.1 p.2
        ∂(volume.prod (frameVolume e)) := by
  have h1 {a : ℝ → Y → Fin 3 → ℝ} (ha : IsSmoothFunctionFamily a) :=
    (isFrameFamily_const he).frameCurl (he := fun _ => he) ha
  obtain ⟨s, t, -, -, hI⟩ := exists_integral_eq (he := he) hK
  rw [(hI _ (ha.continuous.dotProduct (h1 hb).continuous) fun p hp =>
    by simp [h0 p hp]).2, (hI _ ((h1 ha).continuous.dotProduct
      hb.continuous) fun p hp => by
        simp [dotProduct, frameCurl_path_eq_zero (he := he) hK.isClosed h0 hp]).2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine (FrameHodge.integral_sum_mul_frameCurl_comm he (ha.contMDiff t) (hb.contMDiff t)).trans
    (integral_congr_ae (.of_forall fun y => ?_))
  exact dotProduct_comm _ _

/-- **The curvature of vacua** is continuous off the zeros of the fields. -/
theorem continuousAt_of_isVacuumData {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {v A : V → Y → Fin 3 → ℝ} {B : V → Y → Fin 3 → Fin 3 → ℝ}
    (hv : IsSmoothFunctionFamily v)
    (hdiv : ∀ w y, FrameHodge.codifferential he (fun k y => v w y k) y = 0)
    (hA : ∀ w, IsVacuumData he u (v w) (A w) (B w)) {p : V × Y} (hp : v p.1 p.2 ≠ 0) :
    ContinuousAt (fun p : V × Y => A p.1 p.2) p := by
  obtain ⟨A', B', h1, h2⟩ := exists_isVacuumData (W := V) (e := fun _ => e) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (LargeField.isSmoothFunctionFamily_const hdir)
      (fun _ => hn) hv hdiv
  refine (h2 p.1 p.2 hp).2.1.continuousAt.congr ?_
  filter_upwards [hv.continuous.continuousAt.eventually_ne hp] with q hq
  obtain ⟨x, hx⟩ := (h2 q.1 q.2 hq).1
  exact ((h1 q.1).starCurvature_eq hq hx).symm.trans ((hA q.1).starCurvature_eq hq hx)

/-- The difference of the curvatures of the vacua and of a path, without the two-form of the zeros
and the derivative of the motion `g` of the field. -/
private def vacuumGap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (A g : ℝ → Y → Fin 3 → ℝ)
    (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : Fin 3 → ℝ :=
  A p.1 p.2 - starCurvature he u (z p.1).1 p.2 - (4 * π) • (PathForm.ofForm e τ).2 p.1 p.2 +
    fun k => frameCurl he (fun i y => g p.1 y i) k p.2

variable {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) [MeasurableSpace Y] [BorelSpace Y]
  {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ atTop) {T : PathForm Y →ₗ[ℝ] ℝ} (hT : TendsToCurrent e F₀ U τ T)
  (hdiv : ∀ t y, FrameHodge.codifferential he (fun k y => F₀ t y k) y = 0)
  {A : ℝ → Y → Fin 3 → ℝ} {B : ℝ → Y → Fin 3 → Fin 3 → ℝ}
  (hA : ∀ t, IsVacuumData he u (F₀ t) (A t) (B t))

omit [MeasurableSpace Y] [BorelSpace Y] in
include hdir hn hdiv hA in
/-- The curvature of the vacua is continuous off the zeros of the field. -/
private theorem continuous_dotProduct_vacuum (hF : IsSmoothFunctionFamily F₀)
    {X : ℝ → Y → Fin 3 → ℝ} (hX : IsSmoothFunctionFamily X) {c : ℝ} (hc : 0 < c)
    (hX0 : ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    Continuous fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ A p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 < c
  · have h3 : ∀ᶠ q : ℝ × Y in 𝓝 p, F₀ q.1 q.2 ⬝ᵥ F₀ q.1 q.2 < c :=
      (hF.continuous.dotProduct hF.continuous).continuousAt.eventually_lt_const hp
    exact (continuousAt_const (y := (0 : ℝ))).congr (h3.mono fun q hq => by simp [hX0 _ _ hq])
  · exact (continuous_fst.dotProduct continuous_snd).continuousAt.comp
      (hX.continuous.continuousAt.prodMk (continuousAt_of_isVacuumData hdir hn hF hdiv hA
        fun h0 => hp (by rw [h0, dotProduct_zero]; exact hc)))

include hdir hn h hτ hdiv hA

/-- Near points where the limit field is not zero, the curvatures differ as the two-forms do. -/
private theorem exists_tendsto_vacuumGap {l₀ : ℝ → Y → ℝ} (hl₀ : IsSmoothFunctionFamily l₀)
    (hl₀' : ∀ t y, 0 < l₀ t y) {x : ℝ × Y}
    (hx : ∀ᶠ p in 𝓝 x, l₀ p.1 p.2 = √(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2)) :
    ∃ W ∈ 𝓝 x, ∀ θ : PathForm Y, θ.IsTest → θ.closedSupport ⊆ W →
      Tendsto (fun n => ∫ p : ℝ × Y, θ.1 p.1 p.2 ⬝ᵥ
        vacuumGap he u A (motion l₀ F₀) (τ n) (z n) p ∂(volume.prod (frameVolume e)))
          atTop (𝓝 0) := by
  obtain ⟨z', f, O, hO, hOc, hf, hz', hnear⟩ :=
    exists_vacuumPath hdir hn h.smooth_limit hdiv hl₀ hl₀' hx
  have hg := isSmoothFunctionFamily_motion h.smooth_limit hl₀ hl₀'
  obtain ⟨D, κ, K, E, V, Φ, hV, hV2, hΦ, hΦx, hΦO, hb⟩ := exists_charts hdir hn
    (z := fun _ => z) (fun _ => h) (hz' x (mem_of_mem_nhds hO)).1 hO
  obtain ⟨S, hS, hnear⟩ := hnear D K
  obtain ⟨p₀, hp₀, -⟩ := mem_of_mem_nhds hΦx
  obtain ⟨C, hC, hdiff⟩ :=
    exists_abs_integral_windingForm_add_curvature_le (he := he) hdir hn D κ K E S
  let T := boxOneForm he f (motion l₀ F₀) Φ
  have hT : ContDiffOn ℝ ∞ T V :=
    ((contDiffOn_comp_box hf hΦ.contMDiffOn).smul
      (contDiffOn_boxComponent he hV hΦ.contMDiffOn none)).add (ContDiffOn.sum fun k _ =>
        (contDiffOn_comp_box (isSmoothFunctionFamily_apply hg k) hΦ.contMDiffOn).smul
          (contDiffOn_boxComponent he hV hΦ.contMDiffOn (some k)))
  refine ⟨Φ '' V, hΦx, fun θ hθ hs => ?_⟩
  obtain ⟨h', hh, hint⟩ := exists_integral_coordinates he hΦ hV hθ hs
  have hM i : ∃ M, ∀ p, ‖h' i p‖ + ‖fderiv ℝ (h' i) p‖ + ‖fderiv ℝ (fderiv ℝ (h' i)) p‖ ≤ M := by
    obtain ⟨h3, h4, -⟩ := hh i
    have h5 := h3.fderiv_right (m := ∞) (by simp)
    obtain ⟨M₀, hM₀⟩ := h3.continuous.bounded_above_of_compact_support h4
    obtain ⟨M₁, hM₁⟩ := h5.continuous.bounded_above_of_compact_support (h4.fderiv ℝ)
    obtain ⟨M₂, hM₂⟩ := (h5.continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((h4.fderiv ℝ).fderiv ℝ)
    exact ⟨M₀ + M₁ + M₂, fun p => by linarith [hM₀ p, hM₁ p, hM₂ p]⟩
  choose M hM using hM
  have hM0 i : 0 ≤ M i := le_trans (by positivity) (hM i 0)
  obtain ⟨P, hP⟩ := exists_pairing (E := ℂ × ℂ)
  set c := ∑ i : Fin 3 × Fin 4 × Fin 4, C * ‖boxBasis i.2.1‖ * ‖boxBasis i.2.2‖ * M i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hM0 i)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, (S + 1) * δ ≤ 1 / 4 ∧ c * ((S + 1) * δ) < ε / 2 := by
    refine ⟨min (1 / 4) (ε / (2 * (c + 1))) / (S + 1), by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    refine ⟨min_le_left _ _, (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans_lt ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hb, h.eventually_norm_sub_le hOc hδ,
    h.tendsto_strength.eventually_ge_atTop 1,
    ((tendsto_const_nhds (x := c)).div_atTop h.tendsto_strength).eventually
      (gt_mem_nhds (half_pos hε))] with n ⟨l, v, J, q, hFn, hJ, hq, hq1, hz, hm⟩ hFδ hr hrε
  let Z := scaledPath (r n) (z n)
  have hr0 : 0 < r n := one_pos.trans_le hr
  set δ' := (S + 1) * δ
  have H p (hp : p ∈ V) : IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ (r n) Z (Φ p).1 (Φ p).2 ∧
      IsNearVacuumAt he u l v S δ' z' (Φ p).1 (Φ p).2 ∧
        ∀ x, |2 * diracPhase he u l v z' Φ x p - T p x| ≤ S * δ' * ‖x‖ := by
    have e1 : Φ p ∈ O := hΦO (mem_image_of_mem Φ hp)
    obtain ⟨e2, e3⟩ := hnear l v (Φ p) e1 (hz p hp).1
    have e4 := hFδ (Φ p) e1
    simp only [hFn] at e4
    have e5 := norm_nonneg (l (Φ p).1 (Φ p).2 • v (Φ p).1 (Φ p).2 - F₀ (Φ p).1 (Φ p).2)
    have e6 := mul_le_mul_of_nonneg_left e4 hS
    refine ⟨(hz p hp).1, (hz p hp).2 0, e2.mono le_rfl (by linarith), fun x =>
      (e3 Φ p rfl (by simpa using hJ.norm_iteratedFDeriv_le p hp 0 (by simp)) x).trans ?_⟩
    gcongr
    linarith [mul_nonneg hS hδ.le]
  have hZ : IsSmoothFamily Z := (H p₀ hp₀).2.1.smooth
  have hZ' : IsSmoothFamily z' := (H p₀ hp₀).2.2.1.smooth
  let w z := fieldCoordinate he u l z Φ q
  let L (z : ℝ → MonopoleFloer.Field Y) := lineConnection he u (fun s => (z s).1) Φ q
  have hw {z : ℝ → MonopoleFloer.Field Y} (hz1 : IsSmoothFamily z) : ContDiffOn ℝ ∞ (w z) V :=
    contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq (hz p₀ hp₀).1.smooth_length
      (fun p hp => (hz p hp).1.length_bounds.2.1) hz1
  have hL {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) : ContDiffOn ℝ ∞ (L z) V :=
    contDiffOn_lineConnection hdir hV hΦ.contMDiffOn hq hz.1
  let R (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
    (2 : ℝ) • ((2 * π) • (P (windingForm (w z') (L z') p) - P (windingForm (w Z) (L Z) p)) +
      (fderiv ℝ (L z') p - (fderiv ℝ (L z') p).flip -
        (fderiv ℝ (L Z) p - (fderiv ℝ (L Z) p).flip))) + (fderiv ℝ T p - (fderiv ℝ T p).flip)
  have hR p x y : R p x y = 2 * (2 * π * (windingForm (w z') (L z') p ![x, y] -
      windingForm (w Z) (L Z) p ![x, y]) + (connectionCurvature (L z') p x y -
        connectionCurvature (L Z) p x y)) + connectionCurvature T p x y := by
    simp [R, hP, connectionCurvature, mul_add]
  rw [dist_zero_right, hint R (vacuumGap he u A (motion l₀ F₀) (τ n) (z n)) (fun x y => ?_)
    fun p hp k => ?_]
  · refine (norm_sum_le_of_le (n := fun i : Fin 3 × Fin 4 × Fin 4 =>
      C * ‖boxBasis i.2.1‖ * ‖boxBasis i.2.2‖ * M i * (1 / r n + δ')) _ fun i _ => ?_).trans_lt ?_
    · simp only [hR]
      exact hdiff l v Z z' V Φ J q (h' i) T (M i) (r n) δ' hr (by positivity) hV hV2 hJ hq hq1 H
        (hm 0) hT (hh i).1 (hh i).2.1 (hh i).2.2 (hM i) _ _
    · rw [← Finset.sum_mul, mul_add, mul_one_div]
      linarith
  · have e1 {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
        ContinuousOn (fun p => windingForm (w z) (L z) p ![x, y]) V :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp_continuousOn
        (contDiffOn_windingForm hV (hw hz) (hL hz)).continuousOn
    have e2 {T : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hT : ContDiffOn ℝ ∞ T V) :
        ContinuousOn (fun p => connectionCurvature T p x y) V := by
      have e3 := hT.continuousOn_fderiv_of_isOpen hV (by simp)
      exact ((e3.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
        ((e3.clm_apply continuousOn_const).clm_apply continuousOn_const)
    simp only [hR]
    exact (continuousOn_const.mul ((continuousOn_const.mul ((e1 hZ').sub (e1 hZ))).add
      ((e2 (hL hZ')).sub (e2 (hL hZ))))).add (e2 hT)
  · have e1 : IsZeroForm he u (fun t y => l t y • v t y) Z (τ n) := hFn ▸ (hτ n).scaledPath hr0
    have e2 := e1.windingForm_boxFrame hΦ hV hq hq1 (fun p hp => (hz p hp).1) hp k
    have e3 := starCurvature_sub_eq (a := fun t => (z' t).1) (a' := fun t => (Z t).1) hdir hn hΦ hV
      hq (fun p hp => (hq1 p hp).1) hp hZ'.1 hZ.1 k
    have e4 := connectionCurvature_boxOneForm (he := he) hf hg hV hΦ.contMDiffOn hp
      (hΦ.injective_boxDeriv p hp) k
    have e5 : windingForm (w z') (L z') p = 0 := by
      refine windingForm_eq_zero hV (hw hZ') (hL hZ') hp ?_
      have e6 := (abs_le.1 ((H p hp).2.2.1.abs_sub_le.trans hδ1)).2
      rw [norm_fieldCoordinate hn (hz p hp).1.eventually_dotProduct_self.self_of_nhds (hq1 p hp).1
        (hq1 p hp).2, div_pow, Real.sq_sqrt (hz p hp).1.length_bounds.2.1.le]
      linarith
    obtain ⟨e6, e7⟩ := hz' (Φ p) (hΦO (mem_image_of_mem Φ hp))
    have e8 := congrFun ((hA (Φ p).1).starCurvature_eq e6 e7) k
    rw [hR, e5]
    simp only [vacuumGap, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← e2, ← e8]
    refine (congrArg₂ (· - _ + ·) e3 e4.symm).trans ?_
    simp only [w, L, T]
    simp
    ring

/-- The integrals of the differences. -/
private theorem eventually_integrable_vacuumGap {g : ℝ → Y → Fin 3 → ℝ}
    (hg : IsSmoothFunctionFamily g) {X : ℝ → Y → Fin 3 → ℝ} (hX : PathForm.IsTest (X, 0))
    (h0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    ∀ᶠ n in atTop, Integrable (fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ vacuumGap he u A g (τ n) (z n) p)
        (volume.prod (frameVolume e)) ∧
      ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ vacuumGap he u A g (τ n) (z n) p ∂(volume.prod (frameVolume e)) =
        (∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (fun k => frameCurl he (fun i y => g p.1 y i) k p.2)
            ∂(volume.prod (frameVolume e))) -
          4 * π * (∫ p : ℝ × Y, PathForm.wedge (X, 0) (.ofForm e (τ n)) p.1 p.2
            ∂(volume.prod (frameVolume e))) -
          ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (starCurvature he u (z n p.1).1 p.2 - A p.1 p.2)
            ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨c, hc, h0⟩ := h0
  have h1 (a : ℝ × Y → Fin 3 → ℝ) (ha : Continuous fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ a p) :
      Integrable (fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ a p) (volume.prod (frameVolume e)) :=
    ha.integrable_of_hasCompactSupport (.intro hX.isCompact_closedSupport fun p hp => by
      have h : X p.1 p.2 = 0 := (PathForm.eq_zero_of_notMem_closedSupport hp).1
      rw [h, zero_dotProduct])
  filter_upwards [h.eventually_integrable hdir hn hτ hX ⟨c, hc, fun t y h => ⟨h0 t y h, rfl⟩⟩]
    with n h2
  have h3 := h1 (fun p k => frameCurl he (fun i y => g p.1 y i) k p.2)
    (hX.smooth_fst.continuous.dotProduct
      ((isFrameFamily_const he).frameCurl (he := fun _ => he) hg).continuous)
  have h4 := h1 (fun p => starCurvature he u (z n p.1).1 p.2 - A p.1 p.2) (by
    have e1 : Continuous fun p : ℝ × Y => starCurvature he u (z n p.1).1 p.2 :=
      continuous_pi fun k => (isSmoothFunctionFamily_starCurvature hdir
        (a := fun t => (z n t).1) (h.isFlowOn n).1.1 k).continuous
    simp only [dotProduct_sub]
    exact (hX.smooth_fst.continuous.dotProduct e1).sub
      (continuous_dotProduct_vacuum hdir hn hdiv hA h.smooth_limit hX.smooth_fst hc h0))
  have h5 (p : ℝ × Y) : X p.1 p.2 ⬝ᵥ vacuumGap he u A g (τ n) (z n) p =
      X p.1 p.2 ⬝ᵥ (fun k => frameCurl he (fun i y => g p.1 y i) k p.2) -
        4 * π * PathForm.wedge (X, 0) (.ofForm e (τ n)) p.1 p.2 -
          X p.1 p.2 ⬝ᵥ (starCurvature he u (z n p.1).1 p.2 - A p.1 p.2) := by
    simp [vacuumGap, PathForm.wedge]
    ring
  have h6 : Integrable (fun p : ℝ × Y => 4 * π *
      PathForm.wedge (X, 0) (.ofForm e (τ n)) p.1 p.2) (volume.prod (frameVolume e)) :=
    h2.const_mul _
  have h7 : Integrable (fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ
      (fun k => frameCurl he (fun i y => g p.1 y i) k p.2) -
        4 * π * PathForm.wedge (X, 0) (.ofForm e (τ n)) p.1 p.2) (volume.prod (frameVolume e)) :=
    h3.sub h6
  simp only [h5]
  exact ⟨h7.sub h4, by rw [integral_sub h7 h4, integral_sub h3 h6, integral_const_mul]⟩

variable {X : ℝ → Y → Fin 3 → ℝ} (hX : PathForm.IsTest (X, 0))
  (hX0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0)

include hU hT hX hX0

/-- **The curvatures of solutions and of the vacua** of the limit field. -/
theorem IsLargeSequence.tendsto_integral_sub_vacuum :
    Tendsto (fun n => ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (starCurvature he u (z n p.1).1 p.2 - A p.1 p.2)
        ∂(volume.prod (frameVolume e))) U
      (𝓝 ((∫ p : ℝ × Y, (fun k => frameCurl he (fun i y => X p.1 y i) k p.2) ⬝ᵥ
        ((√(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))⁻¹ • deriv (fun t => F₀ t p.2) p.1)
          ∂(volume.prod (frameVolume e))) - 4 * π * T (X, 0))) := by
  obtain ⟨l₀, hl₀, hl₀', h3⟩ := exists_smooth_length h.smooth_limit hX0
  have hg := isSmoothFunctionFamily_motion h.smooth_limit hl₀ hl₀'
  have h1 := eventually_integrable_vacuumGap hdir hn h hτ hdiv hA hg hX hX0
  obtain ⟨c, hc, hX0⟩ := hX0
  have h4 : Tendsto (fun n => ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ
      vacuumGap he u A (motion l₀ F₀) (τ n) (z n) p ∂(volume.prod (frameVolume e)))
        atTop (𝓝 0) := by
    choose! W hW hWθ using fun (p : ℝ × Y)
      (hp : ∀ᶠ q in 𝓝 p, l₀ q.1 q.2 = √(F₀ q.1 q.2 ⬝ᵥ F₀ q.1 q.2)) =>
        exists_tendsto_vacuumGap hdir hn h hτ hdiv hA hl₀ hl₀' hp
    obtain ⟨s, χ, hs, e1, hχ⟩ := hX.exists_eq_sum fun p hp => hW p (h3 p hp)
    have e2 := tendsto_finsetSum Finset.univ fun (p : s) _ => hWθ p (h3 p (hs p p.2)) _
      (hX.cutOff (hχ p).1) ((hχ p).2.trans inter_subset_right)
    rw [Finset.sum_const_zero] at e2
    refine e2.congr' ?_
    have e3 (p : s) : PathForm.cutOff (χ p) (X, 0) = ((PathForm.cutOff (χ p) (X, 0)).1, 0) := by
      ext <;> simp [PathForm.cutOff]
    have e4 p := eventually_integrable_vacuumGap hdir hn h hτ hdiv hA hg
      (e3 p ▸ hX.cutOff (hχ p).1) ⟨c, hc, fun t y h => by simp [PathForm.cutOff, hX0 t y h]⟩
    filter_upwards [eventually_all.2 e4] with n hn1
    rw [← integral_finsetSum _ fun p _ => (hn1 p).1]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have e5 : X = ∑ p, (PathForm.cutOff (χ p) (X, 0)).1 := (congrArg Prod.fst e1).trans Prod.fst_sum
    conv_rhs => rw [e5]
    simp only [Finset.sum_apply, sum_dotProduct]
  have h5 := ((hT _ hX ⟨c, hc, fun t y h => ⟨hX0 t y h, rfl⟩⟩).const_mul (4 * π)).const_sub
    (∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (fun k => frameCurl he (fun i y => motion l₀ F₀ p.1 y i) k p.2)
      ∂(volume.prod (frameVolume e)))
  have h6 := h5.sub (h4.mono_left hU)
  rw [sub_zero, integral_dotProduct_frameCurl_comm hX.isCompact_closedSupport hX.smooth_fst hg
    fun p hp => (PathForm.eq_zero_of_notMem_closedSupport hp).1] at h6
  have h7 : (∫ p : ℝ × Y, (fun k => frameCurl he (fun i y => X p.1 y i) k p.2) ⬝ᵥ
      motion l₀ F₀ p.1 p.2 ∂(volume.prod (frameVolume e))) =
        ∫ p : ℝ × Y, (fun k => frameCurl he (fun i y => X p.1 y i) k p.2) ⬝ᵥ
          ((√(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))⁻¹ • deriv (fun t => F₀ t p.2) p.1)
            ∂(volume.prod (frameVolume e)) := by
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ PathForm.closedSupport (X, 0)
    · simp only [motion, (h3 p hp).self_of_nhds]
    · have e1 k := frameCurl_path_eq_zero (he := he) hX.isCompact_closedSupport.isClosed
        (fun p hp => (PathForm.eq_zero_of_notMem_closedSupport (θ := (X, 0)) hp).1) hp k
      simp only [dotProduct, e1, zero_mul]
  rw [h7] at h6
  refine h6.congr' ?_
  filter_upwards [hU h1] with n hn1
  rw [hn1.2, integral_dotProduct_frameCurl_comm hX.isCompact_closedSupport hX.smooth_fst hg
    fun p hp => (PathForm.eq_zero_of_notMem_closedSupport hp).1, h7]
  ring

/-- **The curvature of solutions** for large fields is that of the vacua, up to the flux of the
limit current and the motion of the field. -/
theorem IsLargeSequence.eventually_abs_integral_sub_vacuum_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, |∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (starCurvature he u (z n p.1).1 p.2 - A p.1 p.2)
        ∂(volume.prod (frameVolume e))| ≤
      4 * π * |T (X, 0)| + 6 * ∫ p : ℝ × Y, ‖fun k => frameCurl he (fun k y => X p.1 y k) k p.2‖ *
        (‖deriv (fun t => F₀ t p.2) p.1‖ / √(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))
          ∂(volume.prod (frameVolume e)) + ε := by
  have := isFiniteMeasure_frameVolume he
  have h1 := (h.tendsto_integral_sub_vacuum hdir hn hτ hU hT hdiv hA hX hX0).abs
  obtain ⟨l₀, hl₀, hl₀', h3⟩ := exists_smooth_length h.smooth_limit hX0
  have hg := isSmoothFunctionFamily_motion h.smooth_limit hl₀ hl₀'
  have h0 p (hp : p ∉ PathForm.closedSupport (X, 0)) :
      (fun k => frameCurl he (fun k y => X p.1 y k) k p.2) = 0 := funext fun k =>
    frameCurl_path_eq_zero (he := he) hX.isCompact_closedSupport.isClosed
      (fun p hp => (PathForm.eq_zero_of_notMem_closedSupport (θ := (X, 0)) hp).1) hp k
  have h2 : Integrable (fun p : ℝ × Y => ‖fun k => frameCurl he (fun k y => X p.1 y k) k p.2‖ *
      (‖deriv (fun t => F₀ t p.2) p.1‖ / √(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2)))
        (volume.prod (frameVolume e)) := by
    have e1 : Continuous fun p : ℝ × Y => ‖fun k => frameCurl he (fun k y => X p.1 y k) k p.2‖ *
        ‖motion l₀ F₀ p.1 p.2‖ :=
      ((isFrameFamily_const he).frameCurl (he := fun _ => he) hX.smooth_fst).continuous.norm.mul
        hg.continuous.norm
    refine (e1.integrable_of_hasCompactSupport (.intro hX.isCompact_closedSupport fun p hp => by
      rw [h0 p hp, norm_zero, zero_mul])).congr (.of_forall fun p => ?_)
    by_cases hp : p ∈ PathForm.closedSupport (X, 0)
    · simp only [motion, (h3 p hp).self_of_nhds, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    · simp only [h0 p hp, norm_zero, zero_mul]
  have h4 : |(∫ p : ℝ × Y, (fun k => frameCurl he (fun i y => X p.1 y i) k p.2) ⬝ᵥ
      ((√(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))⁻¹ • deriv (fun t => F₀ t p.2) p.1)
        ∂(volume.prod (frameVolume e)))| ≤
      6 * ∫ p : ℝ × Y, ‖fun k => frameCurl he (fun k y => X p.1 y k) k p.2‖ *
        (‖deriv (fun t => F₀ t p.2) p.1‖ / √(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))
          ∂(volume.prod (frameVolume e)) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun p : ℝ × Y =>
      (fun k => frameCurl he (fun i y => X p.1 y i) k p.2) ⬝ᵥ
        ((√(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))⁻¹ • deriv (fun t => F₀ t p.2) p.1)) (h2.const_mul 6)
          (.of_forall fun p => (abs_dotProduct_le _ _).trans ?_)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul]
    gcongr
    norm_num
  refine h1.eventually_le_const ?_
  have h5 := abs_sub (∫ p : ℝ × Y, (fun k => frameCurl he (fun i y => X p.1 y i) k p.2) ⬝ᵥ
      ((√(F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2))⁻¹ • deriv (fun t => F₀ t p.2) p.1)
        ∂(volume.prod (frameVolume e))) (4 * π * T (X, 0))
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * π)] at h5
  linarith

end SeibergWitten.MovingPath


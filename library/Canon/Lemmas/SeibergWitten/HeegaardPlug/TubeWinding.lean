/-
The complex time near the short orbit of a field of the plug.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.HolomorphicChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Mathlib.NumberTheory.Real.Irrational

/-!
# The complex time near the short orbit

The exponential of the complex time is holomorphic for the almost complex structure on the product
of the line and a three-manifold with a plug. In the tube about the short orbit it is therefore
linear: the rotation about the orbit is irrational, so no other powers of the coordinate occur.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.differentiableAt_winding`: the complex time is holomorphic.
* `SeibergWitten.HeegaardPlug.PlugField.exists_winding_tubeMap`: the complex time in the tube.
-/

open Complex EmbeddedContact Metric SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The powers of a rotation by an irrational part of a turn are different. -/
theorem injective_exp_pow (hT : Irrational T) :
    Function.Injective fun n : ℕ => exp (2 * π / T * I) ^ n := fun n m h => by
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne_zero
  simp only [← exp_nat_mul] at h
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have h1 : (n : ℂ) = m + T * k := by
    have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    field_simp at hk
    exact hk
  have h2 : (n : ℝ) = m + T * k := by exact_mod_cast h1
  by_cases hk0 : k = 0
  · rw [hk0] at h2
    simpa using h2
  · refine absurd ?_ ((irrational_iff_ne_rational T).1 hT (n - m) k hk0)
    rw [eq_div_iff (by exact_mod_cast hk0)]
    push_cast
    linarith

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- **The complex time** is holomorphic. -/
theorem differentiableAt_winding {Φ : ℂ × ℂ → ℝ × M} {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hΦ : IsBox (leftMul F.isFrame F.field) W Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    {p : ℂ × ℂ} (hp : p ∈ W) (hF : (Φ p).2 ∉ F.handles) :
    DifferentiableAt ℂ (fun x => exp (2 * π * (Φ x).1 / T) * F.winding (Φ x).2) p := by
  have h1 := hΦ.contMDiffOn.contMDiffAt (hW.mem_nhds hp)
  set B := boxDeriv Φ p
  let N : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (Φ p).2
  have h2 : HasFDerivAt (fun x => (Φ x).1) ((ContinuousLinearMap.fst ℝ _ _).comp B) p :=
    ((contMDiffAt_iff_contDiffAt.1 h1.fst).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun x => F.winding (Φ x).2)
      (N.comp ((ContinuousLinearMap.snd ℝ _ _).comp B)) p :=
    (((F.contMDiff_winding.mdifferentiableAt (by simp)).hasMFDerivAt).comp p
      (h1.snd.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have h4 : HasFDerivAt (fun x => (2 * π * (Φ x).1 / T : ℂ))
      ((2 * π / T : ℂ) • ofRealCLM.comp ((ContinuousLinearMap.fst ℝ _ _).comp B)) p := by
    refine ((ofRealCLM.hasFDerivAt.comp p h2).const_mul (2 * π / T : ℂ)).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    change (2 * π * (Φ x).1 / T : ℂ) = 2 * π / T * (Φ x).1
    ring
  refine differentiableAt_of_map_I_smul (h4.cexp.mul h3) fun u => ?_
  set x := (Φ p).2
  set v := F.field x
  set e := F.coord x (B u).2
  have hv : v ⬝ᵥ v = 1 := F.dotProduct_self x hF
  have h5 : B (I • u) = (-(v ⬝ᵥ e), F.vector ((B u).1 • v + v ⨯₃ e) x) :=
    (hΦ.boxDeriv_apply p hp u).trans (F.leftMul_eq x _)
  let n : (Fin 3 → ℝ) →ₗ[ℝ] ℂ := N.toLinearMap ∘ₗ (F.coord x).symm.toLinearMap
  have hn (d : Fin 3 → ℝ) : N (F.vector d x) = n d := congrArg N (F.coord_symm_apply x d).symm
  have h6 (d : Fin 3 → ℝ) : n (v ⨯₃ d) = I * n d + 2 * π / T * (v ⬝ᵥ d) * F.winding x := by
    rw [← hn, ← hn]
    exact F.mfderiv_winding x hF d
  have h7 : n v = I * (2 * π / T) * F.winding x := by
    have h8 := h6 v
    rw [cross_self, hv, map_zero, ofReal_one, mul_one] at h8
    linear_combination I * h8 + n v * I_mul_I
  have h8 : N (B (I • u)).2 = (B u).1 * n v + n (v ⨯₃ e) := by
    rw [h5]
    exact (hn _).trans (by rw [map_add, map_smul, real_smul])
  have h9 : n e = N (B u).2 := congrArg N ((F.coord x).symm_apply_apply _)
  have h10 : ((B (I • u)).1 : ℂ) = -(v ⬝ᵥ e : ℝ) := by
    rw [h5, ofReal_neg]
  change exp _ * N (B (I • u)).2 + F.winding x * (exp _ * (2 * π / T * (B (I • u)).1)) =
    I * (exp _ * N (B u).2 + F.winding x * (exp _ * (2 * π / T * (B u).1)))
  rw [h8, h10, h7, h6, h9]
  ring

/-- Holomorphic coordinates near the short orbit. -/
theorem isBox_tubeMap (c : ℝ) : IsBox (leftMul F.isFrame F.field)
    {x : ℂ × ℂ | ‖x.2‖ < F.short.radius ∧ |x.1.re - c| < F.short.period / 2} F.tubeMap
    fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  obtain ⟨k, hk⟩ := F.short_rotation
  exact F.isBox_tube F.short (fun t => (hk t).trans (hk 0).symm) F.short_shear F.field_short c

theorem isOpen_tubeBox (r c d : ℝ) : IsOpen {x : ℂ × ℂ | ‖x.2‖ < r ∧ |x.1.re - c| < d} :=
  (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_lt ((continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const)

/-- The complex time in the tube, turned back along the lines. -/
def turned (t : ℝ) (w : ℂ) : ℂ := exp (-(2 * π * t / T) * I) * F.winding (F.tubeMap (-t, w)).2

theorem norm_turned (t : ℝ) (w : ℂ) : ‖F.turned t w‖ = ‖F.winding (F.tubeMap (-t, w)).2‖ := by
  have h1 := norm_exp_ofReal_mul_I (-(2 * π * t / T))
  push_cast at h1
  rw [turned, norm_mul, h1, one_mul]

theorem continuousAt_tubeMap {w : ℂ} (hw : ‖w‖ < F.short.radius) (ζ : ℂ) :
    ContinuousAt F.tubeMap (ζ, w) :=
  ((F.isBox_tubeMap ζ.re).contMDiffOn.contMDiffAt ((isOpen_tubeBox _ _ _).mem_nhds
    ⟨hw, by simpa using half_pos F.short.period_pos⟩)).continuousAt

theorem continuousAt_turned {w : ℂ} (hw : ‖w‖ < F.short.radius) (t : ℝ) :
    ContinuousAt (fun p : ℝ × ℂ => F.turned p.1 p.2) (t, w) := by
  have h1 : ContinuousAt (fun p : ℝ × ℂ => F.tubeMap (-p.1, p.2)) (t, w) :=
    ContinuousAt.comp (g := F.tubeMap) (F.continuousAt_tubeMap hw _) (by fun_prop)
  exact ContinuousAt.mul (by fun_prop) (F.contMDiff_winding.continuous.continuousAt.comp h1.snd)

/-- Off the handles the turned complex time is holomorphic and does not change along the lines. -/
theorem hasDerivAt_turned {w : ℂ} (hw : ‖w‖ < F.short.radius) {t : ℝ}
    (h : (F.tubeMap (-t, w)).2 ∉ F.handles) :
    HasDerivAt (fun t => F.turned t w) 0 t ∧ DifferentiableAt ℂ (F.turned t) w := by
  let G (x : ℂ × ℂ) : ℂ := exp (2 * π * (F.tubeMap x).1 / T) * F.winding (F.tubeMap x).2
  have hG : DifferentiableAt ℂ G (-t, w) :=
    F.differentiableAt_winding (isOpen_tubeBox _ _ _) (F.isBox_tubeMap (-t))
      ⟨hw, by simpa using half_pos F.short.period_pos⟩ h
  have h0 (t : ℝ) (w : ℂ) : G (-t, w) = F.winding (F.tubeMap (-t, w)).2 := by
    simp [G, tubeMap]
  have hD := hG.hasFDerivAt.restrictScalars ℝ
  set D := fderiv ℂ G (-t, w)
  have hs (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
  have h1 : D (I, 0) = 2 * π / T * G (-t, w) := by
    have h2 : HasDerivAt (fun s : ℝ => G (-t + s * I, w)) (D (I, 0)) 0 := by
      refine hD.comp_hasDerivAt_of_eq (0 : ℝ) (f := fun s : ℝ => (((-t : ℂ) + s * I, w) : ℂ × ℂ))
        (f' := (I, 0)) ?_ (by simp)
      simpa using (((hs 0).mul_const I).const_add (-t : ℂ)).prodMk (hasDerivAt_const (0 : ℝ) w)
    have h3 : HasDerivAt (fun s : ℝ => exp (2 * π / T * s) * G (-t, w))
        (2 * π / T * G (-t, w)) 0 := by
      simpa using (((hs 0).const_mul (2 * π / T : ℂ)).cexp).mul_const (G (-t, w))
    refine h2.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    rw [h0]
    have h4 : F.tubeMap (-t + s * I, w) = (s, (F.tubeMap (-t, w)).2) := by simp [tubeMap]
    change exp (2 * π * (F.tubeMap (-t + s * I, w)).1 / T) * F.winding _ = _
    rw [h4, mul_div_right_comm]
  have h2 : HasDerivAt (fun t : ℝ => F.winding (F.tubeMap (-t, w)).2)
      (I * (2 * π / T * F.winding (F.tubeMap (-t, w)).2)) t := by
    rw [← h0, ← h1]
    simp only [← h0]
    have h3 : I * D (I, 0) = D (-1, 0) := by
      rw [← smul_eq_mul, ← map_smul]
      simp
    rw [h3]
    refine hD.comp_hasDerivAt_of_eq t (f := fun t : ℝ => ((-t : ℂ), w)) (f' := (-1, 0)) ?_ rfl
    exact (hs t).neg.prodMk (hasDerivAt_const t w)
  constructor
  · have h3 := ((((hs t).const_mul (2 * π / T : ℂ)).neg.mul_const I).cexp).mul h2
    refine (h3.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by ring)
    simp only [turned, mul_div_right_comm]
    rfl
  · have h3 : DifferentiableAt ℂ (fun w => G (-t, w)) w :=
      hG.comp w ((differentiableAt_const _).prodMk differentiableAt_id)
    simp only [h0] at h3
    exact h3.const_mul _

theorem norm_winding_of_mem_handles {x : M} (hx : x ∈ F.handles) : ‖F.winding x‖ = 1 := by
  obtain ⟨t, -, ht⟩ := F.winding_handles x hx
  have h1 := norm_exp_ofReal_mul_I (2 * π / T * t)
  push_cast at h1
  rw [ht, ← mul_assoc, h1]

/-- Values of the turned complex time off the unit circle do not change along the lines. -/
theorem turned_eq {w : ℂ} (hw : ‖w‖ < F.short.radius) {s : ℝ} (hs : ‖F.turned s w‖ ≠ 1) (t : ℝ) :
    F.turned t w = F.turned s w := by
  have hc : Continuous fun t => F.turned t w := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := fun p : ℝ × ℂ => F.turned p.1 p.2) (f := fun t : ℝ => (t, w))
      (F.continuousAt_turned hw t) (by fun_prop)
  have h1 : IsClopen {t | F.turned t w = F.turned s w} := by
    refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.2 fun t₀ ht₀ => ?_⟩
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1
      (hc.norm.continuousAt.eventually_ne (show ‖F.turned t₀ w‖ ≠ 1 by rwa [show _ = _ from ht₀]))
    have h3 (t : ℝ) (ht : t ∈ ball t₀ ε) : HasDerivAt (fun t => F.turned t w) 0 t :=
      (F.hasDerivAt_turned hw fun h =>
        h2 t ht ((F.norm_turned t w).trans (F.norm_winding_of_mem_handles h))).1
    filter_upwards [ball_mem_nhds t₀ hε] with t ht
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ ε).isPreconnected
      (fun t ht => (h3 t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h3 t ht).deriv)
      ht (mem_ball_self hε)).trans ht₀
  exact (h1.eq_univ ⟨s, rfl⟩).ge (mem_univ t)

theorem turned_zero (t : ℝ) : F.turned t 0 = 0 := by
  have h1 : (F.tubeMap (-t, 0)).2 = F.short (t, 0) := by simp [tubeMap]
  rw [turned, h1, (F.winding_eq_zero_iff _).2 ⟨t, rfl⟩, mul_zero]

/-- One period of the tube is a rotation. -/
theorem turned_mul (w : ℂ) (hw : ‖w‖ < F.short.radius) :
    F.turned 0 (exp (2 * π / T * I) * w) = exp (2 * π / T * I) * F.turned 1 w := by
  obtain ⟨k, hk⟩ := F.short_rotation
  have h1 : (F.tubeMap (-(0 : ℝ), exp (2 * π / T * I) * w)).2 =
      F.short (0, exp (2 * π / T * I) * w) := by simp [tubeMap]
  have h2 : (F.tubeMap (-(1 : ℝ), w)).2 = F.short (1, exp (F.short.rotation 0 * I) * w) := by
    simp [tubeMap]
  have h3 : exp (F.short.rotation 0 * I) = exp (2 * π / T * I) := by
    rw [hk]
    refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    push_cast
    ring
  have h4 : ‖exp (2 * π / T * I) * w‖ < F.short.radius := by
    have h5 := norm_exp_ofReal_mul_I (2 * π / T)
    push_cast at h5
    rwa [norm_mul, h5, one_mul]
  have h5 : F.short (1, exp (2 * π / T * I) * w) = F.short (0, exp (2 * π / T * I) * w) :=
    (F.short.eq_iff _ _ h4 h4).2 ⟨rfl, -1, by simp [F.short_period]⟩
  rw [turned, turned, h1, h2, h3, h5, ← mul_assoc, ← exp_add]
  simp

/-- Near the short orbit the complex time is linear. -/
theorem exists_turned_eq_mul (hT : Irrational T) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ᶠ w in 𝓝 0, ∀ t, F.turned t w = κ * w := by
  have hr := F.short.radius_pos
  have h0 : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < F.short.radius ∧ ‖F.turned 0 w‖ < 1 := by
    have h1 : ContinuousAt (F.turned 0) 0 := ContinuousAt.comp
      (g := fun p : ℝ × ℂ => F.turned p.1 p.2) (f := fun w : ℂ => ((0 : ℝ), w))
      (F.continuousAt_turned (by simpa using hr) 0) (by fun_prop)
    refine (continuous_norm.continuousAt.eventually_lt_const (by simpa using hr)).and
      (h1.norm.eventually_lt_const (by simp [F.turned_zero]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have h1 (w : ℂ) (hw : w ∈ ball 0 ε) (t : ℝ) : F.turned t w = F.turned 0 w :=
    F.turned_eq (hball w hw).1 (hball w hw).2.ne t
  have hg : DifferentiableOn ℂ (F.turned 0) (ball 0 ε) := fun w hw =>
    (F.hasDerivAt_turned (hball w hw).1 fun h => (hball w hw).2.ne
      ((F.norm_turned 0 w).trans (F.norm_winding_of_mem_handles h))).2.differentiableWithinAt
  set q : ℂ := exp (2 * π / T * I) with hq
  have hq1 : ‖q‖ = 1 := by
    have h5 := norm_exp_ofReal_mul_I (2 * π / T)
    push_cast at h5
    exact h5
  have h2 (n : ℕ) (w : ℂ) (hw : w ∈ ball 0 ε) : F.turned 0 (q ^ n * w) = q ^ n * F.turned 0 w := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 : q ^ n * w ∈ ball 0 ε := by
        rw [mem_ball_zero_iff] at hw ⊢
        rwa [norm_mul, norm_pow, hq1, one_pow, one_mul]
      rw [pow_succ', mul_assoc, F.turned_mul _ (hball _ h3).1, h1 _ h3, ih, mul_assoc]
  let φ := dslope (F.turned 0) 0
  have hφ : DifferentiableOn ℂ φ (ball 0 ε) :=
    (differentiableOn_dslope (ball_mem_nhds 0 hε)).2 hg
  have hφ1 (w : ℂ) : F.turned 0 w = φ w * w := by
    have h3 := sub_smul_dslope (F.turned 0) 0 w
    rw [F.turned_zero, sub_zero, sub_zero, smul_eq_mul, mul_comm] at h3
    exact h3.symm
  set w₁ : ℂ := ((ε / 2 : ℝ) : ℂ) with hw₁
  have hw₁n : ‖w₁‖ = ε / 2 := by
    rw [hw₁, norm_real, Real.norm_of_nonneg (by positivity)]
  have hw₁0 : w₁ ≠ 0 := norm_pos_iff.1 (by rw [hw₁n]; positivity)
  have hw₁b : w₁ ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, hw₁n]
    linarith
  have hi : (range fun n : ℕ => q ^ n * w₁).Infinite := infinite_range_of_injective fun n m h =>
    injective_exp_pow hT (mul_right_cancel₀ hw₁0 h)
  obtain ⟨z, hz, hzs⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) (ε / 2))
    (range_subset_iff.2 fun n => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_pow, hq1, one_pow, one_mul, hw₁n])
  have hφ2 : EqOn φ (fun _ => φ w₁) (ball 0 ε) := by
    refine (hφ.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball 0 ε).isPreconnected
      (closedBall_subset_ball (half_lt_self hε) hz) ((accPt_iff_frequently_nhdsNE.1 hzs).mono ?_)
    rintro _ ⟨n, rfl⟩
    have h3 := h2 n w₁ hw₁b
    rw [hφ1, hφ1 w₁, mul_left_comm (q ^ n)] at h3
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) hw₁0) h3
  refine ⟨φ w₁, fun h => ?_, ?_⟩
  · have h3 := hφ1 w₁
    rw [h, zero_mul, turned, mul_eq_zero, F.winding_eq_zero_iff] at h3
    obtain ⟨t, ht⟩ := h3.resolve_left (exp_ne_zero _)
    have h4 : (F.tubeMap (-(0 : ℝ), w₁)).2 = F.short (0, w₁) := by simp [tubeMap]
    exact hw₁0 ((F.short.eq_iff (0, w₁) (t, 0) (hball w₁ hw₁b).1 (by simpa using hr)).1
      (h4.symm.trans ht)).1
  · filter_upwards [ball_mem_nhds 0 hε] with w hw t
    rw [h1 w hw, hφ1, hφ2 hw]

/-- **The complex time in the tube** about the short orbit. -/
theorem exists_winding_tubeMap (hT : 6 < T) (hTi : Irrational T) : ∃ k : ℂ, k ≠ 0 ∧
    ∀ Z w, ‖w‖ < F.short.radius → exp (2 * π * Z.re / T) * F.winding (F.tubeMap (I * Z, w)).2 =
      exp (2 * π * Z / T) * w / k := by
  obtain ⟨κ, hκ, h0⟩ := F.exists_turned_eq_mul hTi
  have hc (t : ℝ) (w : ℂ) (hw : ‖w‖ < F.short.radius) : ContinuousAt (F.turned t) w :=
    ContinuousAt.comp (g := fun p : ℝ × ℂ => F.turned p.1 p.2) (f := fun w : ℂ => (t, w))
      (F.continuousAt_turned hw t) (by fun_prop)
  let u : Set ℂ := {w | ∀ᶠ w' in 𝓝 w, ∀ t, F.turned t w' = κ * w'}
  have hu : ball 0 F.short.radius ⊆ u := by
    refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨0, mem_ball_self F.short.radius_pos, h0⟩ ?_
    rintro w ⟨hw, hwr⟩
    rw [mem_ball_zero_iff] at hwr
    have h1 (t : ℝ) : F.turned t w = κ * w := tendsto_nhds_unique_of_frequently_eq (hc t w hwr)
      (continuous_const.mul continuous_id).continuousAt
      ((mem_closure_iff_frequently.1 hw).mono fun w' hw' => hw'.self_of_nhds t)
    -- a time at which the line does not meet the handles
    set t : ℝ := -(T / (2 * π) * arg (κ * w)) with ht
    have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hTi.ne_zero
    have h2 : (F.tubeMap (-t, w)).2 ∉ F.handles := fun h => by
      obtain ⟨s, hs, h2⟩ := F.winding_handles _ h
      have h3 := h1 t
      have h4 : (-(2 * π * t / T) : ℂ) = arg (κ * w) := by
        have h5 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        rw [ht]
        push_cast
        field_simp
      rw [turned, h4] at h3
      nth_rw 2 [← norm_mul_exp_arg_mul_I (κ * w)] at h3
      rw [mul_comm, mul_left_inj' (exp_ne_zero _)] at h3
      have h5 := F.norm_winding_of_mem_handles h
      rw [h3, norm_real, norm_norm] at h5
      rw [h3, h5, ofReal_one] at h2
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h2.symm
      have h6 : (s : ℂ) = T * n := by
        have h7 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
        field_simp at hn
        exact hn
      have h7 : s = T * n := by exact_mod_cast h6
      have h8 : (0 : ℝ) < n := by
        by_contra h8
        nlinarith [hs.1]
      have h9 : (1 : ℝ) ≤ n := by exact_mod_cast Int.cast_pos.1 h8
      nlinarith [hs.2]
    have h3 : ∀ᶠ w' in 𝓝 w, ‖w'‖ < F.short.radius ∧ (F.tubeMap (-t, w')).2 ∉ F.handles :=
      (continuous_norm.continuousAt.eventually_lt_const hwr).and
        ((ContinuousAt.comp (g := fun x => (F.tubeMap x).2) (f := fun w' : ℂ => ((-t : ℂ), w'))
          (F.continuousAt_tubeMap hwr _).snd (by fun_prop)).eventually_mem
            (F.isClosed_handles.isOpen_compl.mem_nhds h2))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h3
    obtain ⟨w₁, hw₁, hw₁u⟩ := mem_closure_iff_nhds.1 hw _ (ball_mem_nhds w hρ)
    have h4 : EqOn (F.turned t) (fun w => κ * w) (ball w ρ) := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (DifferentiableOn.analyticOnNhd (fun w' hw' => (F.hasDerivAt_turned (hball w' hw').1
          (hball w' hw').2).2.differentiableWithinAt) isOpen_ball)
        (fun w _ => analyticAt_const.mul analyticAt_id) (convex_ball w ρ).isPreconnected hw₁
        (hw₁u.mono fun w' hw' => hw' t)
    have h5 (w' : ℂ) (hw' : w' ∈ ball w ρ) (h6 : ‖κ * w'‖ ≠ 1) (s : ℝ) :
        F.turned s w' = κ * w' :=
      (F.turned_eq (hball w' hw').1 (by rwa [h4 hw']) s).trans (h4 hw')
    filter_upwards [ball_mem_nhds w hρ] with w' hw' s
    refine tendsto_nhds_unique_of_frequently_eq (hc s w' (hball w' hw').1)
      (continuous_const.mul continuous_id).continuousAt ?_
    have h6 : ∃ᶠ x in 𝓝 w', ‖κ * x‖ ≠ 1 := by
      intro h6
      have h7 : w' ∈ interior (sphere (0 : ℂ) ‖κ‖⁻¹) := mem_interior_iff_mem_nhds.2 (by
        filter_upwards [h6] with x hx
        rw [not_not, norm_mul] at hx
        exact mem_sphere_zero_iff_norm.2 (eq_inv_of_mul_eq_one_right hx))
      rwa [interior_sphere _ (inv_ne_zero (norm_ne_zero_iff.2 hκ))] at h7
    exact (h6.and_eventually (isOpen_ball.eventually_mem hw')).mono fun x hx => h5 x hx.2 hx.1 s
  refine ⟨κ⁻¹, inv_ne_zero hκ, fun Z w hw => ?_⟩
  have h1 : F.turned Z.im w = κ * w := (hu (mem_ball_zero_iff.2 hw)).self_of_nhds _
  have h2 : (F.tubeMap (I * Z, w)).2 = (F.tubeMap (-Z.im, w)).2 := by simp [tubeMap]
  have h3 : (2 * π * Z / T : ℂ) = 2 * π * Z.re / T + 2 * π * Z.im / T * I := by
    nth_rw 1 [← re_add_im Z]
    ring
  rw [turned, neg_mul, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at h1
  rw [h2, h1, div_inv_eq_mul, h3, exp_add]
  ring

end PlugField

end SeibergWitten.HeegaardPlug

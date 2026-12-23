/-
Existence of profiles for twist spinning.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.SurfaceKnot.TwistSpun.Profile

/-!
# Existence of profiles

An arc for twist spinning has a profile of either sign: the legs take a parameter in which the
height is `sin v` near the ends and the first coordinate is that of the model near the poles.

## Main results

* `SurfaceKnot.TwistSpun.exists_isProfile`: profiles exist.
-/

noncomputable section

open Real Set Metric Filter
open scoped ContDiff Topology

namespace SurfaceKnot

/-- A function at most as large at a point as just to its right does not decrease there. -/
theorem deriv_nonneg_of_eventually_right {f : ℝ → ℝ} {d a : ℝ} (h : HasDerivAt f d a)
    (hge : ∀ᶠ t in 𝓝[>] 0, f a ≤ f (a + t)) : 0 ≤ d :=
  ge_of_tendsto h.tendsto_slope_zero_right <| by
    filter_upwards [hge, self_mem_nhdsWithin] with t ht hpos
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hpos)) (sub_nonneg.2 ht)

/-- A function at least as large at a point as just to its left does not decrease there. -/
theorem deriv_nonneg_of_eventually_left {f : ℝ → ℝ} {d a : ℝ} (h : HasDerivAt f d a)
    (hle : ∀ᶠ t in 𝓝[<] 0, f (a + t) ≤ f a) : 0 ≤ d :=
  ge_of_tendsto h.tendsto_slope_zero_left <| by
    filter_upwards [hle, self_mem_nhdsWithin] with t ht hneg
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (le_of_lt hneg)) (sub_nonpos.2 ht)

end SurfaceKnot

namespace SurfaceKnot.TwistSpun

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A change of parameter near `e` that turns `f` into `l`. -/
theorem exists_germ {f l : ℝ → ℝ} {e : ℝ} (hf : ContDiff ℝ ∞ f) (hd : 0 < deriv f e)
    (hl : ContDiff ℝ ∞ l) (hld : 0 < deriv l e) (he : f e = l e) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ e = e ∧ 0 < deriv ψ e ∧ ∀ᶠ v in 𝓝 e, f (ψ v) = l v := by
  obtain ⟨r, hr, g, hg, hgf⟩ := MonotoneInterpolation.exists_isIncrDiffeo_eqOn_of_eventually
    (Eventually.of_forall fun t => hf.contDiffAt) hd
  refine ⟨fun v => Function.invFun g (l v), hg.invFun.contDiff.comp hl, ?_, ?_, ?_⟩
  · simp only
    rw [← he, ← hgf ⟨by linarith, by linarith⟩, hg.invFun_apply]
  · have h : HasDerivAt (fun v => Function.invFun g (l v))
        (deriv (Function.invFun g) (l e) * deriv l e) e :=
      (hg.invFun.hasDerivAt _).comp e (hl.differentiable (by simp) e).hasDerivAt
    rw [h.deriv]
    exact mul_pos (hg.invFun.deriv_pos _) hld
  · have h0 : Function.invFun g (l e) = e := by
      rw [← he, ← hgf ⟨by linarith, by linarith⟩, hg.invFun_apply]
    have := ((hg.invFun.contDiff.comp hl).continuous.tendsto e).eventually
      (Icc_mem_nhds (show e - r < Function.invFun g (l e) by linarith) (show Function.invFun g (l e) < e + r by linarith))
    filter_upwards [this] with v hv
    show f (Function.invFun g (l v)) = l v
    exact (hgf hv).symm.trans (hg.apply_invFun _)

/-- An increasing function fixing both ends maps an interval onto itself. -/
theorem image_Icc_eq_self {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : Continuous φ)
    (hm : StrictMono φ) (ha : φ a = a) (hb : φ b = b) : φ '' Icc a b = Icc a b := by
  refine Subset.antisymm (image_subset_iff.2 fun v hv => ?_) ?_
  · exact ⟨ha ▸ hm.monotone hv.1, hb ▸ hm.monotone hv.2⟩
  · have := intermediate_value_Icc hab hφ.continuousOn
    rwa [ha, hb] at this

theorem hasDerivAt_windowParam (v : ℝ) : HasDerivAt windowParam (6 / π) v := by
  show HasDerivAt (fun v : ℝ => 6 * v / π - 3) (6 / π) v
  simpa using (((hasDerivAt_id' v).const_mul 6).div_const π).sub_const 3

theorem contDiff_windowParam : ContDiff ℝ ∞ windowParam :=
  ((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const

/-- The model arc near an end of the window. -/
theorem eventually_ballArc_eq {e : ℝ} (he : e = π / 3 ∨ e = 2 * π / 3) :
    ∀ᶠ v in 𝓝 e, ballArc 1 (windowParam v) = !₂[windowParam v, 0, 2] := by
  have := (continuous_abs.comp contDiff_windowParam.continuous).tendsto e
  rw [Function.comp_apply, windowParam_pole he] at this
  filter_upwards [this.eventually (Ici_mem_nhds (show (27 / 64 : ℝ) < 1 by norm_num))] with v hv
  exact ballArc_eq_axis hv

section Arc

variable (c : TwistSpinArc)

theorem deriv_knot_ne_zero (t : ℝ) : deriv (c.knot 0) t ≠ 0 := fun h => by
  refine c.knot.mfderiv_ne_zero 0 t ?_
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h]
  exact ContinuousLinearMap.toSpanSingleton_zero ℝ

theorem hasDerivAt_knot_apply (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => c.knot 0 s i) (deriv (c.knot 0) t i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    ((c.knot.contDiff 0).differentiable (by simp) t).hasDerivAt

/-- Near its ends the arc lies in the plane `y = 0`. -/
theorem eventually_planar {e : ℝ} (he : e ∈ ({0, π} : Set ℝ)) :
    ∀ᶠ t in 𝓝 e, c.knot 0 t 1 = 0 := by
  have hπ := pi_pos
  rcases he with rfl | he
  · filter_upwards [Ioo_mem_nhds (show -(π / 3) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < π / 3 by linarith)] with t ht
    rcases le_or_gt 0 t with h | h
    · exact c.planar t ⟨⟨h, by linarith [ht.2]⟩, fun hw => by linarith [hw.1, ht.2]⟩
    · rw [← c.knot.periodic 0 t]
      exact c.planar _ ⟨⟨by linarith [ht.1], by linarith⟩, fun hw => by linarith [hw.2, ht.1]⟩
  · rw [mem_singleton_iff] at he
    filter_upwards [Ioo_mem_nhds (show 2 * π / 3 < e by linarith)
      (show e < 2 * π by linarith)] with t ht
    exact c.planar t ⟨⟨by linarith [ht.1], ht.2.le⟩, fun hw => by linarith [hw.2, ht.1]⟩

/-- At its ends the arc crosses the plane `z = 0`, upwards at the first and downwards at the
second. -/
theorem knot_vertical :
    c.knot 0 0 2 = 0 ∧ 0 < deriv (fun t => c.knot 0 t 2) 0 ∧
      c.knot 0 π 2 = 0 ∧ deriv (fun t => c.knot 0 t 2) π < 0 := by
  have hπ := pi_pos
  have hc : Continuous fun t => c.knot 0 t 2 :=
    (contDiff_euclidean.1 (c.knot.contDiff 0) 2).continuous
  have hne : ∀ e ∈ ({0, π} : Set ℝ), deriv (c.knot 0) e 2 ≠ 0 := fun e he h => by
    refine deriv_knot_ne_zero c e ?_
    ext i
    fin_cases i
    · simpa using (hasDerivAt_knot_apply c e 0).unique
        ((hasDerivAt_const e _).congr_of_eventuallyEq (c.vertical e he))
    · simpa using (hasDerivAt_knot_apply c e 1).unique
        ((hasDerivAt_const e _).congr_of_eventuallyEq (eventually_planar c he))
    · exact h
  have hneg : ∀ t ∈ Ioo (-π) 0, c.knot 0 t 2 < 0 := fun t ht => by
    rw [← c.knot.periodic 0 t]
    exact c.closing_neg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht : ∀ a, Tendsto (fun t => c.knot 0 t 2) (𝓝 a) (𝓝 (c.knot 0 a 2)) := fun a => hc.tendsto a
  have h0 : c.knot 0 0 2 = 0 := le_antisymm
    (le_of_tendsto ((ht 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT (show -π < 0 by linarith)] with t ht
          exact (hneg t ht).le))
    (ge_of_tendsto ((ht 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT hπ] with t ht using (c.arc_pos t ht).le))
  have hp : c.knot 0 π 2 = 0 := le_antisymm
    (le_of_tendsto ((ht π).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT (show π < 2 * π by linarith)] with t ht using
            (c.closing_neg t ht).le))
    (ge_of_tendsto ((ht π).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hπ] with t ht using (c.arc_pos t ht).le))
  rw [(hasDerivAt_knot_apply c 0 2).deriv, (hasDerivAt_knot_apply c π 2).deriv]
  refine ⟨h0, lt_of_le_of_ne ?_ (hne 0 (Or.inl rfl)).symm, hp,
    lt_of_le_of_ne ?_ (hne π (Or.inr rfl))⟩
  · refine deriv_nonneg_of_eventually_right (hasDerivAt_knot_apply c 0 2) ?_
    filter_upwards [Ioo_mem_nhdsGT hπ] with t ht
    simpa [h0] using (c.arc_pos t ht).le
  · refine neg_nonneg.1 (deriv_nonneg_of_eventually_left (hasDerivAt_knot_apply c π 2).neg ?_)
    filter_upwards [Ioo_mem_nhdsLT (show -π < 0 by linarith)] with t ht
    simpa [hp] using (c.arc_pos (π + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le

/-- At the poles the arc runs along the axis forwards. -/
theorem knot_axial {e : ℝ} (he : e = π / 3 ∨ e = 2 * π / 3) :
    c.knot 0 e 0 = windowParam e ∧ 0 < deriv (fun t => c.knot 0 t 0) e := by
  have hπ := pi_pos
  have hne : deriv (c.knot 0) e 0 ≠ 0 := fun h => by
    have hax := c.axial e he
    refine deriv_knot_ne_zero c e ?_
    ext i
    fin_cases i
    · exact h
    · simpa using (hasDerivAt_knot_apply c e 1).unique
        ((hasDerivAt_const e _).congr_of_eventuallyEq (hax.mono fun t ht => ht.1))
    · simpa using (hasDerivAt_knot_apply c e 2).unique
        ((hasDerivAt_const e _).congr_of_eventuallyEq (hax.mono fun t ht => ht.2))
  have hb : ∀ t ∈ window, |c.knot 0 t 0| ≤ 1 := fun t ht => by
    simpa [twistCentre] using (PiLp.norm_apply_le (c.knot 0 t - twistCentre) 0).trans
      (mem_ball_iff_norm.1 (c.mem_ball t ht)).le
  rw [(hasDerivAt_knot_apply c e 0).deriv]
  rcases he with rfl | rfl
  · refine ⟨?_, lt_of_le_of_ne ?_ hne.symm⟩
    · rw [c.pole_neg, windowParam]; field_simp; norm_num
    · refine deriv_nonneg_of_eventually_right (hasDerivAt_knot_apply c _ 0) ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < π / 3 by linarith)] with t ht
      have h := (abs_le.1 (hb (π / 3 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
      simpa [c.pole_neg] using h
  · refine ⟨?_, lt_of_le_of_ne ?_ hne.symm⟩
    · rw [c.pole_pos, windowParam]; field_simp; norm_num
    · refine deriv_nonneg_of_eventually_left (hasDerivAt_knot_apply c _ 0) ?_
      filter_upwards [Ioo_mem_nhdsLT (show -(π / 3) < 0 by linarith)] with t ht
      have h := (abs_le.1 (hb (2 * π / 3 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
      simpa [c.pole_pos] using h

/-- Near a pole the reparametrised leg is the model arc. -/
theorem eventually_leg_eq {φ : ℝ → ℝ} (hφ : Continuous φ) {e : ℝ}
    (he : e = π / 3 ∨ e = 2 * π / 3) (hfix : φ e = e)
    (hx : ∀ᶠ v in 𝓝 e, c.knot 0 (φ v) 0 = windowParam v) :
    ∀ᶠ v in 𝓝 e, c.knot 0 (φ v) = ballArc 1 (windowParam v) := by
  have ht : Tendsto φ (𝓝 e) (𝓝 e) := by simpa only [hfix] using hφ.tendsto e
  filter_upwards [hx, ht.eventually (c.axial e he), eventually_ballArc_eq he] with v h₁ h₂ h₃
  rw [h₃]
  ext i
  fin_cases i <;> simp [h₁, h₂.1, h₂.2]

/-- Near an end the reparametrised leg is vertical. -/
theorem eventually_leg_vertical {φ : ℝ → ℝ} (hφ : Continuous φ) {e : ℝ}
    (he : e ∈ ({0, π} : Set ℝ)) (hfix : φ e = e)
    (hz : ∀ᶠ v in 𝓝 e, c.knot 0 (φ v) 2 = sin v) :
    ∀ᶠ v in 𝓝 e, c.knot 0 (φ v) = !₂[c.knot 0 e 0, 0, sin v] := by
  have ht : Tendsto φ (𝓝 e) (𝓝 e) := by simpa only [hfix] using hφ.tendsto e
  filter_upwards [hz, ht.eventually (c.vertical e he), ht.eventually (eventually_planar c he)]
    with v h₁ h₂ h₃
  ext i
  fin_cases i <;> simp [h₁, h₂, h₃]

/-- The parameters of the two legs. -/
theorem exists_leg_params : ∃ φL φR : ℝ → ℝ,
    (ContDiff ℝ ∞ φL ∧ (∀ t, 0 < deriv φL t) ∧ φL 0 = 0 ∧
      φL '' Icc 0 (π / 3) = Icc 0 (π / 3) ∧
      (∀ᶠ v in 𝓝 0, c.knot 0 (φL v) = !₂[c.knot 0 0 0, 0, sin v]) ∧
      ∀ᶠ v in 𝓝 (π / 3), c.knot 0 (φL v) = ballArc 1 (windowParam v)) ∧
    (ContDiff ℝ ∞ φR ∧ (∀ t, 0 < deriv φR t) ∧ φR π = π ∧
      φR '' Icc (2 * π / 3) π = Icc (2 * π / 3) π ∧
      (∀ᶠ v in 𝓝 (2 * π / 3), c.knot 0 (φR v) = ballArc 1 (windowParam v)) ∧
      ∀ᶠ v in 𝓝 π, c.knot 0 (φR v) = !₂[c.knot 0 π 0, 0, sin v]) := by
  have hπ := pi_pos
  have hz := contDiff_euclidean.1 (c.knot.contDiff 0) 2
  have hx := contDiff_euclidean.1 (c.knot.contDiff 0) 0
  obtain ⟨z0, dz0, zπ, dzπ⟩ := knot_vertical c
  obtain ⟨ψ0, hψ0, e0, d0, g0⟩ := exists_germ (e := 0) hz dz0 contDiff_sin (by simp) (by simp [z0])
  obtain ⟨ψ3, hψ3, e3, d3, g3⟩ := exists_germ (e := π) hz.neg (by rw [deriv.fun_neg]; linarith)
    contDiff_sin.neg (by rw [deriv.fun_neg]; simp) (by simp [zπ])
  have pole : ∀ e, e = π / 3 ∨ e = 2 * π / 3 → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ e = e ∧
      0 < deriv ψ e ∧ ∀ᶠ v in 𝓝 e, c.knot 0 (ψ v) 0 = windowParam v := fun e he =>
    exists_germ hx (knot_axial c he).2 contDiff_windowParam
      (by rw [(hasDerivAt_windowParam e).deriv]; positivity) (knot_axial c he).1
  obtain ⟨ψ1, hψ1, e1, d1, g1⟩ := pole _ (Or.inl rfl)
  obtain ⟨ψ2, hψ2, e2, d2, g2⟩ := pole _ (Or.inr rfl)
  obtain ⟨φL, hL, dL, L0, L1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (show (0 : ℝ) < π / 3 by linarith) (.of_forall fun _ => hψ0.contDiffAt)
    (.of_forall fun _ => hψ1.contDiffAt) (by linarith) d0 d1
  obtain ⟨φR, hR, dR, R2, R3⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (show 2 * π / 3 < π by linarith) (.of_forall fun _ => hψ2.contDiffAt)
    (.of_forall fun _ => hψ3.contDiffAt) (by linarith) d2 d3
  refine ⟨φL, φR, ⟨hL, dL, L0.eq_of_nhds.trans e0, ?_, ?_, ?_⟩,
    hR, dR, R3.eq_of_nhds.trans e3, ?_, ?_, ?_⟩
  · exact image_Icc_eq_self (by linarith) hL.continuous (strictMono_of_deriv_pos dL)
      (L0.eq_of_nhds.trans e0) (L1.eq_of_nhds.trans e1)
  · refine eventually_leg_vertical c hL.continuous (Or.inl rfl) (L0.eq_of_nhds.trans e0) ?_
    filter_upwards [L0, g0] with v h₁ h₂
    rw [h₁, h₂]
  · refine eventually_leg_eq c hL.continuous (Or.inl rfl) (L1.eq_of_nhds.trans e1) ?_
    filter_upwards [L1, g1] with v h₁ h₂
    rw [h₁, h₂]
  · exact image_Icc_eq_self (by linarith) hR.continuous (strictMono_of_deriv_pos dR)
      (R2.eq_of_nhds.trans e2) (R3.eq_of_nhds.trans e3)
  · refine eventually_leg_eq c hR.continuous (Or.inr rfl) (R2.eq_of_nhds.trans e2) ?_
    filter_upwards [R2, g2] with v h₁ h₂
    rw [h₁, h₂]
  · refine eventually_leg_vertical c hR.continuous (Or.inr rfl) (R3.eq_of_nhds.trans e3) ?_
    filter_upwards [R3, g3] with v h₁ h₂
    rw [h₁]
    exact neg_inj.1 h₂

/-- The legs in the parameters `φL`, `φR`, with the model arc between them. -/
def profileFun (φL φR : ℝ → ℝ) (v : ℝ) : E :=
  if v ≤ π / 3 then c.knot 0 (φL v)
  else if 2 * π / 3 ≤ v then c.knot 0 (φR v) else ballArc 1 (windowParam v)

/-- A profile of positive sign exists. -/
theorem exists_isProfile_one : ∃ γ, IsProfile c 1 γ := by
  have hπ := pi_pos
  obtain ⟨φL, φR, ⟨hL, dL, fL, iL, vL, pL⟩, hR, dR, fR, iR, pR, vR⟩ := exists_leg_params c
  set γ := profileFun c φL φR with hγ
  have hl : ∀ v, v ≤ π / 3 → γ v = c.knot 0 (φL v) := fun v hv => if_pos hv
  have hr : ∀ v, 2 * π / 3 ≤ v → γ v = c.knot 0 (φR v) := fun v hv => by
    rw [hγ, profileFun, if_neg (by linarith), if_pos hv]
  have hm : ∀ v ∈ window, γ v = ballArc 1 (windowParam v) := fun v hv => by
    rw [hγ, profileFun, if_neg (not_le.2 hv.1), if_neg (not_le.2 hv.2)]
  have el : ∀ v < π / 3, γ =ᶠ[𝓝 v] c.knot 0 ∘ φL := fun v hv =>
    mem_of_superset (Iio_mem_nhds hv) fun w hw => hl w (le_of_lt hw)
  have er : ∀ v, 2 * π / 3 < v → γ =ᶠ[𝓝 v] c.knot 0 ∘ φR := fun v hv =>
    mem_of_superset (Ioi_mem_nhds hv) fun w hw => hr w (le_of_lt hw)
  have em : ∀ v ∈ Icc (π / 3) (2 * π / 3),
      ∀ᶠ w in 𝓝 v, γ w = ballArc 1 (windowParam w) := fun v hv => by
    rcases eq_or_lt_of_le hv.1 with rfl | h₁
    · filter_upwards [pL, Iio_mem_nhds (show π / 3 < 2 * π / 3 by linarith)] with w h hw
      rcases le_or_gt w (π / 3) with h' | h'
      · rw [hl w h', h]
      · exact hm w ⟨h', hw⟩
    rcases eq_or_lt_of_le hv.2 with rfl | h₂
    · filter_upwards [pR, Ioi_mem_nhds h₁] with w h hw
      rcases le_or_gt (2 * π / 3) w with h' | h'
      · rw [hr w h', h]
      · exact hm w ⟨hw, h'⟩
    exact mem_of_superset (Ioo_mem_nhds h₁ h₂) fun w hw => hm w hw
  have hleg : ∀ v ∈ Icc 0 π \ window, ∃ u ∈ Icc 0 π \ window, γ v = c.knot 0 u ∧
      (v ≤ π / 3 ∧ u = φL v ∨ 2 * π / 3 ≤ v ∧ u = φR v) := fun v hv => by
    rcases le_or_gt v (π / 3) with h | h
    · have hu : φL v ∈ Icc 0 (π / 3) := iL ▸ mem_image_of_mem φL ⟨hv.1.1, h⟩
      exact ⟨φL v, ⟨⟨hu.1, by linarith [hu.2]⟩, fun hw => hw.1.not_ge hu.2⟩, hl v h,
        Or.inl ⟨h, rfl⟩⟩
    · have h' : 2 * π / 3 ≤ v := not_lt.1 fun h' => hv.2 ⟨h, h'⟩
      have hu : φR v ∈ Icc (2 * π / 3) π := iR ▸ mem_image_of_mem φR ⟨h', hv.1.2⟩
      exact ⟨φR v, ⟨⟨by linarith [hu.1], hu.2⟩, fun hw => hw.2.not_ge hu.1⟩, hr v h',
        Or.inr ⟨h', rfl⟩⟩
  have hball : ∀ v ∈ Icc 0 π, γ v ∈ ball twistCentre 1 ↔ v ∈ window := fun v hv =>
    ⟨fun hb => by_contra fun hw => by
      obtain ⟨u, hu, e, -⟩ := hleg v ⟨hv, hw⟩
      exact c.not_mem_ball u hu (e ▸ hb),
    fun hw => hm v hw ▸ ballArc_mem_ball (one_pow 2) (abs_windowParam_lt_one hw)⟩
  have hbs : ContDiff ℝ ∞ fun v => ballArc 1 (windowParam v) := by
    simp only [ballArc_one]
    exact contDiff_const.add (contDiff_trefoilArc.comp contDiff_windowParam)
  refine ⟨γ, one_pow 2, ?_, ?_, ?_, ?_, eventually_nhdsSet_iff_forall.2 em, ?_, ?_, ?_, hball⟩
  · refine contDiff_iff_contDiffAt.2 fun v => ?_
    rcases lt_or_ge v (π / 3) with h | h
    · exact ((c.knot.contDiff 0).comp hL).contDiffAt.congr_of_eventuallyEq (el v h)
    rcases lt_or_ge (2 * π / 3) v with h' | h'
    · exact ((c.knot.contDiff 0).comp hR).contDiffAt.congr_of_eventuallyEq (er v h')
    exact hbs.contDiffAt.congr_of_eventuallyEq (em v ⟨h, h'⟩)
  · intro v _
    have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
        γ =ᶠ[𝓝 v] c.knot 0 ∘ φ → deriv γ v ≠ 0 := fun φ hφ dφ e => by
      rw [e.deriv_eq, (((c.knot.contDiff 0).differentiable (by simp) _).hasDerivAt.scomp v
        (hφ.differentiable (by simp) v).hasDerivAt).deriv]
      exact smul_ne_zero (dφ v).ne' (deriv_knot_ne_zero c _)
    rcases lt_or_ge v (π / 3) with h | h
    · exact key φL hL dL (el v h)
    rcases lt_or_ge (2 * π / 3) v with h' | h'
    · exact key φR hR dR (er v h')
    have hd : HasDerivAt (fun w => ballArc 1 (windowParam w))
        ((6 / π) • deriv trefoilArc (windowParam v)) v := by
      simp only [ballArc_one]
      exact ((contDiff_trefoilArc.differentiable (by simp) _).hasDerivAt.scomp v
        (hasDerivAt_windowParam v)).const_add twistCentre
    rw [Filter.EventuallyEq.deriv_eq (em v ⟨h, h'⟩), hd.deriv]
    exact smul_ne_zero (by positivity) (deriv_trefoilArc_ne_zero _)
  · intro v hv w hw e
    by_cases hvw : v ∈ window
    · have hww : w ∈ window := (hball w hw).1 (e ▸ (hball v hv).2 hvw)
      rw [hm v hvw, hm w hww, ballArc_one, ballArc_one] at e
      have := injective_trefoilArc (add_left_cancel e)
      simpa [windowParam, pi_pos.ne'] using this
    · have hww : w ∉ window := fun h => hvw ((hball v hv).1 (e ▸ (hball w hw).2 h))
      obtain ⟨a, ha, ea, ca⟩ := hleg v ⟨hv, hvw⟩
      obtain ⟨b, hb, eb, cb⟩ := hleg w ⟨hw, hww⟩
      obtain ⟨-, k, hk⟩ := c.knot.injective' 0 0 a b (ea.symm.trans (e.trans eb))
      have hk0 : k = 0 := by
        have h₁ : (-1 : ℤ) < k := by
          exact_mod_cast (show (-1 : ℝ) < k by nlinarith [ha.1.1, hb.1.2])
        have h₂ : k < 1 := by
          exact_mod_cast (show (k : ℝ) < 1 by nlinarith [ha.1.2, hb.1.1])
        omega
      rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      subst hk
      rcases ca with ⟨hv', rfl⟩ | ⟨hv', rfl⟩ <;> rcases cb with ⟨hw', e'⟩ | ⟨hw', e'⟩
      · exact (strictMono_of_deriv_pos dL).injective e'
      · have h₁ := (iL ▸ mem_image_of_mem φL ⟨hv.1, hv'⟩ : φL v ∈ Icc 0 (π / 3)).2
        have h₂ := (iR ▸ mem_image_of_mem φR ⟨hw', hw.2⟩ : φR w ∈ Icc (2 * π / 3) π).1
        linarith
      · have h₁ := (iR ▸ mem_image_of_mem φR ⟨hv', hv.2⟩ : φR v ∈ Icc (2 * π / 3) π).1
        have h₂ := (iL ▸ mem_image_of_mem φL ⟨hw.1, hw'⟩ : φL w ∈ Icc 0 (π / 3)).2
        linarith
      · exact (strictMono_of_deriv_pos dR).injective e'
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, e, -⟩ := hleg v hv
      exact ⟨u, hu, e.symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      rcases le_or_gt u (π / 3) with h | h
      · obtain ⟨v, hv, rfl⟩ : u ∈ φL '' Icc 0 (π / 3) := iL.symm ▸ ⟨hu.1.1, h⟩
        exact ⟨v, ⟨⟨hv.1, by linarith [hv.2]⟩, fun hw => hw.1.not_ge hv.2⟩, hl v hv.2⟩
      · obtain ⟨v, hv, rfl⟩ : u ∈ φR '' Icc (2 * π / 3) π :=
          iR.symm ▸ ⟨not_lt.1 fun h' => hu.2 ⟨h, h'⟩, hu.1.2⟩
        exact ⟨v, ⟨⟨by linarith [hv.1], hv.2⟩, fun hw => hw.2.not_ge hv.1⟩, hr v hv.1⟩
  · rintro e (rfl | he)
    · filter_upwards [el 0 (by linarith), vL] with v h₁ h₂
      rw [h₁, Function.comp_apply, h₂]
    · rw [mem_singleton_iff] at he
      subst he
      filter_upwards [er π (by linarith), vR] with v h₁ h₂
      rw [h₁, Function.comp_apply, h₂]
  · intro v hv
    by_cases hw : v ∈ window
    · have h := (PiLp.norm_apply_le (γ v - twistCentre) 2).trans_lt
        (mem_ball_iff_norm.1 ((hball v (Ioo_subset_Icc_self hv)).2 hw))
      simp [twistCentre] at h
      linarith [(abs_lt.1 h).1]
    · obtain ⟨u, hu, e, hc⟩ := hleg v ⟨Ioo_subset_Icc_self hv, hw⟩
      rw [e]
      refine c.arc_pos u ?_
      rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · have h' : φL v ∈ Icc 0 (π / 3) := iL ▸ mem_image_of_mem φL ⟨hv.1.le, h⟩
        exact ⟨fL ▸ strictMono_of_deriv_pos dL hv.1, by linarith [h'.2]⟩
      · have h' : φR v ∈ Icc (2 * π / 3) π := iR ▸ mem_image_of_mem φR ⟨h, hv.2.le⟩
        have h₂ : φR v < φR π := strictMono_of_deriv_pos dR hv.2
        exact ⟨by linarith [h'.1], by linarith⟩
  · intro v hv
    obtain ⟨u, hu, e, -⟩ := hleg v hv
    rw [e]
    exact c.planar u ⟨⟨hu.1.1, by linarith [hu.1.2]⟩, hu.2⟩

end Arc

/-- **Profiles exist**, of either sign. -/
theorem exists_isProfile (c : TwistSpinArc) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ γ, IsProfile c σ γ := by
  obtain ⟨γ, hγ⟩ := exists_isProfile_one c
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · exact ⟨γ, hγ⟩
  · exact ⟨_, hγ.flipY_comp⟩

end SurfaceKnot.TwistSpun

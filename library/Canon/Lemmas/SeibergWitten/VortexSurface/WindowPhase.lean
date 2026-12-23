/-
Paths that are near a pair on each window, up to gauge, are near it in one gauge.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChartBall
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyBorders

/-!
# One gauge on the whole line

Lemmas only.  A path of forms and spinors on a closed three-manifold is near an irreducible pair on
each window of time, after a gauge transformation of the three-manifold that depends on the window.
On the common part of two windows the quotient of the two gauge transformations has small
derivatives, so that it is nearly constant; the spinor shows that the constant is near one.  So the
quotient has a small logarithm, and we move from one gauge transformation to the next along it.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_sub_le_of_norm_frameDeriv_le`: functions with small
  derivatives are nearly constant.
* `SeibergWitten.VortexSurface.exists_phase_of_windows`: **one gauge** on the whole line.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open Real (deriv_smoothTransition_le_two deriv_smoothTransition_nonneg smoothTransition)
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Constant

variable {Y V : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Functions with small derivatives** on a closed connected three-manifold are nearly constant.
-/
theorem exists_norm_sub_le_of_norm_frameDeriv_le [CompactSpace Y] [ConnectedSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ C : ℝ, ∀ (f : Y → V) (δ : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
      (∀ y k, ‖frameDeriv e k f y‖ ≤ δ) → ∀ y y', ‖f y - f y'‖ ≤ C * δ := by
  let P (f : Y → V) (δ : ℝ) : Prop := ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f ∧ ∀ y k, ‖frameDeriv e k f y‖ ≤ δ
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have hP {f : Y → V} {δ : ℝ} (h : P f δ) : 0 ≤ δ := (norm_nonneg _).trans (h.2 y₀ 0)
  have hloc (x : Y) : ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ f δ, P f δ → ‖f y - f x‖ ≤ C * δ := by
    obtain ⟨s, hs, hst⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target_of_boundaryless (I := 𝓡 3) x).mem_nhds (mem_extChartAt_target x))
    obtain ⟨C, hC, h⟩ := FlowAsymptotics.exists_norm_comp_symm_sub_le (V := V) he x hst
    refine ⟨C * s, ?_⟩
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x,
      (continuousAt_extChartAt (I := 𝓡 3) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hs)]
      with y hy hy' f δ hf
    have h1 := h f hf.1 _ s δ Metric.ball_subset_closedBall (fun z _ => hf.2 z) _ hy' _
      (Metric.mem_ball_self hs)
    rw [(extChartAt (𝓡 3) x).left_inv hy, extChartAt_to_inv] at h1
    refine h1.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy').le hC)
      (hP hf)
  choose c hc using hloc
  let S : Set Y := {x | ∃ C : ℝ, ∀ f δ, P f δ → ‖f x - f y₀‖ ≤ C * δ}
  have hS : IsClopen S := by
    have h1 (x : Y) : ∀ᶠ y in 𝓝 x, (y ∈ S ↔ x ∈ S) := by
      filter_upwards [hc x] with y hy
      constructor
      · rintro ⟨C, hC⟩
        refine ⟨c x + C, fun f δ hf => ?_⟩
        have h2 := hy f δ hf
        rw [norm_sub_rev] at h2
        linarith [norm_sub_le_norm_sub_add_norm_sub (f x) (f y) (f y₀), hC f δ hf]
      · rintro ⟨C, hC⟩
        refine ⟨c x + C, fun f δ hf => ?_⟩
        linarith [norm_sub_le_norm_sub_add_norm_sub (f y) (f x) (f y₀), hy f δ hf, hC f δ hf]
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · filter_upwards [h1 x] with y hy hy'
      exact hx (hy.1 hy')
    · filter_upwards [h1 x] with y hy
      exact hy.2 hx
  have hS' : S = univ := hS.eq_univ ⟨y₀, 0, fun f δ _ => by simp⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ (univ : Set Y), ∀ f δ, P f δ → ‖f x - f y₀‖ ≤ C * δ := by
    refine isCompact_univ.induction_on (p := fun s => ∃ C : ℝ, ∀ x ∈ s, ∀ f δ, P f δ →
      ‖f x - f y₀‖ ≤ C * δ) ⟨0, by simp⟩ (fun s t hst ⟨C, h⟩ => ⟨C, fun x hx => h x (hst hx)⟩)
      (fun s t ⟨C, h⟩ ⟨C', h'⟩ => ⟨max C C', fun x hx f δ hf => ?_⟩) fun x _ => ?_
    · rcases hx with hx | hx
      · exact (h x hx f δ hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hP hf))
      · exact (h' x hx f δ hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hP hf))
    · obtain ⟨C, hC⟩ : x ∈ S := hS' ▸ mem_univ x
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hc x), c x + C, fun y hy f δ hf => ?_⟩
      linarith [norm_sub_le_norm_sub_add_norm_sub (f y) (f x) (f y₀), hy f δ hf, hC f δ hf]
  refine ⟨2 * C, fun f δ hf hδ y y' => ?_⟩
  have h1 := hC y trivial f δ ⟨hf, hδ⟩
  have h2 := hC y' trivial f δ ⟨hf, hδ⟩
  rw [norm_sub_rev] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (f y) (f y₀) (f y')]

end Constant

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A gauge transformation which carries a pair near the irreducible pair `x` to another one is near
one. -/
private theorem exists_norm_sub_one_le (hu0 : ∀ y, u y ≠ 0) {x : MonopoleFloer.Field Y}
    (hx0 : x.2 ≠ 0) : ∃ T > 0, ∃ a₀ > 0, ∀ a ≤ a₀, ∀ p : MonopoleFloer.Field Y, ∀ f ∈ gaugeGroup Y,
      (∀ y, ‖p.1 y - x.1 y‖ ≤ a ∧ ‖p.2 y - x.2 y‖ ≤ a) →
      (∀ y, ‖(gaugeField he u f p).1 y - x.1 y‖ ≤ a ∧ ‖(gaugeField he u f p).2 y - x.2 y‖ ≤ a) →
        ∀ y, ‖f y - 1‖ ≤ T * a := by
  obtain ⟨L, hL⟩ := exists_norm_sub_le_of_norm_frameDeriv_le (V := ℂ) he
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hx0
  have hm : 0 < ‖x.2 y₀‖ := norm_pos_iff.2 hy₀
  refine ⟨|L| + 4 / ‖x.2 y₀‖, by positivity, ‖x.2 y₀‖ / 2, by positivity,
    fun a ha p f hf h h' y => ?_⟩
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (h y).1
  have h1 (y : Y) (k : Fin 3) : ‖frameDeriv e k f y‖ ≤ a := by
    have h2 := (norm_le_pi_norm _ k).trans (h y).1
    have h3 := (norm_le_pi_norm _ k).trans (h' y).1
    set b := (conj (f y) * frameDeriv e k f y).im with hb
    have h4 : ((gaugeField he u f p).1 y - x.1 y) k = (p.1 y - x.1 y) k - 2 * b := by
      rw [hb, ← inv_eq_conj hf, Pi.sub_apply, Pi.sub_apply, sub_right_comm]
      rfl
    rw [h4, Real.norm_eq_abs] at h3
    rw [Real.norm_eq_abs] at h2
    rw [eq_I_mul_im_mul (hf.2 y) (re_conj_mul_frameDeriv hf.1 hf.2 k y), norm_mul, norm_mul,
      hf.2, Complex.norm_I, Complex.norm_real, one_mul, mul_one, Real.norm_eq_abs, abs_le]
    rw [abs_le] at h2 h3
    constructor <;> linarith
  have h2 : ‖f y₀ - 1‖ ≤ 4 / ‖x.2 y₀‖ * a := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((gaugeField he u f p).2 y₀) (x.2 y₀) (p.2 y₀)
    have h4 : (gaugeField he u f p).2 y₀ - p.2 y₀ =
        spinorSMul (direction he u y₀) (f y₀ - 1) (p.2 y₀) := by
      rw [Cylinder.spinorSMul_sub_left]
      simp [spinorSMul, gaugeField]
    rw [h4, Cylinder.norm_spinorSMul_eq (direction_sq_add_sq_add_sq he u (hu0 y₀)),
      norm_sub_rev (x.2 y₀)] at h3
    have h5 : ‖x.2 y₀‖ / 2 ≤ ‖p.2 y₀‖ := by
      have := norm_sub_norm_le (x.2 y₀) (p.2 y₀)
      rw [norm_sub_rev] at this
      linarith [(h y₀).2]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_left h5 (norm_nonneg (f y₀ - 1)), (h y₀).2, (h' y₀).2]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f y) (f y₀) 1
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self L) ha0
  rw [add_mul]
  linarith [hL f a hf.1 h1 y y₀]

/-- **One gauge on the whole line.** A path which is near the irreducible pair `x` on each window,
up to a gauge transformation of the slice, is near `x` in one gauge.  It is the given gauge
transformation of the slice where this does not change. -/
theorem exists_phase_of_windows (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
      ∀ h : ℤ → Y → ℂ, (∀ j, h j ∈ gaugeGroup Y) → (∀ j : ℤ, ∀ r ∈ Icc (j - 1 : ℝ) (j + 2),
        fieldNorm e 2 (gaugeField he u (h j) (z r) - x) ≤ δ) →
        ∃ γ : ℝ × Y → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ ∧
          (∀ j, h (j + 1) = h j → ∀ r ∈ Icc (j : ℝ) (j + 1), ∀ q, γ (r, q) = h j q) ∧
          ∀ t q, ‖γ (t, q)‖ = 1 ∧ ‖deriv (fun s => γ (s, q)) t‖ ≤ ε ∧
            let y := gaugeField he u (fun q => γ (t, q)) (z t)
            ‖y.1 q - x.1 q‖ ≤ ε ∧ ‖y.2 q - x.2 q‖ ≤ ε := by
  obtain ⟨C, hC, hsup⟩ := exists_norm_le_fieldNorm he
  obtain ⟨T, hT, a₀, ha₀, hone⟩ := exists_norm_sub_one_le he hu0 hx0
  obtain ⟨X, hX⟩ := isCompact_univ.exists_bound_of_continuousOn hx.2.continuous.continuousOn
  have hX0 : 0 ≤ X := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact (norm_nonneg _).trans (hX y trivial)
  obtain ⟨a, ha, ha1, ha2, haD⟩ :
      ∃ a > 0, a ≤ 1 ∧ a ≤ a₀ ∧ a * (8 * T + 2 * T * (X + 1) + 1) ≤ min 1 ε := by
    refine ⟨min (min 1 a₀) (min 1 ε / (8 * T + 2 * T * (X + 1) + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hTa0 : 0 ≤ T * a := by positivity
  have hTX : 0 ≤ 2 * (T * a) * (X + 1) := by positivity
  have hTa : 8 * (T * a) + 2 * (T * a) * (X + 1) + a ≤ min 1 ε := by linarith
  have hTa1 := hTa.trans (min_le_left _ _)
  have hTa2 := hTa.trans (min_le_right _ _)
  refine ⟨a / (C + 1), by positivity, fun z hz h hh hha => ?_⟩
  have h1 (j : ℤ) (t : ℝ) (ht : t ∈ Icc (j - 1 : ℝ) (j + 2)) (y : Y) :
      ‖(gaugeField he u (h j) (z t)).1 y - x.1 y‖ ≤ a ∧
        ‖(gaugeField he u (h j) (z t)).2 y - x.2 y‖ ≤ a := by
    have h2 := isSmoothField_gaugeField (contMDiff_direction he u hu hu0) (hh j)
      (x := z t) ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id),
        hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩
    have h3 := hsup (gaugeField he u (h j) (z t) - x) ⟨h2.1.sub hx.1, h2.2.sub hx.2⟩ y
    have h4 : C * fieldNorm e 2 (gaugeField he u (h j) (z t) - x) ≤ a := by
      refine (mul_le_mul_of_nonneg_left (hha j t ht) hC).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    exact ⟨h3.1.trans h4, h3.2.trans h4⟩
  -- the quotients have small logarithms
  let f (j : ℤ) (y : Y) : ℂ := (h j y)⁻¹ * h (j + 1) y
  have hf (j : ℤ) : f j ∈ gaugeGroup Y := mul_mem_gaugeGroup (inv_mem_gaugeGroup (hh j)) (hh _)
  have hhf (j : ℤ) (y : Y) : h j y * f j y = h (j + 1) y :=
    mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [(hh j).2 y])) _
  have hf1 (j : ℤ) (y : Y) : ‖f j y - 1‖ ≤ T * a := by
    refine hone a ha2 (gaugeField he u (h j) (z j)) (f j) (hf j)
      (h1 j j ⟨by linarith, by linarith⟩) ?_ y
    rw [gaugeField_gaugeField hu0 (hf j) (hh j), funext (hhf j)]
    exact h1 (j + 1) j ⟨by push_cast; linarith, by push_cast; linarith⟩
  let θ (j : ℤ) (y : Y) : ℝ := (f j y).arg
  have hθ (j : ℤ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ j) := fun y => by
    have h2 : f j y ∈ Complex.slitPlane := by
      simpa using Complex.mem_slitPlane_of_norm_lt_one ((hf1 j y).trans_lt (by linarith))
    have h3 : ContDiffAt ℝ ∞ Complex.arg (f j y) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log h2).restrict_scalars
        ℝ)).congr_of_eventuallyEq (.of_forall fun w => (Complex.log_im w).symm)
    exact h3.contMDiffAt.comp y ((hf j).1 y)
  have hfθ (j : ℤ) (y : Y) : h (j + 1) y = h j y * Complex.exp (θ j y * Complex.I) := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (f j y)
    rw [(hf j).2, Complex.ofReal_one, one_mul] at h2
    rw [h2, hhf]
  have hθ1 (j : ℤ) (y : Y) : |θ j y| ≤ 2 * (T * a) := by
    have h2 := Complex.angle_le_mul_norm_sub ((hf j).2 y) norm_one
    rw [Complex.angle_one_right (norm_ne_zero_iff.1 (by simp [(hf j).2 y]))] at h2
    refine h2.trans (mul_le_mul ?_ (hf1 j y) (norm_nonneg _) zero_le_two)
    linarith [Real.pi_le_four]
  -- the gauge transformation
  let w (s : ℝ) : ℝ := smoothTransition (2 * s - 1 / 2)
  have hw : ContDiff ℝ ∞ w :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let G (j : ℤ) (p : ℝ × Y) : ℂ :=
    h j p.2 * Complex.exp ((w (p.1 - j) * θ j p.2 : ℝ) * Complex.I)
  have hG (j : ℤ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (G j) := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w (p.1 - j) * θ j p.2 :=
      ((hw.comp (contDiff_id.sub contDiff_const)).contMDiff.comp contMDiff_fst).mul
        ((hθ j).comp contMDiff_snd)
    have h3 : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (s * Complex.I) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) ((hh j).1.comp contMDiff_snd)
      (h3.contMDiff.comp h2)
  have hγ (j : ℤ) (p : ℝ × Y) (hp : p.1 ∈ Ioo (j - 1 / 4 : ℝ) (j + 1)) : G ⌊p.1⌋ p = G j p := by
    rcases le_or_gt (j : ℝ) p.1 with h2 | h2
    · rw [Int.floor_eq_iff.2 ⟨h2, hp.2⟩]
    · have h3 : ⌊p.1⌋ = j - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩
      have h4 : w (p.1 - j) = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have h5 : w (p.1 - (j - 1 : ℤ)) = 1 :=
        smoothTransition.one_of_one_le (by push_cast; linarith [hp.1])
      have h6 := hfθ (j - 1) p.2
      rw [sub_add_cancel] at h6
      simp only [G, h3, h4, h5, one_mul, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
        h6]
  have hI (t : ℝ) : Ioo (⌊t⌋ - 1 / 4 : ℝ) (⌊t⌋ + 1) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t)
  refine ⟨fun p => G ⌊p.1⌋ p, fun p => (hG ⌊p.1⌋ p).congr_of_eventuallyEq ?_, fun j hj r hr q => ?_,
    fun t q => ?_⟩
  · exact (continuousAt_fst.eventually (hI p.1)).mono fun q hq => hγ _ q hq
  · have hθj (y : Y) : θ j y = 0 := by
      have h2 : h j y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hh j).2 y])
      simp only [θ, f, hj, inv_mul_cancel₀ h2, Complex.arg_one]
    rcases hr.2.lt_or_eq with h2 | h2
    · simp only [G, Int.floor_eq_iff.2 ⟨hr.1, h2⟩, hθj, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one]
    · have h3 : ⌊r⌋ = j + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have h4 : w (r - (j + 1 : ℤ)) = 0 :=
        smoothTransition.zero_of_nonpos (by push_cast; linarith)
      simp only [G, h3, h4, hj, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  · set m := ⌊t⌋
    set c := w (t - m)
    have hc0 : 0 ≤ c := smoothTransition.nonneg _
    have hc1 : c ≤ 1 := smoothTransition.le_one _
    have hmt : (m : ℝ) ≤ t := Int.floor_le t
    have hmt' : t < m + 1 := Int.lt_floor_add_one t
    have h2 := h1 m t ⟨by linarith, by linarith⟩ q
    have h3 := h1 (m + 1) t ⟨by push_cast; linarith, by push_cast; linarith⟩ q
    have h4 := gaugeField_mul_exp (he := he) hu0 (hh m) (hθ m) (hfθ m) (z t) q
    have h5 := gaugeField_mul_exp (he := he) hu0 (hh m) (g' := fun q => G m (t, q))
      (f := fun q => c * θ m q) (contMDiff_const.mul (hθ m)) (fun _ => rfl) (z t) q
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (norm_mul _ _).trans (by rw [(hh m).2, Complex.norm_exp_ofReal_mul_I, one_mul])
    · have h6 : (fun s => G ⌊s⌋ (s, q)) =ᶠ[𝓝 t] fun s => G m (s, q) :=
        Filter.mem_of_superset (hI t) fun s hs => hγ m (s, q) hs
      have h7 : HasDerivAt w (deriv smoothTransition (2 * (t - m) - 1 / 2) * 2) (t - m) :=
        (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp _
          (((hasDerivAt_id _).const_mul 2).sub_const _)).congr_deriv (by rw [mul_one])
      have h8 := (((h7.comp_sub_const t m).mul_const (θ m q)).ofReal_comp.mul_const
        Complex.I).cexp.const_mul (h m q)
      have h9 : deriv (fun s => G ⌊s⌋ (s, q)) t = _ := h6.deriv_eq.trans h8.deriv
      have h10 := deriv_smoothTransition_nonneg (2 * (t - m) - 1 / 2)
      have h11 := mul_le_mul (deriv_smoothTransition_le_two (2 * (t - m) - 1 / 2)) (hθ1 m q)
        (abs_nonneg _) zero_le_two
      refine (congrArg norm h9).trans_le ?_
      rw [norm_mul, norm_mul, norm_mul, (hh m).2, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg h10]
      linarith
    · refine (pi_norm_le_iff_of_nonneg hε.le).2 fun k => ?_
      have h6 := (norm_le_pi_norm _ k).trans h2.1
      have h7 := (norm_le_pi_norm _ k).trans h3.1
      have h8 : frameDeriv e k (fun q => c * θ m q) q = c * frameDeriv e k (θ m) q :=
        frameDeriv_const_smul k c ((hθ m).mdifferentiableAt (by simp))
      rw [Pi.sub_apply, h4.1 k, Real.norm_eq_abs] at h7
      rw [Pi.sub_apply, Real.norm_eq_abs] at h6
      rw [Pi.sub_apply, h5.1 k, h8, Real.norm_eq_abs]
      refine le_trans ?_ (show a ≤ ε by linarith)
      set P := (gaugeField he u (h m) (z t)).1 q k
      have h9 : P - 2 * (c * frameDeriv e k (θ m) q) - x.1 q k =
        (1 - c) * (P - x.1 q k) + c * (P - 2 * frameDeriv e k (θ m) q - x.1 q k) := by ring
      rw [h9]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (sub_nonneg.2 hc1)]
      have := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hc1)
      have := mul_le_mul_of_nonneg_left h7 hc0
      linarith
    · refine (norm_sub_le_norm_sub_add_norm_sub _ ((gaugeField he u (h m) (z t)).2 q) _).trans ?_
      set P := (gaugeField he u (h m) (z t)).2 q
      have h7 : P = spinorSMul (direction he u q) 1 P := by simp [spinorSMul]
      have h8 : ‖P‖ ≤ X + 1 := by linarith [norm_sub_norm_le P (x.2 q), hX q trivial, h2.2]
      have h9 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := c * θ m q)
      have h10 : ‖c * θ m q‖ ≤ 2 * (T * a) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans (hθ1 m q)
      rw [mul_comm] at h9
      have h11 := mul_le_mul (h9.trans h10) h8 (norm_nonneg _) (by positivity)
      rw [h5.2]
      nth_rw 2 [h7]
      rw [← Cylinder.spinorSMul_sub_left, Cylinder.norm_spinorSMul_eq
        (direction_sq_add_sq_add_sq he u (hu0 q))]
      linarith [h2.2]

end SeibergWitten.VortexSurface

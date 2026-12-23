/-
The velocity of gauge transformations that keep two solutions in a slice.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions

/-!
# The phase between two solutions

On a closed framed three-manifold the difference of two pairs may be orthogonal to the differentials
of functions, and the scalar product of the spinors may be real.  Then the difference is bounded by
its distance to the orbit of gauge transformations.  If gauge transformations keep two solutions of
the evolution equations in this position, then they change slowly.

## Main results

* `SeibergWitten.VortexSurface.exists_fieldNorm_le_sub_orbitDirection`: the distance to the orbit.
* `SeibergWitten.VortexSurface.exists_integral_sq_le_of_slice`: the velocity of the phase.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- Products with infinitesimal gauge transformations of the zero pair. -/
theorem fieldInner_orbitDirection_zero (v : MonopoleFloer.Field Y) (f : Y → ℝ) :
    fieldInner e v (orbitDirection he u 0 f) =
      ∫ y, -(1 / 2) * ∑ k, v.1 y k * frameDeriv e k f y ∂frameVolume e := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [orbitDirection, Prod.snd_zero, Pi.zero_apply, spinorSMul, zero_mul, smul_zero,
    inner_zero_right, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- Products with infinitesimal gauge transformations by constants. -/
theorem fieldInner_orbitDirection_one (v x : MonopoleFloer.Field Y) :
    fieldInner e v (orbitDirection he u x fun _ => 1) =
      ∫ y, ⟪v.2 y, spinorSMul (direction he u y) Complex.I (x.2 y)⟫ ∂frameVolume e := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h (k : Fin 3) : frameDeriv e k (fun _ : Y => (1 : ℝ)) y = 0 := frameDeriv_fun_const e k 1 y
  simp [orbitDirection, h]

include he in
/-- **Functions up to constants** are bounded by their derivatives. -/
private theorem exists_mean :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∃ m : ℝ,
      ∫ y, (f y - m) ^ 2 ∂frameVolume e ≤ P * ∫ y, ∑ k, frameDeriv e k f y ^ 2 ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨P, hP, h⟩ := exists_integral_sq_le_of_integral_eq_zero he
  refine ⟨P, hP, fun f hf => ⟨(∫ y, f y ∂frameVolume e) / (frameVolume e).real univ, ?_⟩⟩
  have hV : (frameVolume e).real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  set m := (∫ y, f y ∂frameVolume e) / (frameVolume e).real univ with hm
  have h1 (k : Fin 3) (y : Y) : frameDeriv e k (fun y => f y - m) y = frameDeriv e k f y := by
    have h2 := frameDeriv_fun_add (e := e) k (g := fun _ => m) (x := y)
      ((hf.sub (contMDiff_const (c := m))).mdifferentiableAt (by simp) (x := y))
        mdifferentiableAt_const
    simp only [sub_add_cancel, frameDeriv_fun_const, add_zero] at h2
    exact h2.symm
  have h2 := h (fun y => f y - m) (hf.sub contMDiff_const) (by
    rw [integral_sub (integrable_frameVolume he hf.continuous) (integrable_const _), integral_const,
      smul_eq_mul, hm, mul_div_cancel₀ _ hV, sub_self])
  simpa only [h1] using h2

include hu hu0

/-- **Slices are transversal to the gauge orbits.** -/
theorem exists_fieldNorm_le_sub_orbitDirection (Φ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x v : MonopoleFloer.Field Y) (f : Y → ℝ), IsSmoothField x → IsSmoothField v →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → (∀ y, ‖x.2 y‖ ≤ Φ) →
      fieldInner e v (orbitDirection he u 0 f) = 0 →
      fieldInner e v (orbitDirection he u x fun _ => 1) = 0 →
      fieldNorm e 0 v ≤ C * fieldNorm e 0 (v - orbitDirection he u x f) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨P, hP, hP'⟩ := exists_mean (he := he)
  refine ⟨3 + Φ ^ 2 * P, by positivity, fun x v f hx hv hf hΦ h0 h1 => ?_⟩
  obtain ⟨m, hm⟩ := hP' f hf
  have hI {g : Y → ℝ} (hg : Continuous g) := integrable_frameVolume he hg
  have hd (k : Fin 3) : Continuous (frameDeriv e k f) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).continuous
  have hv1 (k : Fin 3) : Continuous fun y => v.1 y k := (continuous_apply k).comp hv.1.continuous
  set w := v - orbitDirection he u x f with hw
  have hws : IsSmoothField w := isSmoothField_sub hv (isSmoothField_orbitDirection hf hn hx)
  set φ : Y → ℍ[ℝ] := fun y => spinorSMul (direction he u y) Complex.I (x.2 y) with hφ
  have hφs : Continuous φ := (contMDiff_spinorSMul hn contMDiff_const hx.2).continuous
  have hφn (y : Y) : ‖φ y‖ ≤ Φ := (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
    Complex.norm_I _).trans_le (hΦ y)
  rw [fieldInner_orbitDirection_zero] at h0
  rw [fieldInner_orbitDirection_one] at h1
  -- the one-form
  have h2 : ∫ y, ∑ k, w.1 y k ^ 2 ∂frameVolume e = ∫ y, ∑ k, v.1 y k ^ 2 ∂frameVolume e +
      4 * ∫ y, ∑ k, frameDeriv e k f y ^ 2 ∂frameVolume e := by
    have h2 : Continuous fun y => ∑ k, v.1 y k ^ 2 := by fun_prop
    have h3 : Continuous fun y => ∑ k, frameDeriv e k f y ^ 2 := by fun_prop
    have h4 : Continuous fun y => ∑ k, v.1 y k * frameDeriv e k f y := by fun_prop
    have h5 : ∫ y, ∑ k, v.1 y k * frameDeriv e k f y ∂frameVolume e = 0 := by
      rw [integral_const_mul] at h0
      linarith
    have h6 (y : Y) : ∑ k, w.1 y k ^ 2 = ∑ k, v.1 y k ^ 2 + 4 * ∑ k, frameDeriv e k f y ^ 2 +
        4 * ∑ k, v.1 y k * frameDeriv e k f y := by
      simp only [hw, orbitDirection, Prod.fst_sub, Pi.sub_apply, Fin.sum_univ_three]
      ring
    simp only [h6]
    have h7 : Continuous fun y => ∑ k, v.1 y k ^ 2 + 4 * ∑ k, frameDeriv e k f y ^ 2 := by fun_prop
    rw [integral_add (hI h7) ((hI h4).const_mul 4), integral_add (hI h2) ((hI h3).const_mul 4),
      integral_const_mul, integral_const_mul, h5, mul_zero, add_zero]
  -- the spinor
  have h3 : ∫ y, ‖v.2 y‖ ^ 2 ∂frameVolume e ≤ 2 * ∫ y, ‖w.2 y‖ ^ 2 ∂frameVolume e +
      2 * Φ ^ 2 * ∫ y, (f y - m) ^ 2 ∂frameVolume e := by
    have h3 : Continuous fun y => ‖v.2 y‖ ^ 2 := hv.2.continuous.norm.pow 2
    have h4 : Continuous fun y => ⟪v.2 y, φ y⟫ := hv.2.continuous.inner hφs
    have h5 : Continuous fun y => ‖w.2 y‖ ^ 2 := hws.2.continuous.norm.pow 2
    have h6 : Continuous fun y => (f y - m) ^ 2 := (hf.continuous.sub continuous_const).pow 2
    have h0 : ∫ y, ‖v.2 y‖ ^ 2 - 2 * m * ⟪v.2 y, φ y⟫ ∂frameVolume e =
        ∫ y, ‖v.2 y‖ ^ 2 ∂frameVolume e := by
      rw [integral_sub (hI h3) ((hI h4).const_mul _), integral_const_mul, h1, mul_zero, sub_zero]
    rw [← h0, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI h5).const_mul 2) ((hI h6).const_mul _)]
    refine integral_mono ((hI h3).sub ((hI h4).const_mul _)) (((hI h5).const_mul 2).add
      ((hI h6).const_mul _)) fun y => ?_
    have h7 : v.2 y - m • φ y = w.2 y + (f y - m) • φ y := by
      simp only [hw, orbitDirection, Prod.snd_sub, Pi.sub_apply, hφ]
      module
    have h8 : ‖v.2 y - m • φ y‖ ^ 2 = ‖v.2 y‖ ^ 2 - 2 * m * ⟪v.2 y, φ y⟫ + m ^ 2 * ‖φ y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h9 : ‖w.2 y + (f y - m) • φ y‖ ^ 2 ≤ 2 * ‖w.2 y‖ ^ 2 + 2 * ‖(f y - m) • φ y‖ ^ 2 := by
      have h9 := norm_add_le (w.2 y) ((f y - m) • φ y)
      nlinarith [sq_nonneg (‖w.2 y‖ - ‖(f y - m) • φ y‖), norm_nonneg (w.2 y + (f y - m) • φ y)]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← h7, h8] at h9
    have h10 : ‖φ y‖ ^ 2 ≤ Φ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφn y) 2
    have h11 := mul_le_mul_of_nonneg_left h10 (sq_nonneg (f y - m))
    have h12 := mul_nonneg (sq_nonneg m) (sq_nonneg ‖φ y‖)
    simp only
    linarith
  have h4 {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) : fieldNorm e 0 v ^ 2 =
      ∫ y, ‖v.2 y‖ ^ 2 ∂frameVolume e + ∫ y, ∑ k, v.1 y k ^ 2 ∂frameVolume e := by
    rw [fieldNorm_zero_sq]
    refine integral_add (hI (hv.2.continuous.norm.pow 2))
      (hI (continuous_finsetSum _ fun k _ => ?_))
    exact ((continuous_apply k).comp hv.1.continuous).pow 2
  have h5 : 0 ≤ ∫ y, ∑ k, frameDeriv e k f y ^ 2 ∂frameVolume e :=
    integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h6 : 0 ≤ ∫ y, ‖w.2 y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  have h7 : 0 ≤ ∫ y, ∑ k, v.1 y k ^ 2 ∂frameVolume e :=
    integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h8 : 0 ≤ fieldNorm e 0 w := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  have h9 := h4 hws
  have h10 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * Φ ^ 2)
  have h11 : ∫ y, ∑ k, frameDeriv e k f y ^ 2 ∂frameVolume e ≤ fieldNorm e 0 w ^ 2 / 4 := by
    linarith
  have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ 2 * Φ ^ 2 * P)
  have h13 : 0 ≤ Φ ^ 2 * P := by positivity
  rw [h4 hv]
  nlinarith [mul_nonneg h13 (sq_nonneg (fieldNorm e 0 w)),
    mul_nonneg (mul_nonneg h13 h13) (sq_nonneg (fieldNorm e 0 w))]


section Velocity

variable {p : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {a : Y → Fin 3 → ℝ}
  {x x' : ℝ → MonopoleFloer.Field Y} {c : Y → ℝ} {t Φ Γ : ℝ} (hp : IsTame he u p)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hx : IsSmoothFamily x) (hx' : IsSmoothFamily x')
  (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c)
  (hxt : timeDeriv 1 x t = -(MonopoleFloer.gradient he u p (x t) + (a, 0)))
  (hxt' : timeDeriv 1 x' t =
    -(MonopoleFloer.gradient he u p (x' t) + (a, 0)) - orbitDirection he u (x' t) c)
  (hΦ : ∀ y, ‖(x t).2 y‖ ≤ Φ ∧ ‖(x' t).2 y‖ ≤ Φ)
include hp ha hx hx' hc hxt hxt' hΦ

/-- The derivatives of the velocity of the phase. -/
private theorem sqrt_integral_le
    (h0 : ∀ s, fieldInner e (x' s - x s) (orbitDirection he u 0 c) = 0)
    (hΓ : fieldNorm e 0 (p (x' t) - p (x t)) ≤ Γ * fieldNorm e 0 (x' t - x t)) :
    √(∫ y, ∑ k, frameDeriv e k c y ^ 2 ∂frameVolume e) ≤
      2 * (4 * Φ + Γ) * fieldNorm e 0 (x' t - x t) := by
  have hn := contMDiff_direction he u hu hu0
  have hz : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hO := isSmoothField_orbitDirection (he := he) hc hn hz
  have hxs := isSmoothField_slice hx t
  have hxs' := isSmoothField_slice hx' t
  have hg {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :=
    isSmoothField_apply (isSmoothMap_gradient (he := he) hn hp.smooth) hy
  have hg0 {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :=
    isSmoothField_apply (isSmoothMap_gradient (he := he) hn isSmoothMap_zero) hy
  set O := orbitDirection he u 0 c with hOdef
  set N := fieldNorm e 0 (x' t - x t)
  -- the velocities have the same product
  have h1 : fieldInner e (timeDeriv 1 x' t) O = fieldInner e (timeDeriv 1 x t) O := by
    have h1 := (hasDerivAt_fieldInner_left he hx' hO t).sub (hasDerivAt_fieldInner_left he hx hO t)
    have h2 : (fun s => fieldInner e (x' s) O) - (fun s => fieldInner e (x s) O) = fun _ => 0 :=
      funext fun s => (fieldInner_sub_left he (isSmoothField_slice hx' s) (isSmoothField_slice hx s)
        hO).symm.trans (h0 s)
    rw [h2] at h1
    exact sub_eq_zero.1 (h1.unique (hasDerivAt_const t 0))
  have hneg (v : MonopoleFloer.Field Y) : fieldInner e (-v) O = -fieldInner e v O := by
    rw [fieldInner_comm, fieldInner_neg_right, fieldInner_comm]
  have hA : IsSmoothField ((a, 0) : MonopoleFloer.Field Y) := ⟨ha, contMDiff_const⟩
  have hOc := isSmoothField_orbitDirection (he := he) hc hn hxs'
  have h2 : fieldInner e (orbitDirection he u (x' t) c) O =
      fieldInner e (MonopoleFloer.gradient he u p (x t)) O -
        fieldInner e (MonopoleFloer.gradient he u p (x' t)) O := by
    have h2 : IsSmoothField (MonopoleFloer.gradient he u p (x' t) + (a, 0)) :=
      ⟨(hg hxs').1.add hA.1, (hg hxs').2.add hA.2⟩
    rw [hxt, hxt', fieldInner_sub_left he ⟨h2.1.neg, h2.2.neg⟩ hOc hO, hneg, hneg,
      fieldInner_add_left he (hg hxs') hA hO, fieldInner_add_left he (hg hxs) hA hO] at h1
    linarith
  -- the curvature does not contribute
  let R (y : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
    (fun q k => -LargeField.spinorVector (direction he u q) (y.2 q) k, 0)
  have h3 {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) : IsSmoothField (R y) ∧
      fieldInner e (MonopoleFloer.gradient he u p y) O =
        fieldInner e (R y) O + fieldInner e (p y) O := by
    have h3 : IsSmoothField ((y.1, 0) : MonopoleFloer.Field Y) := ⟨hy.1, contMDiff_const⟩
    have h4 : (R y).1 = (MonopoleFloer.gradient he u (fun _ => 0) y).1 -
        (MonopoleFloer.gradient he u (fun _ => 0) (y.1, 0)).1 := by
      funext q k
      have h4 : LargeField.spinorVector (direction he u q) 0 k = 0 := by
        simp [LargeField.spinorVector]
      simp [R, MonopoleFloer.gradient, LargeField.two_mul_quadratic_im, h4]
    have h5 : IsSmoothField (R y) := ⟨h4 ▸ (hg0 hy).1.sub (hg0 h3).1, contMDiff_const⟩
    refine ⟨h5, ?_⟩
    have h6 := fieldInner_gradient_zero_orbitDirection (he := he) hc hu hu0 h3
    have h7 : orbitDirection he u (y.1, 0) c = O := rfl
    rw [gradient_eq_add, fieldInner_add_left he (hg0 hy) (isSmoothField_apply hp.smooth hy) hO]
    rw [h7] at h6
    have h8 : fieldInner e (R y) O = fieldInner e (MonopoleFloer.gradient he u (fun _ => 0) y -
        MonopoleFloer.gradient he u (fun _ => 0) (y.1, 0)) O := by
      rw [hOdef, fieldInner_orbitDirection_zero, fieldInner_orbitDirection_zero, h4]
      rfl
    rw [h8, fieldInner_sub_left he (hg0 hy) (hg0 h3) hO, h6, sub_zero]
  set G := ∫ y, ∑ k, frameDeriv e k c y ^ 2 ∂frameVolume e with hG
  have hG0 : 0 ≤ G := integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ (Classical.arbitrary Y)).1
  have h4 : fieldInner e (orbitDirection he u (x' t) c) O = G := by
    rw [hOdef, fieldInner_orbitDirection_zero, hG]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [orbitDirection, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h5 : fieldNorm e 0 O = 2 * √G := by
    refine (sq_eq_sq₀ (show 0 ≤ fieldNorm e 0 O from Real.sqrt_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hG0, fieldNorm_zero_sq, hG, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hOdef, orbitDirection, Prod.snd_zero, Pi.zero_apply, spinorSMul, zero_mul, smul_zero,
      norm_zero, Finset.mul_sum]
    rw [zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hRs : IsSmoothField (R (x t) - R (x' t)) :=
    ⟨(h3 hxs).1.1.sub (h3 hxs').1.1, (h3 hxs).1.2.sub (h3 hxs').1.2⟩
  have hps : IsSmoothField (p (x' t) - p (x t)) :=
    isSmoothField_sub (isSmoothField_apply hp.smooth hxs') (isSmoothField_apply hp.smooth hxs)
  have h6 : fieldNorm e 0 (R (x t) - R (x' t)) ≤ 4 * Φ * N := by
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_const_mul]
    refine integral_mono (integrable_frameVolume he (((hRs.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hRs.1.continuous).pow 2))))
      ((integrable_frameVolume he ((((hxs'.2.sub hxs.2).continuous.norm.pow 2).add
        (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp
          (hxs'.1.sub hxs.1).continuous).pow 2)))).const_mul _) fun y => ?_
    have h6 (k : Fin 3) : ((R (x t) - R (x' t)).1 y k) ^ 2 ≤
        4 * Φ ^ 2 * ‖(x' t).2 y - (x t).2 y‖ ^ 2 := by
      have h6 := VortexLine.abs_spinorVector_sub_spinorVector_le
        (n := direction he u y) (by simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
          direction_sq_add_sq_add_sq he u (hu0 y)) ((x' t).2 y) ((x t).2 y) k
      have h7 := mul_le_mul_of_nonneg_left (add_le_add (hΦ y).2 (hΦ y).1)
        (norm_nonneg ((x' t).2 y - (x t).2 y))
      have h8 : (R (x t) - R (x' t)).1 y k = LargeField.spinorVector (direction he u y)
          ((x' t).2 y) k - LargeField.spinorVector (direction he u y) ((x t).2 y) k := by
        simp only [R, Prod.fst_sub, Pi.sub_apply]
        ring
      rw [h8, ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (h6.trans h7) 2).trans_eq (by ring)
    have h7 : (R (x t) - R (x' t)).2 y = 0 := sub_zero _
    have h8 : 0 ≤ ∑ k, (x' t - x t).1 y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have h9 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h6 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h9
    simp only [h7, norm_zero, Prod.snd_sub, Pi.sub_apply]
    push_cast at h9
    have h10 := mul_nonneg (sq_nonneg Φ) h8
    have h11 := mul_nonneg (sq_nonneg Φ) (sq_nonneg ‖(x' t).2 y - (x t).2 y‖)
    linarith
  have h7 : G ≤ (4 * Φ + Γ) * N * (2 * √G) := by
    have h7 := abs_le.1 (abs_fieldInner_le he hRs hO)
    have h8 := abs_le.1 (abs_fieldInner_le he hps hO)
    have h9 : G = fieldInner e (R (x t) - R (x' t)) O - fieldInner e (p (x' t) - p (x t)) O := by
      rw [← h4, h2, (h3 hxs).2, (h3 hxs').2, fieldInner_sub_left he (h3 hxs).1 (h3 hxs').1 hO,
        fieldInner_sub_left he (isSmoothField_apply hp.smooth hxs')
          (isSmoothField_apply hp.smooth hxs) hO]
      ring
    rw [h5] at h7 h8
    have h10 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ 2 * √G)
    have h11 := mul_le_mul_of_nonneg_right hΓ (by positivity : 0 ≤ 2 * √G)
    linarith [h7.2, h8.1]
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hΓN : 0 ≤ Γ * N := (Real.sqrt_nonneg _).trans hΓ
  rcases hG0.eq_or_lt with h8 | h8
  · rw [← h8, Real.sqrt_zero]
    linarith [mul_nonneg hΦ0 hN]
  · have h9 := Real.sqrt_pos.2 h8
    rw [← Real.mul_self_sqrt hG0] at h7
    refine le_of_mul_le_mul_right ?_ h9
    rw [Real.sqrt_mul_self h9.le] at h7
    linarith

omit ha hΦ [ConnectedSpace Y] in
/-- The mean of the velocity of the phase. -/
private theorem abs_integral_le
    (h0 : ∀ s, fieldInner e (x' s) (orbitDirection he u (x s) fun _ => 1) = 0)
    (hΓ : fieldNorm e 0 (MonopoleFloer.gradient he u p (x t)) ≤ Γ ∧
      fieldNorm e 0 (MonopoleFloer.gradient he u p (x' t)) ≤ Γ) :
    |∫ y, c y * ⟪(x' t).2 y, (x t).2 y⟫ ∂frameVolume e| ≤
      2 * Γ * fieldNorm e 0 (x' t - x t) := by
  have hn := contMDiff_direction he u hu hu0
  have hxs := isSmoothField_slice hx t
  have hxs' := isSmoothField_slice hx' t
  have hg {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :=
    isSmoothField_apply (isSmoothMap_gradient (he := he) hn hp.smooth) hy
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : Y => (1 : ℝ) := contMDiff_const
  let J (φ : Y → ℍ[ℝ]) (y : Y) : ℍ[ℝ] := spinorSMul (direction he u y) Complex.I (φ y)
  have hJ {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (J φ) := contMDiff_spinorSMul hn contMDiff_const hφ
  let w (s : ℝ) : MonopoleFloer.Field Y := (0, J (x s).2)
  have hw : IsSmoothFamily w := by
    refine ⟨contMDiff_const, ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ]) (n := ∞)).neg.contMDiff.comp
      (hx.2.prodMk_space ((imQCLM.contMDiff.comp hn).comp contMDiff_snd))).congr fun q => ?_⟩
    exact SeibergWitten.spinorSMul_I _ _
  have h2 : timeDeriv 1 w t = (0, J (timeDeriv 1 x t).2) := by
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => deriv_const _ _) (funext fun y => ?_)
    exact ((hasDerivAt_timeDeriv hx t y).2.mul_const _).deriv
  have h3 : fieldInner e (timeDeriv 1 x' t) (w t) + fieldInner e (x' t) (timeDeriv 1 w t) = 0 := by
    have h3 := hasDerivAt_fieldInner_path he hx' hw t
    have h4 : (fun s => fieldInner e (x' s) (w s)) = fun _ => 0 := funext fun s => by
      rw [← h0 s, fieldInner_orbitDirection_one]
      simp [fieldInner, w, J]
    rw [h4] at h3
    exact h3.unique (hasDerivAt_const t 0)
  set A := MonopoleFloer.gradient he u p (x' t)
  set B := MonopoleFloer.gradient he u p (x t)
  have hI {f g : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) : Integrable (fun y => ⟪f y, g y⟫) (frameVolume e) :=
    integrable_frameVolume he (hf.continuous.inner hg.continuous)
  have hinner (y : Y) (a b : ℍ[ℝ]) : ⟪spinorSMul (direction he u y) Complex.I a,
      spinorSMul (direction he u y) Complex.I b⟫ = ⟪a, b⟫ :=
    inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I a b
  -- the derivative of the condition
  have h4 : ∫ y, c y * ⟪(x' t).2 y, (x t).2 y⟫ ∂frameVolume e =
      ∫ y, ⟪B.2 y, J (x' t).2 y⟫ ∂frameVolume e - ∫ y, ⟪A.2 y, J (x t).2 y⟫ ∂frameVolume e := by
    have h4 : Continuous fun y => c y * ⟪(x' t).2 y, (x t).2 y⟫ :=
      hc.continuous.mul (hxs'.2.continuous.inner hxs.2.continuous)
    have h5 (y : Y) : ⟪(timeDeriv 1 x' t).2 y, (w t).2 y⟫ + ⟪(x' t).2 y, (timeDeriv 1 w t).2 y⟫ =
        ⟪B.2 y, J (x' t).2 y⟫ - ⟪A.2 y, J (x t).2 y⟫ - c y * ⟪(x' t).2 y, (x t).2 y⟫ := by
      have h6 : (timeDeriv 1 x' t).2 y = -A.2 y - c y • J (x' t).2 y := by
        rw [hxt']
        simp [orbitDirection, J, A]
      have h7 : (timeDeriv 1 x t).2 y = -B.2 y := by
        rw [hxt]
        simp [B]
      have h8 := hinner y ((x' t).2 y) (J (B.2) y)
      have h9 : (timeDeriv 1 w t).2 y = -J B.2 y := by
        rw [h2]
        simp only [J, h7]
        exact neg_mul _ _
      rw [show spinorSMul (direction he u y) Complex.I (J B.2 y) = -B.2 y from
        spinorSMul_I_I (direction_sq_add_sq_add_sq he u (hu0 y)) _, inner_neg_right] at h8
      rw [h6, h9, inner_sub_left, inner_neg_left, inner_smul_left, inner_neg_right, ← h8,
        hinner, real_inner_comm (B.2 y)]
      simp only [conj_trivial, J]
      ring
    have h6 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hx' 1) t
    have h7 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) t
    have h8 : (timeDeriv 1 w t).1 = 0 := by rw [h2]
    have h9 := hI (isSmoothField_apply (isSmoothMap_gradient (he := he) hn hp.smooth) hxs).2
      (hJ hxs'.2)
    have h10 := hI (isSmoothField_apply (isSmoothMap_gradient (he := he) hn hp.smooth) hxs').2
      (hJ hxs.2)
    have h11 : fieldInner e (timeDeriv 1 x' t) (w t) + fieldInner e (x' t) (timeDeriv 1 w t) =
        ∫ y, (⟪B.2 y, J (x' t).2 y⟫ - ⟪A.2 y, J (x t).2 y⟫) - c y * ⟪(x' t).2 y, (x t).2 y⟫
          ∂frameVolume e := by
      simp only [← h5]
      rw [integral_add (hI h6.2 (hJ hxs.2)) (hI hxs'.2 h7.2)]
      simp [fieldInner, w, h8]
    have h12 : Integrable (fun y => ⟪B.2 y, J (x' t).2 y⟫ - ⟪A.2 y, J (x t).2 y⟫) (frameVolume e) :=
      h9.sub h10
    rw [h3, integral_sub h12 (integrable_frameVolume he h4), integral_sub h9 h10] at h11
    linarith
  -- the gradients are orthogonal to the orbits
  set v := x' t - x t with hv
  have hvs : IsSmoothField v := isSmoothField_sub hxs' hxs
  have hA := isSmoothField_apply (isSmoothMap_gradient (he := he) hn hp.smooth) hxs'
  have hB := isSmoothField_apply (isSmoothMap_gradient (he := he) hn hp.smooth) hxs
  have hJv : IsSmoothField ((0, J v.2) : MonopoleFloer.Field Y) := ⟨contMDiff_const, hJ hvs.2⟩
  have h5 (y : MonopoleFloer.Field Y) (hy : IsSmoothField y) : fieldInner e y (0, J v.2) =
      ∫ q, ⟪y.2 q, J (x' t).2 q⟫ ∂frameVolume e - ∫ q, ⟪y.2 q, J (x t).2 q⟫ ∂frameVolume e := by
    rw [← integral_sub (hI hy.2 (hJ hxs'.2)) (hI hy.2 (hJ hxs.2))]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h6 : J v.2 q = J (x' t).2 q - J (x t).2 q := sub_mul _ _ _
    simp [h6, inner_sub_right]
  have h6 : ∫ q, ⟪A.2 q, J (x' t).2 q⟫ ∂frameVolume e = 0 := by
    rw [← fieldInner_gradient_orbitDirection h1 hu hu0 hp hxs', fieldInner_orbitDirection_one]
  have h7 : ∫ q, ⟪B.2 q, J (x t).2 q⟫ ∂frameVolume e = 0 := by
    rw [← fieldInner_gradient_orbitDirection h1 hu hu0 hp hxs, fieldInner_orbitDirection_one]
  have h8 := h5 A hA
  have h9 := h5 B hB
  rw [h6, zero_sub] at h8
  rw [h7, sub_zero] at h9
  rw [h4, ← h9, sub_eq_add_neg, ← h8]
  have h10 : fieldNorm e 0 (0, J v.2) ≤ fieldNorm e 0 v := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [fieldNorm_zero_sq, fieldNorm_zero_sq]
    refine integral_mono (integrable_frameVolume he ((hJv.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hJv.1.continuous).pow 2)))
      (integrable_frameVolume he ((hvs.2.continuous.norm.pow 2).add
        (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp
          hvs.1.continuous).pow 2))) fun y => ?_
    have h11 : ‖J v.2 y‖ = ‖v.2 y‖ :=
      norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I _
    have h12 : 0 ≤ ∑ k, v.1 y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    simp [h11, h12]
  have h11 : 0 ≤ fieldNorm e 0 (0, J v.2) := Real.sqrt_nonneg _
  have h12 := (abs_fieldInner_le he hA hJv).trans (mul_le_mul hΓ.2 h10 h11
    ((Real.sqrt_nonneg _).trans hΓ.2))
  have h13 := (abs_fieldInner_le he hB hJv).trans (mul_le_mul hΓ.1 h10 h11
    ((Real.sqrt_nonneg _).trans hΓ.1))
  refine (abs_add_le _ _).trans ?_
  linarith

end Velocity

/-- **The velocity of the phase is small** if it keeps two solutions near each other in a slice. -/
theorem exists_integral_sq_le_of_slice {κ : ℝ} (hκ : 0 < κ) (Φ Γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (a : Y → Fin 3 → ℝ)
      (x x' : ℝ → MonopoleFloer.Field Y) (c : Y → ℝ) (t : ℝ), IsTame he u p →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → IsSmoothFamily x → IsSmoothFamily x' →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c →
      timeDeriv 1 x t = -(MonopoleFloer.gradient he u p (x t) + (a, 0)) →
      timeDeriv 1 x' t =
        -(MonopoleFloer.gradient he u p (x' t) + (a, 0)) - orbitDirection he u (x' t) c →
      (∀ y, ‖(x t).2 y‖ ≤ Φ ∧ ‖(x' t).2 y‖ ≤ Φ) →
      (∀ s, fieldInner e (x' s - x s) (orbitDirection he u 0 c) = 0) →
      (∀ s, fieldInner e (x' s) (orbitDirection he u (x s) fun _ => 1) = 0) →
      κ ≤ ∫ y, ⟪(x' t).2 y, (x t).2 y⟫ ∂frameVolume e →
      fieldNorm e 0 (p (x' t) - p (x t)) ≤ Γ * fieldNorm e 0 (x' t - x t) →
      fieldNorm e 0 (MonopoleFloer.gradient he u p (x t)) ≤ Γ ∧
        fieldNorm e 0 (MonopoleFloer.gradient he u p (x' t)) ≤ Γ →
      ∫ y, c y ^ 2 ∂frameVolume e ≤ C * fieldNorm e 0 (x' t - x t) ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨P, hP, hP'⟩ := exists_mean (he := he)
  set V := (frameVolume e).real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set D := 2 * (4 * Φ + Γ) with hD
  set M := (2 * Γ + Φ ^ 2 * √(V * P) * D) / κ with hM
  refine ⟨2 * P * D ^ 2 + 2 * M ^ 2 * V, by positivity,
    fun p a x x' c t hp ha hx hx' hc hxt hxt' hΦ h1 h2 hκ' hΓ hΓ' => ?_⟩
  obtain ⟨m, hm⟩ := hP' c hc
  have h3 := sqrt_integral_le hu hu0 hp ha hx hx' hc hxt hxt' hΦ h1 hΓ
  have h4 := abs_integral_le hu hu0 hp hx hx' hc hxt hxt' h2 hΓ'
  have hxs := isSmoothField_slice hx t
  have hxs' := isSmoothField_slice hx' t
  set N := fieldNorm e 0 (x' t - x t)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ (Classical.arbitrary Y)).1
  have hΓ0 : 0 ≤ Γ := (Real.sqrt_nonneg _).trans hΓ'.1
  have hD0 : 0 ≤ D := by positivity
  have hM0 : 0 ≤ M := by positivity
  set G := ∫ y, ∑ k, frameDeriv e k c y ^ 2 ∂frameVolume e
  have hG : G ≤ (D * N) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h3
  set Q := ∫ y, (c y - m) ^ 2 ∂frameVolume e
  have hQ0 : 0 ≤ Q := integral_nonneg fun y => sq_nonneg _
  have hQ : Q ≤ P * (D * N) ^ 2 := hm.trans (mul_le_mul_of_nonneg_left hG hP)
  set s : Y → ℝ := fun y => ⟪(x' t).2 y, (x t).2 y⟫ with hs
  have hsc : Continuous s := hxs'.2.continuous.inner hxs.2.continuous
  have hsΦ (y : Y) : |s y| ≤ Φ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul (hΦ y).2 (hΦ y).1 (norm_nonneg _) hΦ0
  have hI {f : Y → ℝ} (hf : Continuous f) := integrable_frameVolume he hf
  -- the constant part
  have hcm : Continuous fun y => c y - m := hc.continuous.sub continuous_const
  have i1 : Integrable (fun y => (c y - m) * s y) (frameVolume e) := hI (hcm.mul hsc)
  have i2 : Integrable (fun y => (c y - m) ^ 2) (frameVolume e) := hI (hcm.pow 2)
  have h5 : |∫ y, (c y - m) * s y ∂frameVolume e| ≤ Φ ^ 2 * √(V * P) * D * N := by
    have h5 : √(∫ y, s y ^ 2 ∂frameVolume e) ≤ Φ ^ 2 * √V := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hV0, mul_comm, hV, ← smul_eq_mul, ← integral_const]
      exact integral_mono (hI (hsc.pow 2)) (integrable_const _) fun y =>
        sq_le_sq' (by linarith [(abs_le.1 (hsΦ y)).1]) (abs_le.1 (hsΦ y)).2
    have h6 : √Q ≤ √P * (D * N) := by
      refine (Real.sqrt_le_sqrt hQ).trans_eq ?_
      rw [Real.sqrt_mul hP, Real.sqrt_sq (by positivity)]
    have h7 : √Q * √(∫ y, s y ^ 2 ∂frameVolume e) ≤ Φ ^ 2 * √(V * P) * D * N := by
      refine (mul_le_mul h6 h5 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.sqrt_mul hV0]
      ring
    have h8 {f : Y → ℝ} (hf : Continuous f) : MemLp f 2 (frameVolume e) :=
      hf.memLp_of_hasCompactSupport (.of_compactSpace _)
    refine abs_le'.2 ⟨(integral_mul_le_sqrt_mul_sqrt (h8 hcm) (h8 hsc)).trans h7, ?_⟩
    rw [← integral_neg]
    have h9 := integral_mul_le_sqrt_mul_sqrt (f := fun y => -(c y - m)) (h8 hcm.neg) (h8 hsc)
    simp only [neg_sq, neg_mul] at h9
    exact h9.trans h7
  have h6 : |m| ≤ M * N := by
    have h6 : ∫ y, c y * s y ∂frameVolume e =
        ∫ y, (c y - m) * s y ∂frameVolume e + m * ∫ y, s y ∂frameVolume e := by
      rw [← integral_const_mul, ← integral_add i1 ((hI hsc).const_mul m)]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    have h7 : |m * ∫ y, s y ∂frameVolume e| ≤ 2 * Γ * N + Φ ^ 2 * √(V * P) * D * N := by
      rw [← sub_eq_iff_eq_add'] at h6
      rw [← h6]
      exact (abs_sub _ _).trans (add_le_add h4 h5)
    rw [abs_mul] at h7
    have h8 := mul_le_mul_of_nonneg_left (hκ'.trans (le_abs_self _)) (abs_nonneg m)
    rw [hM, div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  have h7 : ∫ y, c y ^ 2 ∂frameVolume e ≤ 2 * Q + 2 * m ^ 2 * V := by
    have h7 : 2 * m ^ 2 * V = ∫ _, 2 * m ^ 2 ∂frameVolume e := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [h7, ← integral_const_mul, ← integral_add (i2.const_mul 2) (integrable_const _)]
    refine integral_mono (hI (hc.continuous.pow 2)) ((i2.const_mul 2).add
      (integrable_const _)) fun y => ?_
    simp only
    nlinarith [sq_nonneg (c y - 2 * m)]
  have h8 : m ^ 2 ≤ (M * N) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h6).1]) (abs_le.1 h6).2
  have h9 := mul_le_mul_of_nonneg_right h8 hV0
  linarith

end SeibergWitten.VortexSurface

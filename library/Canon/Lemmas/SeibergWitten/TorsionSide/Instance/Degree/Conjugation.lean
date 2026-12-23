/-
The integral of the degree under a conjugation whose one-form is square integrable.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel
import Canon.Lemmas.SeibergWitten.Cylinder.NeckRemainder
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Conjugation and the integral of the degree

When `g` conjugates the direction of one field of a datum to that of another, the difference of
the pulled back area forms is the exterior derivative of the one-form `θ` of `g`.  Cut `θ` off
along the ends: the integral against a closed horizontal form is the flux across the band of the
cut-off, and the bands have one volume, as the field along the ends has no divergence.  So the
flux tends to zero when `θ` is square integrable.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.integral_deriv_bandCut`: the bands have one
  volume.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.integral_areaComponent_sub_eq_zero`: the
  difference has integral zero against the forms of the coordinate maps.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

/-- The cut-off across the band from `r` to `r + 1`. -/
def bandCut (r t : ℝ) : ℝ :=
  Real.smoothTransition (r + 1 - t)

theorem contDiff_bandCut (r : ℝ) : ContDiff ℝ ∞ (bandCut r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem bandCut_eq_one {r t : ℝ} (h : t ≤ r) : bandCut r t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem bandCut_eq_zero {r t : ℝ} (h : r + 1 ≤ t) : bandCut r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_bandCut (r t : ℝ) :
    deriv (bandCut r) t = -deriv Real.smoothTransition (r + 1 - t) := by
  unfold bandCut
  rw [deriv_comp_const_sub]

theorem deriv_bandCut_nonpos (r t : ℝ) : deriv (bandCut r) t ≤ 0 := by
  rw [deriv_bandCut]
  exact neg_nonpos.2 Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_bandCut_eq_zero_of_lt {r t : ℝ} (h : t < r) : deriv (bandCut r) t = 0 := by
  have he : bandCut r =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds h] with s hs using bandCut_eq_one hs.le
  rw [he.deriv_eq, deriv_const]

/-- The derivatives of all cut-offs have one bound. -/
theorem exists_abs_deriv_bandCut_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ r t, |deriv (bandCut r) t| ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨L, (norm_nonneg _).trans (hL 0 (left_mem_Icc.2 zero_le_one)), fun r t => ?_⟩
  rw [deriv_bandCut, abs_neg]
  by_cases h : r + 1 - t ∈ Icc (0 : ℝ) 1
  · exact hL _ h
  · have h0 : deriv Real.smoothTransition (r + 1 - t) = 0 := by
      rcases not_and_or.1 h with h | h
      · have he : Real.smoothTransition =ᶠ[𝓝 (r + 1 - t)] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [he.deriv_eq, deriv_const]
      · have he : Real.smoothTransition =ᶠ[𝓝 (r + 1 - t)] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [he.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact (norm_nonneg _).trans (hL 0 (left_mem_Icc.2 zero_le_one))

namespace PreData

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- The last field has no divergence on the ends. -/
theorem frameDivergence_two {x : P.carrier} (hx : 0 < d.exhaustion x) :
    frameDivergence d.isFrame 2 x = 0 := by
  have h := d.isRotatedFlatRegion.isTurningRegion
    (contMDiff_direction d.isFrame d.endField d.isEndField.contMDiff d.isEndField.ne_zero)
  have h00 := structureFunction_swap d.isFrame 0 2 0 x
  have h11 := structureFunction_swap d.isFrame 1 2 1 x
  have h22 := structureFunction_swap d.isFrame 2 2 2 x
  rw [h.structureFunction_zero_two x hx] at h00
  rw [h.structureFunction_one_two x hx] at h11
  simp only [frameDivergence, Fin.sum_univ_three]
  rw [h.structureFunction_zero_two x hx, h.structureFunction_one_two x hx]
  linarith

/-- The derivative of a function of the exhaustion. -/
theorem frameDeriv_comp_exhaustion {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (i : Fin 3)
    (x : P.carrier) :
    frameDeriv d.frame i (φ ∘ d.exhaustion) x =
      deriv φ (d.exhaustion x) * frameDeriv d.frame i d.exhaustion x := by
  have hd := d.contMDiff_exhaustion.mdifferentiableAt (x := x) (by simp)
  unfold frameDeriv
  rw [mfderiv_comp x (hφ _).mdifferentiableAt hd, mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
  exact (mul_comm _ _).trans rfl

theorem hasCompactSupport_comp_exhaustion {φ : ℝ → ℝ} {R : ℝ} (hφ : ∀ t, R < t → φ t = 0) :
    HasCompactSupport (φ ∘ d.exhaustion) :=
  HasCompactSupport.intro (d.isCompact_le R) fun _ hx => hφ _ (not_le.1 hx)

/-- A cut-off and its derivative have compact support. -/
theorem integrable_deriv_bandCut (r : ℝ) :
    Integrable (fun x => deriv (bandCut r) (d.exhaustion x)) (frameVolume d.frame) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  refine (((contDiff_bandCut r).continuous_deriv (by simp)).comp
    d.contMDiff_exhaustion.continuous).integrable_of_hasCompactSupport
      (d.hasCompactSupport_comp_exhaustion (R := r + 1) fun t ht => ?_)
  have he : bandCut r =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using bandCut_eq_zero hs.le
  rw [he.deriv_eq, deriv_const]

/-- **The bands along the ends have one volume**, weighted by the cut-off. -/
theorem integral_deriv_bandCut {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∫ x, deriv (bandCut r) (d.exhaustion x) ∂frameVolume d.frame =
      ∫ x, deriv (bandCut s) (d.exhaustion x) ∂frameVolume d.frame := by
  set G : ℝ → ℝ := bandCut r - bandCut s with hG
  have hGs : ContDiff ℝ ∞ G := (contDiff_bandCut r).sub (contDiff_bandCut s)
  have hG0 : ∀ t, max r s + 1 < t → G t = 0 := fun t ht => by
    simp only [hG, Pi.sub_apply]
    rw [bandCut_eq_zero (by have := le_max_left r s; linarith),
      bandCut_eq_zero (by have := le_max_right r s; linarith), sub_zero]
  have hG1 : ∀ t, t ≤ 1 → G t = 0 := fun t ht => by
    simp only [hG, Pi.sub_apply]
    rw [bandCut_eq_one (ht.trans hr), bandCut_eq_one (ht.trans hs), sub_self]
  have hdiv := integral_frameDeriv_add_frameDivergence_smul d.isFrame 2
    (h := G ∘ d.exhaustion) ((hGs.comp_contMDiff d.contMDiff_exhaustion).of_le (by simp))
    (d.hasCompactSupport_comp_exhaustion hG0)
  have hpt : ∀ x, frameDeriv d.frame 2 (G ∘ d.exhaustion) x +
      frameDivergence d.isFrame 2 x • (G ∘ d.exhaustion) x =
      deriv (bandCut r) (d.exhaustion x) - deriv (bandCut s) (d.exhaustion x) := fun x => by
    have hder : deriv G (d.exhaustion x) =
        deriv (bandCut r) (d.exhaustion x) - deriv (bandCut s) (d.exhaustion x) :=
      deriv_sub ((contDiff_bandCut r).differentiable (by simp) _)
        ((contDiff_bandCut s).differentiable (by simp) _)
    rw [d.frameDeriv_comp_exhaustion (hGs.differentiable (by simp)), hder]
    by_cases hx : 0 < d.exhaustion x
    · rw [d.frameDivergence_two hx, d.frameDeriv_exhaustion hx]
      simp
    · rw [deriv_bandCut_eq_zero_of_lt (r := r) (by linarith),
        deriv_bandCut_eq_zero_of_lt (r := s) (by linarith)]
      rw [Function.comp_apply, hG1 _ (by linarith)]
      simp
  simp only [hpt] at hdiv
  rw [integral_sub (d.integrable_deriv_bandCut r) (d.integrable_deriv_bandCut s)] at hdiv
  linarith

/-- The component of a coordinate form along a field of the frame. -/
def angularComponent (j : Fin n) (k : Fin 3) (x : P.carrier) : ℝ :=
  angularForm (𝓡 3) (d.circleMap j) x fun _ => d.frame k x

theorem contMDiff_angularComponent (j : Fin n) (k : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (d.angularComponent j k) :=
  contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) k

/-- On the ends the coordinate forms are horizontal and bounded. -/
theorem exists_angularComponent_bound (j : Fin n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < d.exhaustion x →
    d.angularComponent j 2 x = 0 ∧ ∀ k, |d.angularComponent j k x| ≤ C := by
  choose a ha2 ha using fun i => d.exists_angularForm_eq i j
  refine ⟨∑ i, (|a i 0| + |a i 1|), Finset.sum_nonneg fun i _ => by positivity, fun x hx => ?_⟩
  obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq hx
  set x := P.endMap i (d.endCoord i) y
  set m := direction d.isFrame d.endField x
  set A : TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    ContinuousLinearMap.comp
      (ContinuousLinearMap.id ℝ ℝ)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
        (angularForm (𝓡 3) (d.circleMap j) x))
  have hA : ∀ v, A v = angularForm (𝓡 3) (d.circleMap j) x fun _ => v := fun v => rfl
  have h2 := d.direction_two x hx
  have hn : m 0 ^ 2 + m 1 ^ 2 = 1 := by
    have := d.isRotatedFlatRegion.sum_direction_sq _ hx
    rw [Fin.sum_univ_three, h2] at this
    simpa using this
  have hk : ∀ k, ∑ l, axisTurn m k l * A (d.frame l x) = a i k := fun k => by
    rw [← ha i y hy k, ← hA]
    simp only [flatField, map_sum, map_smul, smul_eq_mul]
    rfl
  have h0 := hk 0
  have h1 := hk 1
  have h2' := hk 2
  simp [axisTurn, Fin.sum_univ_three] at h0 h1 h2'
  rw [ha2] at h2'
  have e0 : A (d.frame 0 x) = m 0 * a i 0 - m 1 * a i 1 := by
    linear_combination m 0 * h0 - m 1 * h1 - A (d.frame 0 x) * hn
  have e1 : A (d.frame 1 x) = m 1 * a i 0 + m 0 * a i 1 := by
    linear_combination m 1 * h0 + m 0 * h1 - A (d.frame 1 x) * hn
  have hm : |m 0| ≤ 1 ∧ |m 1| ≤ 1 :=
    ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith),
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith)⟩
  have hle : |a i 0| + |a i 1| ≤ ∑ i, (|a i 0| + |a i 1|) :=
    Finset.single_le_sum (f := fun i => |a i 0| + |a i 1|) (fun i _ => by positivity)
      (Finset.mem_univ i)
  refine ⟨(hA _).symm.trans h2', fun k => ?_⟩
  show |angularForm (𝓡 3) (d.circleMap j) x fun _ => d.frame k x| ≤ _
  rw [← hA]
  refine le_trans ?_ hle
  fin_cases k
  · show |A (d.frame 0 x)| ≤ _
    rw [e0]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_left (abs_nonneg _) (by simp [hm])
  · show |A (d.frame 1 x)| ≤ _
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_left (abs_nonneg _) (by simp [hm])
  · show |A (d.frame 2 x)| ≤ _
    rw [h2', abs_zero]
    positivity

/-- **A closed horizontal form has no flux against a square integrable one-form** whose exterior
derivative has compact support. -/
theorem integral_angularComponent_mul_frameCurl_eq_zero (j : Fin n) {θ : P.carrier → Fin 3 → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ) (hθL : MemLp θ 2 (frameVolume d.frame))
    {R₀ : ℝ} (hsupp : ∀ x, R₀ < d.exhaustion x →
      ∀ k, frameCurl d.isFrame (fun i y => θ y i) k x = 0) :
    ∫ x, ∑ k, d.angularComponent j k x * frameCurl d.isFrame (fun i y => θ y i) k x
      ∂frameVolume d.frame = 0 := by
  set μ := frameVolume d.frame
  set D := ∫ x, ∑ k, d.angularComponent j k x * frameCurl d.isFrame (fun i y => θ y i) k x ∂μ
  set η : P.carrier → Fin 3 → ℝ := fun x k => d.angularComponent j k x
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η :=
    contMDiff_pi_space.2 (d.contMDiff_angularComponent j)
  have hcl : ∀ k x, frameCurl d.isFrame (fun i y => η y i) k x = 0 :=
    frameCurl_angularForm d.isFrame (d.contMDiff_circleMap j)
      (d.isWindingHom_circleMap j).2.1
  obtain ⟨C, hC, hCb⟩ := d.exists_angularComponent_bound j
  obtain ⟨L, hL, hLb⟩ := exists_abs_deriv_bandCut_le
  have hsq : Integrable (fun x => ‖θ x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hθL.1).1 hθL
  set B := ∫ x, -deriv (bandCut 1) (d.exhaustion x) ∂μ
  have hB : 0 ≤ B := integral_nonneg fun x => neg_nonneg.2 (deriv_bandCut_nonpos _ _)
  -- the flux across a band
  have hflux : ∀ r : ℝ, R₀ ≤ r → 1 ≤ r → ∀ ε > 0,
      |D| ≤ 2 * C * (ε * B + L / (4 * ε) * ∫ x in {x | r ≤ d.exhaustion x}, ‖θ x‖ ^ 2 ∂μ) := by
    intro r hr hr1 ε hε
    set χ : P.carrier → ℝ := bandCut r ∘ d.exhaustion
    have hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ :=
      (contDiff_bandCut r).comp_contMDiff d.contMDiff_exhaustion
    have hχc : HasCompactSupport χ :=
      d.hasCompactSupport_comp_exhaustion (R := r + 1) fun t ht => bandCut_eq_zero ht.le
    set c : P.carrier → Fin 3 → ℝ := fun y i => χ y * θ y i
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c :=
      contMDiff_pi_space.2 fun i => hχ.mul (contMDiff_pi_space.1 hθ i)
    have hcs : HasCompactSupport c := hχc.mono' fun x hx => subset_tsupport χ fun h0 => hx
      (funext fun i => by simp [c, h0])
    have h0 := integral_sum_mul_frameCurl_of_hasCompactSupport (he := d.isFrame) hη hc hcs
    simp only [hcl, mul_zero, Finset.sum_const_zero, integral_zero] at h0
    set F : P.carrier → ℝ := fun x =>
      deriv (bandCut r) (d.exhaustion x) *
        (d.angularComponent j 1 x * θ x 0 - d.angularComponent j 0 x * θ x 1)
    have hpt : ∀ x, ∑ k, η x k * frameCurl d.isFrame (fun i y => c y i) k x =
        ∑ k, d.angularComponent j k x * frameCurl d.isFrame (fun i y => θ y i) k x + F x := by
      intro x
      have hexp : ∀ k, frameCurl d.isFrame (fun i y => χ y * θ y i) k x =
          χ x * frameCurl d.isFrame (fun i y => θ y i) k x +
            (frameDeriv d.frame (k + 1) χ x * θ x (k + 2) -
              frameDeriv d.frame (k + 2) χ x * θ x (k + 1)) := fun k =>
        HeegaardFloer.frameCurl_mul d.isFrame (ρ := χ)
        (μ := fun i y => θ y i) (x := x) (hχ.mdifferentiableAt (by simp))
        (fun l => (contMDiff_pi_space.1 hθ l).mdifferentiableAt (by simp)) k
      show ∑ k, d.angularComponent j k x *
        frameCurl d.isFrame (fun i y => χ y * θ y i) k x = _
      rw [Finset.sum_congr rfl fun k _ => congrArg (d.angularComponent j k x * ·) (hexp k)]
      simp only [show χ = bandCut r ∘ d.exhaustion from rfl,
        d.frameDeriv_comp_exhaustion ((contDiff_bandCut r).differentiable (by simp))]
      have hχone : ∀ k, bandCut r (d.exhaustion x) *
          frameCurl d.isFrame (fun i y => θ y i) k x =
          frameCurl d.isFrame (fun i y => θ y i) k x := fun k => by
        by_cases h : d.exhaustion x ≤ r
        · rw [bandCut_eq_one h, one_mul]
        · rw [hsupp x (hr.trans_lt (not_le.1 h)), mul_zero]
      simp only [Function.comp_apply, mul_add, hχone, Finset.sum_add_distrib]
      congr 1
      by_cases hx : 0 < d.exhaustion x
      · simp only [F, Fin.sum_univ_three, d.frameDeriv_exhaustion hx, (hCb x hx).1]
        have e11 : (1 : Fin 3) + 1 = 2 := rfl
        have e12 : (1 : Fin 3) + 2 = 0 := rfl
        have e01 : (0 : Fin 3) + 1 = 1 := rfl
        have e02 : (0 : Fin 3) + 2 = 2 := rfl
        have e21 : (2 : Fin 3) + 1 = 0 := rfl
        have e22 : (2 : Fin 3) + 2 = 1 := rfl
        simp [e01, e02, e11, e12, e21, e22]
        ring
      · simp [F, deriv_bandCut_eq_zero_of_lt (r := r) (t := d.exhaustion x) (by linarith)]
    have := isLocallyFiniteMeasure_frameVolume d.isFrame
    have hFc : Continuous F :=
      (((contDiff_bandCut r).continuous_deriv (by simp)).comp d.contMDiff_exhaustion.continuous).mul
        (((d.contMDiff_angularComponent j 1).continuous.mul
          ((continuous_apply 0).comp hθ.continuous)).sub
          ((d.contMDiff_angularComponent j 0).continuous.mul
            ((continuous_apply 1).comp hθ.continuous)))
    have hFi : Integrable F μ := hFc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (d.isCompact_le (r + 1)) fun x hx => by
        have hz : deriv (bandCut r) (d.exhaustion x) = 0 := by
          have he : bandCut r =ᶠ[𝓝 (d.exhaustion x)] fun _ => 0 := by
            filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with s hs using bandCut_eq_zero hs.le
          rw [he.deriv_eq, deriv_const]
        simp [F, hz])
    have hcurl : ∀ k, Continuous fun x => frameCurl d.isFrame (fun i y => θ y i) k x := fun k =>
      (continuous_apply k).comp
        (Manifold.FrameHodge.contMDiff_frameCurl_pi d.isFrame hθ).continuous
    have hDi : Integrable (fun x => ∑ k, d.angularComponent j k x *
        frameCurl d.isFrame (fun i y => θ y i) k x) μ :=
      (continuous_finsetSum _ fun k _ => (d.contMDiff_angularComponent j k).continuous.mul
        (hcurl k)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (d.isCompact_le R₀) fun x hx =>
            Finset.sum_eq_zero fun k _ => by
              show d.angularComponent j k x * frameCurl d.isFrame (fun i y => θ y i) k x = 0
              rw [hsupp x (not_le.1 hx), mul_zero])
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hDi hFi] at h0
    have hD : |D| = |∫ x, F x ∂μ| := by
      rw [show D = -∫ x, F x ∂μ from eq_neg_of_add_eq_zero_left h0, abs_neg]
    rw [hD]
    set W : Set P.carrier := {x | r ≤ d.exhaustion x}
    have hW : MeasurableSet W :=
      (isClosed_le continuous_const d.contMDiff_exhaustion.continuous).measurableSet
    set G : P.carrier → ℝ := fun x => 2 * C * (ε * -deriv (bandCut r) (d.exhaustion x) +
      L / (4 * ε) * W.indicator (fun y => ‖θ y‖ ^ 2) x)
    have hGi : Integrable G μ :=
      (((d.integrable_deriv_bandCut r).neg.const_mul ε).add
        ((hsq.indicator hW).const_mul _)).const_mul _
    have hFG : ∀ x, ‖F x‖ ≤ G x := fun x => by
      by_cases hx : r ≤ d.exhaustion x
      · have hb := hCb x (by linarith)
        set p := -deriv (bandCut r) (d.exhaustion x)
        have hp : 0 ≤ p := neg_nonneg.2 (deriv_bandCut_nonpos _ _)
        have hpL : p ≤ L := (le_abs_self _).trans (by rw [abs_neg]; exact hLb _ _)
        have hq : |d.angularComponent j 1 x * θ x 0 - d.angularComponent j 0 x * θ x 1| ≤
            2 * C * ‖θ x‖ := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, two_mul, add_mul]
          exact add_le_add
            (mul_le_mul (hb.2 1) (norm_le_pi_norm (θ x) 0) (abs_nonneg _) hC)
            (mul_le_mul (hb.2 0) (norm_le_pi_norm (θ x) 1) (abs_nonneg _) hC)
        have hAM : p * ‖θ x‖ ≤ ε * p + L / (4 * ε) * ‖θ x‖ ^ 2 := by
          have h1 : ‖θ x‖ ≤ ε + ‖θ x‖ ^ 2 / (4 * ε) := by
            rw [← sub_nonneg]
            have : ε + ‖θ x‖ ^ 2 / (4 * ε) - ‖θ x‖ = (2 * ε - ‖θ x‖) ^ 2 / (4 * ε) := by
              field_simp
              ring
            rw [this]
            positivity
          calc p * ‖θ x‖ ≤ p * (ε + ‖θ x‖ ^ 2 / (4 * ε)) := mul_le_mul_of_nonneg_left h1 hp
            _ ≤ ε * p + L / (4 * ε) * ‖θ x‖ ^ 2 := by
              rw [mul_add, mul_comm p ε, div_mul_eq_mul_div, mul_div_assoc']
              gcongr
        calc ‖F x‖ = p * |d.angularComponent j 1 x * θ x 0 - d.angularComponent j 0 x * θ x 1| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (deriv_bandCut_nonpos _ _)]
          _ ≤ p * (2 * C * ‖θ x‖) := mul_le_mul_of_nonneg_left hq hp
          _ = 2 * C * (p * ‖θ x‖) := by ring
          _ ≤ G x := by
              simp only [G, indicator_of_mem (show x ∈ W from hx)]
              exact mul_le_mul_of_nonneg_left hAM (by positivity)
      · simp [F, G, W, deriv_bandCut_eq_zero_of_lt (not_le.1 hx), hx]
    refine (norm_integral_le_of_norm_le hGi (ae_of_all _ hFG)).trans (le_of_eq ?_)
    simp only [G]
    have i1 : Integrable (fun x => ε * -deriv (bandCut r) (d.exhaustion x)) μ :=
      (d.integrable_deriv_bandCut r).neg.const_mul ε
    rw [integral_const_mul, integral_add i1 ((hsq.indicator hW).const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator hW]
    congr 2
    simp only [B, μ, integral_neg, d.integral_deriv_bandCut hr1 le_rfl]
  -- the tails tend to zero
  have htail : Tendsto (fun m : ℕ => ∫ x in {x | (m : ℝ) ≤ d.exhaustion x}, ‖θ x‖ ^ 2 ∂μ) atTop
      (𝓝 0) := by
    have hms : ∀ m : ℕ, MeasurableSet {x | (m : ℝ) ≤ d.exhaustion x} := fun m =>
      (isClosed_le continuous_const d.contMDiff_exhaustion.continuous).measurableSet
    have h := Antitone.tendsto_setIntegral (μ := μ) (f := fun x => ‖θ x‖ ^ 2) hms
      (fun a b hab x (hx : (b : ℝ) ≤ d.exhaustion x) => (Nat.cast_le.2 hab).trans hx)
      hsq.integrableOn
    have he : (⋂ m : ℕ, {x | (m : ℝ) ≤ d.exhaustion x}) = ∅ := eq_empty_of_forall_notMem
      fun x hx => by
        obtain ⟨m, hm⟩ := exists_nat_gt (d.exhaustion x)
        exact not_le.2 hm (mem_iInter.1 hx m)
    simpa [he] using h
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (abs_nonneg _))
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, 2 * C * (ε * B) ≤ δ / 2 := by
    refine ⟨δ / (4 * (C * B + 1)), by positivity, ?_⟩
    rw [show 2 * C * (δ / (4 * (C * B + 1)) * B) = δ / 2 * (C * B / (C * B + 1)) by
      field_simp
      ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hev := (htail.const_mul (2 * C * (L / (4 * ε)))).eventually_lt_const
    (u := δ / 2) ((mul_zero _).trans_lt (half_pos hδ))
  obtain ⟨m, hm, hmR, hm1⟩ := (hev.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R₀).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)))).exists
  have h := hflux m hmR hm1 ε hε
  linarith

/-- **The difference of the area forms of conjugate fields has integral zero** against the forms
of the coordinate maps when the one-form of the conjugation is square integrable. -/
theorem integral_areaComponent_sub_eq_zero {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u) (hu' : IsEndField d.isFrame d.endField u')
    {g : P.carrier → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction d.isFrame u' x) =
      star (g x) * imQ (direction d.isFrame u x) * g x)
    (hθ : MemLp (conjugationForm d.isFrame u g) 2 (frameVolume d.frame)) (j : Fin n) :
    ∫ x, ∑ k, d.angularComponent j k x *
      (areaComponent d.frame (direction d.isFrame u') (k + 1) (k + 2) x -
        areaComponent d.frame (direction d.isFrame u) (k + 1) (k + 2) x)
      ∂frameVolume d.frame = 0 := by
  have hdir := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hcurl : ∀ x k, frameCurl d.isFrame (fun i y => conjugationForm d.isFrame u g y i) k x =
      areaComponent d.frame (direction d.isFrame u') (k + 1) (k + 2) x -
        areaComponent d.frame (direction d.isFrame u) (k + 1) (k + 2) x := fun x k => by
    have hθs := contMDiff_conjugationForm (he := d.isFrame) hdir hg
    have hc := curvature_conjugationForm hdir
      (fun y => dotProduct_direction_self d.isFrame u (hu.ne_zero y)) hg hg1 h x 0 0 k
    have hd : ∀ i l, frameDeriv d.frame i (conjugationForm d.isFrame u g) x l =
        frameDeriv d.frame i (fun y => conjugationForm d.isFrame u g y l) x := fun i l =>
      (frameDeriv_clm_apply d.frame i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) l)
        (hθs.mdifferentiableAt (by simp))).symm
    simp only [curvature, Pi.zero_apply, Pi.add_apply, zero_add, mul_zero,
      Finset.sum_const_zero, sub_zero, hd] at hc
    unfold frameCurl areaComponent
    linarith
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  obtain ⟨K', hK', hKu'⟩ := hu'.exists_compact
  obtain ⟨R₀, hR₀⟩ :=
    (hK.union hK').bddAbove_image d.contMDiff_exhaustion.continuous.continuousOn
  have hzero : ∀ x, R₀ < d.exhaustion x → ∀ k,
      frameCurl d.isFrame (fun i y => conjugationForm d.isFrame u g y i) k x = 0 := fun x hx k => by
    have hev : direction d.isFrame u' =ᶠ[𝓝 x] direction d.isFrame u := by
      filter_upwards [(isOpen_lt continuous_const
        d.contMDiff_exhaustion.continuous).mem_nhds hx] with y hy
      have hy' : y ∉ K ∪ K' := fun hm => (not_le.2 hy) (hR₀ (mem_image_of_mem _ hm))
      rw [hKu' y fun hm => hy' (Or.inr hm), hKu y fun hm => hy' (Or.inl hm)]
    rw [hcurl]
    unfold areaComponent frameDeriv
    rw [hev.mfderiv_eq, hev.self_of_nhds, sub_self]
  have hint := d.integral_angularComponent_mul_frameCurl_eq_zero j (contMDiff_conjugationForm hdir hg) hθ hzero
  simpa only [hcurl] using hint

end PreData

end SeibergWitten.TorsionSide.TorusManifold

/-
The zero modes of a vortex and fields away from a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeBump

/-!
# Fields away from a closed orbit

The zero modes of a vortex along a closed orbit are concentrated near the orbit. So the part of a
field along the zero modes is small if the field vanishes near the orbit.

## Main results

* `SeibergWitten.VortexLine.LinearTube.exists_part_le`: this part and its derivative along the
  orbit.
* `SeibergWitten.VortexLine.LinearTube.meanNorm_one_sub_bump_firstField_sq_le`: a field of zero
  modes away from the orbit.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (contMDiff_frameDeriv' jetNorm meanNorm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (T : LinearTube e) {κ ρ R d : ℝ} {q α : ℂ → ℂ} {f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The derivative along the orbit of a field in the tube in terms of the frame. -/
theorem exists_norm_deriv_pull_sq_le (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ C, 0 ≤ C ∧ ∀ {f : Y → W} {d : ℝ},
      ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f → d < T.radius → (∀ y ∉ T.image d, f y = 0) → ∀ t z,
        ‖deriv (fun s => T.pull f (s, z)) t‖ ^ 2 ≤
          C * ∑ k, ‖T.pull (frameDeriv e k f) (t, z)‖ ^ 2 := by
  obtain ⟨B, hB⟩ := T.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).2
  have hT := T.radius_pos
  refine ⟨3 * (1 + 2 * B * T.radius) ^ 2, by positivity, fun {f d} hf hd h0 t z => ?_⟩
  rcases lt_or_ge ‖z‖ T.radius with hz | hz
  · have hP := T.contDiff_pull hf hd h0
    set μ := flow (T.rotation t) (T.shear t) z with hμ
    have hμ' : ‖μ‖ ≤ 2 * B * T.radius := norm_flow_le (hB t).1 (hB t).2 hz.le
    have h1 : ∀ k, fderiv ℝ (T.pull f) (t, z) (T.field k (t, z)) =
        T.pull (frameDeriv e k f) (t, z) := fun k => by
      rw [T.pull_apply hz, frameDeriv_apply (hf.mdifferentiableAt (by simp)) hz]
      have h2 : T.pull f =ᶠ[𝓝 (t, z)] fun p => f (T p) := by
        filter_upwards [eventually_lt (p := (t, z)) hz] with p hp using T.pull_apply hp
      rw [h2.fderiv_eq]
    have h2 : deriv (fun s => T.pull f (s, z)) t = T.pull (frameDeriv e 0 f) (t, z) -
        (μ.re • T.pull (frameDeriv e 1 f) (t, z) + μ.im • T.pull (frameDeriv e 2 f) (t, z)) := by
      rw [(hasDerivAt_time (x := fun t z => T.pull f (t, z)) hP t z).deriv, ← h1, ← h1, ← h1,
        ← map_smul, ← map_smul, ← map_add, ← map_sub]
      congr 1
      refine Prod.ext (by simp [field]) ?_
      simp only [field, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, ← hμ, Complex.real_smul]
      simp
    rw [h2, Fin.sum_univ_three]
    generalize T.pull (frameDeriv e 0 f) (t, z) = a
    generalize T.pull (frameDeriv e 1 f) (t, z) = b
    generalize T.pull (frameDeriv e 2 f) (t, z) = c
    have h3 : ‖a - (μ.re • b + μ.im • c)‖ ≤ (1 + 2 * B * T.radius) * (‖a‖ + ‖b‖ + ‖c‖) := by
      have h4 := mul_le_mul_of_nonneg_right ((abs_re_le_norm μ).trans hμ') (norm_nonneg b)
      have h5 := mul_le_mul_of_nonneg_right ((abs_im_le_norm μ).trans hμ') (norm_nonneg c)
      have h6 := norm_sub_le a (μ.re • b + μ.im • c)
      have h7 := norm_add_le (μ.re • b) (μ.im • c)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h7
      have h8 : 0 ≤ 2 * B * T.radius * ‖a‖ := by positivity
      linarith [norm_nonneg b, norm_nonneg c]
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    have h4 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
    linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 + 2 * B * T.radius))]
  · have h1 : (fun s => T.pull f (s, z)) = fun _ => 0 := funext fun s =>
      T.pull_eq_zero hd.le h0 (hd.le.trans hz)
    rw [h1, deriv_const, norm_zero, zero_pow two_ne_zero]
    positivity

/-- The product of a function of the plane and a field supported in the tube has a derivative along
the orbit. -/
theorem hasDerivAt_integral_inner {m : ℂ → EuclideanSpace ℂ (Fin 2)} (hm : ContDiff ℝ ∞ m)
    {V : Y → SpinorPair} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) (hd : d < T.radius)
    (h0 : ∀ y ∉ T.image d, V y = 0) (t : ℝ) : HasDerivAt
      (fun t => ∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull V (t, z))))
      (∫ z, inner ℂ (m (ρ * z)) (deriv (fun s => firstPart (T.pull V (s, z))) t)) t := by
  have hP := contDiff_firstPart.comp (T.contDiff_pull hV hd h0)
  have h1 := hasDerivAt_integral (R := T.radius) (F := fun p : ℝ × ℂ =>
    inner ℂ (m (ρ * p.2)) (firstPart (T.pull V p)))
    ((hm.comp (contDiff_const.mul contDiff_snd)).inner ℂ hP) (fun t z hz => by
      rw [T.pull_eq_zero hd.le h0 (hd.le.trans hz), firstPart_zero, inner_zero_right]) t
  have h2 : ∀ z, deriv (fun s => inner ℂ (m (ρ * z)) (firstPart (T.pull V (s, z)))) t =
      inner ℂ (m (ρ * z)) (deriv (fun s => firstPart (T.pull V (s, z))) t) := fun z => by
    simpa using ((hasDerivAt_const t (m (ρ * z))).inner ℂ (hasDerivAt_time
      (x := fun t z => firstPart (T.pull V (t, z))) hP t z).differentiableAt.hasDerivAt).deriv
  simpa only [h2] using h1

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
include he

/-- **The part along the zero modes of a field that vanishes near the orbit** and its derivative
along the orbit. -/
theorem exists_part_le (κ : ℝ) (q α : ℂ → ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ {V : Y → SpinorPair} {d ρ R : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      0 < ρ → d < T.radius → (∀ y ∉ T.image d, V y = 0) → (∀ y ∈ T.image (R / ρ), V y = 0) →
      ∃ P : ℝ → ℝ, Continuous P ∧ (∀ t, 0 ≤ P t) ∧ (∀ t, ∀ m ∈ zeroModes κ q α,
        ρ ^ 4 * ‖∫ z, inner ℂ (m (ρ * z)) (firstPart (T.pull V (t, z)))‖ ^ 2 +
          ρ ^ 2 * ‖∫ z, inner ℂ (m (ρ * z)) (deriv (fun s => firstPart (T.pull V (s, z))) t)‖ ^ 2 ≤
            P t * ∫ z, ‖m z‖ ^ 2) ∧ ∫ t in 0..T.period, P t ≤
        outerPart κ q α R * (ρ ^ 2 * meanNorm e V ^ 2 + C * jetNorm e 1 V ^ 2) := by
  obtain ⟨C, hC, hC'⟩ := T.exists_norm_deriv_pull_sq_le SpinorPair
  refine ⟨C, hC, fun {V d ρ R} hV hρ hd h0 h1 => ?_⟩
  have hP := T.contDiff_pull hV hd h0
  have hP0 : ∀ t z, T.radius ≤ ‖z‖ → T.pull V (t, z) = 0 := fun t z hz =>
    T.pull_eq_zero hd.le h0 (hd.le.trans hz)
  have hP1 : ∀ t z, ‖z‖ < R / ρ → T.pull V (t, z) = 0 := fun t z hz => by
    rcases lt_or_ge ‖z‖ T.radius with h | h
    · rw [T.pull_apply h]
      exact h1 _ ⟨(t, z), hz, rfl⟩
    · exact hP0 t z h
  obtain ⟨d', hd1, hd2⟩ := exists_between hd
  have hD : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (frameDeriv e k V) := fun k =>
    contMDiff_frameDeriv' he k hV
  have hD0 : ∀ k, ∀ y ∉ T.image d', frameDeriv e k V y = 0 := fun k y hy =>
    frameDeriv_eq_zero_of_notMem_tsupport e k (notMem_tsupport_iff_eventuallyEq.2
      (T.eventuallyEq_zero hd h0 fun ⟨p, hp, h⟩ =>
        hy ⟨p, (lt_of_le_of_lt hp hd1 : ‖p.2‖ < d'), h⟩))
  have hi : ∀ {W : Type _} [NormedAddCommGroup W] {f : ℝ × ℂ → W}, Continuous f →
      (∀ t z, T.radius ≤ ‖z‖ → f (t, z) = 0) → (∀ t, MemLp (fun z => f (t, z)) 2) ∧
        (∀ t, Integrable fun z => ‖f (t, z)‖ ^ 2) ∧ Continuous fun t => ∫ z, ‖f (t, z)‖ ^ 2 :=
    fun {W} _ {f} hf h0 => by
    have h2 : ∀ t, MemLp (fun z => f (t, z)) 2 := fun t =>
      (hf.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).memLp_of_hasCompactSupport
        (.intro (isCompact_closedBall 0 T.radius) fun z hz =>
          h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
    exact ⟨h2, fun t => (memLp_two_iff_integrable_sq_norm (h2 t).1).1 (h2 t), continuous_integral
      (F := fun p => ‖f p‖ ^ 2) (hf.norm.pow 2) (R := T.radius) fun t z hz => by simp [h0 t z hz]⟩
  obtain ⟨-, i1, c1⟩ := hi hP.continuous hP0
  have hDk := fun k => hi (T.contDiff_pull (hD k) hd2 (hD0 k)).continuous fun t z hz =>
    T.pull_eq_zero hd2.le (hD0 k) (hd2.le.trans hz)
  set L : SpinorPair →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ _).comp pairEquiv.symm.toContinuousLinearMap
  have hL1 : ∀ v, ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by
    rw [← norm_parts_sq v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => L (T.pull V (p.1, p.2)) := L.contDiff.comp hP
  have hx' : ∀ t z, deriv (fun s => L (T.pull V (s, z))) t =
      L (deriv (fun s => T.pull V (s, z)) t) := fun t z =>
    (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time (x := fun t z => T.pull V (t, z)) hP t
      z).differentiableAt.hasDerivAt).deriv
  obtain ⟨m1, i2, c2⟩ := hi hx.continuous fun t z hz => by rw [hP0 t z hz, map_zero]
  obtain ⟨m2, i3, c3⟩ := hi (contDiff_deriv (x := fun t z => L (T.pull V (t, z))) hx).continuous
    fun t z hz => by
    simp only [hP0 _ z hz, map_zero, deriv_const]
  have hO := outerPart_nonneg (κ := κ) (q := q) (α := α) R
  refine ⟨fun t => outerPart κ q α R * (ρ ^ 2 * (∫ z, ‖T.pull V (t, z)‖ ^ 2) +
    C * ∑ k, ∫ z, ‖T.pull (frameDeriv e k V) (t, z)‖ ^ 2), ((c1.const_mul _).add
      ((continuous_finsetSum _ fun k _ => (hDk k).2.2).const_mul _)).const_mul _,
    fun t => by positivity, fun t m hm => ?_, ?_⟩
  · have e1 := sq_mul_norm_integral_inner_le hm hρ (R := R) (m1 t) fun z hz => by
      rw [hP1 t z hz, map_zero]
    have e2 := sq_mul_norm_integral_inner_le hm hρ (R := R) (m2 t) fun z hz => by
      simp only [hP1 _ z hz, map_zero, deriv_const]
    have e3 : ∫ z, ‖L (T.pull V (t, z))‖ ^ 2 ≤ ∫ z, ‖T.pull V (t, z)‖ ^ 2 :=
      integral_mono (i2 t) (i1 t) fun z => hL1 _
    have e4 : ∫ z, ‖deriv (fun s => L (T.pull V (s, z))) t‖ ^ 2 ≤
        C * ∑ k, ∫ z, ‖T.pull (frameDeriv e k V) (t, z)‖ ^ 2 := by
      rw [← integral_finsetSum _ fun k _ => (hDk k).2.1 t, ← integral_const_mul]
      refine integral_mono (i3 t) ((integrable_finsetSum _ fun k _ => (hDk k).2.1 t).const_mul _)
        fun z => ?_
      simp only [hx']
      exact (hL1 _).trans (hC' hV hd h0 t z)
    have hm0 : 0 ≤ ∫ z, ‖m z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have e5 := mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e3 hO) hm0)) (sq_nonneg ρ)
    have e6 := e2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hO) hm0)
    refine le_trans (le_of_eq ?_) ((add_le_add e5 e6).trans_eq (by ring))
    change ρ ^ 4 * ‖∫ z, inner ℂ (m (ρ * z)) (L (T.pull V (t, z)))‖ ^ 2 +
      ρ ^ 2 * ‖∫ z, inner ℂ (m (ρ * z)) (deriv (fun s => L (T.pull V (s, z))) t)‖ ^ 2 = _
    ring
  have e1 := T.sq_mul_meanNorm_sq he hV.continuous (fun y hy =>
    h0 y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hd, h⟩) 1
  have e2 := fun k => T.sq_mul_meanNorm_sq he (hD k).continuous (fun y hy =>
    hD0 k y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hd2, h⟩) 1
  simp only [one_pow, one_mul, ofReal_one, div_one] at e1 e2
  rw [e1]
  have e3 : ∑ k, ∫ t in 0..T.period, ∫ z, ‖T.pull (frameDeriv e k V) (t, z)‖ ^ 2 ≤
      jetNorm e 1 V ^ 2 := by
    simp only [← e2]
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_ 2)
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left e3 hC)) hO)
  have c5 : ∀ k, IntervalIntegrable (fun t => ∫ z, ‖T.pull (frameDeriv e k V) (t, z)‖ ^ 2) volume 0
    T.period := fun k => (hDk k).2.2.intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum fun k _ => c5 k, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((c1.intervalIntegrable _ _).const_mul _)
      (((continuous_finsetSum _ fun k _ => (hDk k).2.2).intervalIntegrable _ _).const_mul _),
    ← intervalIntegral.integral_const_mul]

/-- A field of zero modes away from the orbit. -/
theorem meanNorm_one_sub_bump_firstField_sq_le (hf : IsModePath κ q α f)
    (hfl : ∀ t, f (t + T.period) = f t) (hρ : 0 < ρ) (hR : 0 < R) (hR' : R / ρ ≤ T.radius) :
    Continuous (fun y => (1 - T.bump (R / ρ) y) • T.extend (T.firstField ρ f) y) ∧
      meanNorm e (fun y => (1 - T.bump (R / ρ) y) • T.extend (T.firstField ρ f) y) ^ 2 ≤
        outerPart κ q α R * ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2 := by
  set a : ℂ → ℝ := fun z => 1 - T.cutoff ((T.radius / (3 * (R / ρ)) : ℝ) * z) with ha
  have h1 := T.firstField_add_period (ρ := ρ) hfl
  have h2 : (fun y => (1 - T.bump (R / ρ) y) • T.extend (T.firstField ρ f) y) =
      T.extend fun p => a p.2 • T.firstField ρ f p := funext fun y => by
    by_cases hy : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [T.bump_apply hp, T.extend_apply h1 hp, T.extend_apply (fun t z => by rw [h1]) hp]
    · rw [T.extend_eq_zero hy, T.extend_eq_zero hy, smul_zero]
  rw [h2]
  refine T.meanNorm_smul_firstField_sq_le he hf hfl hρ (continuous_const.sub
    (T.contDiff_cutoff.continuous.comp (continuous_const.mul continuous_id))) (fun z => ?_)
      fun z hz => ?_
  · have h6 := T.cutoff_mem_Icc ((T.radius / (3 * (R / ρ)) : ℝ) * z)
    rw [ha, abs_of_nonneg (sub_nonneg.2 h6.2)]
    linarith [h6.1]
  · have h6 := T.bump_eq_one (div_pos hR hρ) hR' (y := T (0, z)) ⟨(0, z), hz, rfl⟩
    rw [T.bump_apply (p := (0, z)) (lt_of_lt_of_le hz hR')] at h6
    exact sub_eq_zero.2 h6.symm

end SeibergWitten.VortexLine.LinearTube

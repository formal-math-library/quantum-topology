/-
A trefoil on the surface of genus two of the great circle with one tunnel.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold3.TunnelOneBridge
import Canon.Lemmas.Manifold3.TunnelOneCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A trefoil on the surface of genus two of one tunnel

The curves `(W t, e^{2it})`, normalised to length one, are knots as long as the plane vectors `W t`
and `W (t + π)` differ.  The curve of height `± √(height left by the tunnel)` over the curve of
`Canon.Lemmas.Manifold3.TunnelOneBridge` is of this kind and lies on both sides of the splitting
of genus two; moving `W` linearly and then turning it brings it to the torus knot `T(2, 3)`.

## Main results

* `Manifold3.TunnelOne.bridgeKnot_mem`: the curve lies on both sides.
* `Manifold3.TunnelOne.bridgeKnot_isotopicB`: it is isotopic to the torus knot `T(2, 3)`.
-/

open Set Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.TunnelOne

open Knot.SphereTunnel (S3)

/-! ### Knots over the doubled angle -/

/-- The vector `(W, e^{2it})`. -/
def doubledVec (W : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[W.1, W.2, Real.cos (2 * t), Real.sin (2 * t)]

/-- The vector scaled to the sphere. -/
def doubledPoint (W : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (√(W.1 ^ 2 + W.2 ^ 2 + 1))⁻¹ • doubledVec W t

theorem doubledPoint_mem (W : ℝ × ℝ) (t : ℝ) :
    doubledPoint W t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : 0 < W.1 ^ 2 + W.2 ^ 2 + 1 := by positivity
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [doubledPoint, doubledVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_pow, inv_pow, Real.sq_sqrt h.le, ← mul_add]
  rw [inv_mul_eq_iff_eq_mul₀ h.ne']
  linear_combination Real.cos_sq_add_sin_sq (2 * t)

/-- The vector depends smoothly on the plane vector and the angle. -/
theorem contDiff_doubledPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ × ℝ} {θ : E → ℝ} (hW : ContDiff ℝ ∞ W) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p => doubledPoint (W p) (θ p) := by
  refine ((ContDiff.sqrt ?_ fun p => ?_).inv fun p => ?_).smul (contDiff_piLp' 2 fun i => ?_)
  · exact ((hW.fst.pow 2).add (hW.snd.pow 2)).add contDiff_const
  · exact ne_of_gt (by positivity)
  · exact (Real.sqrt_pos.2 (by positivity)).ne'
  · fin_cases i <;> simp [doubledVec] <;> fun_prop

/-- Such a curve has nowhere vanishing velocity. -/
theorem deriv_doubledPoint_ne_zero {W : ℝ → ℝ × ℝ} (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    deriv (fun t => doubledPoint (W t) t) t ≠ 0 := by
  intro h
  have hd : HasDerivAt (fun t => doubledPoint (W t) t)
      (deriv (fun t => doubledPoint (W t) t) t) t :=
    ((contDiff_doubledPoint hW contDiff_id).differentiable (by simp) t).hasDerivAt
  rw [h] at hd
  have hc : ∀ i : Fin 4, HasDerivAt (fun s => doubledPoint (W s) s i) 0 t := fun i =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  have hN : 0 < (W t).1 ^ 2 + (W t).2 ^ 2 + 1 := by positivity
  set N := fun s => (√((W s).1 ^ 2 + (W s).2 ^ 2 + 1))⁻¹
  have hNd : DifferentiableAt ℝ N t := by
    have h1 : Differentiable ℝ W := hW.differentiable (by simp)
    exact (DifferentiableAt.sqrt (f := fun s => (W s).1 ^ 2 + (W s).2 ^ 2 + 1) (by fun_prop)
      hN.ne').inv (Real.sqrt_pos.2 hN).ne'
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have e2 := (hc 2).unique ((hNd.hasDerivAt.mul hlin.cos).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp [doubledPoint, doubledVec, N]))
  have e3 := (hc 3).unique ((hNd.hasDerivAt.mul hlin.sin).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp [doubledPoint, doubledVec, N]))
  have hsc := Real.sin_sq_add_cos_sq (2 * t)
  have : N t * 2 = 0 := by
    linear_combination Real.sin (2 * t) * e2 - Real.cos (2 * t) * e3 - 2 * N t * hsc
  exact absurd this (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 hN).ne') two_ne_zero)

/-- Two parameters with the same point differ by a period, if the plane vectors at opposite
parameters differ. -/
theorem doubledPoint_injective {W : ℝ → ℝ × ℝ} (hper : Function.Periodic W (2 * Real.pi))
    (hne : ∀ t, W (t + Real.pi) ≠ W t) {s t : ℝ}
    (h : doubledPoint (W s) s = doubledPoint (W t) t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  set a := (√((W s).1 ^ 2 + (W s).2 ^ 2 + 1))⁻¹ with hadef
  set b := (√((W t).1 ^ 2 + (W t).2 ^ 2 + 1))⁻¹ with hbdef
  have ha : 0 < a := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hb : 0 < b := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have e : ∀ i, a * doubledVec (W s) s i = b * doubledVec (W t) t i := fun i =>
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [doubledVec] at e0 e1 e2 e3
  have hab : a = b := by
    refine (sq_eq_sq₀ ha.le hb.le).1 ?_
    linear_combination (a * Real.cos (2 * s) + b * Real.cos (2 * t)) * e2 +
      (a * Real.sin (2 * s) + b * Real.sin (2 * t)) * e3 -
      a ^ 2 * Real.sin_sq_add_cos_sq (2 * s) + b ^ 2 * Real.sin_sq_add_cos_sq (2 * t)
  rw [← hab] at e0 e1 e2 e3
  have hW : W s = W t :=
    Prod.ext (mul_left_cancel₀ ha.ne' e0) (mul_left_cancel₀ ha.ne' e1)
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ ha.ne' e2) (mul_left_cancel₀ ha.ne' e3))
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd n
  · exact ⟨k, by push_cast at hn; linarith⟩
  · refine absurd ?_ (hne t)
    rw [← hW, show s = t + Real.pi + k * (2 * Real.pi) by push_cast at hn; linarith,
      hper.int_mul k]

/-- The knot over the doubled angle. -/
def doubledKnot (W : ℝ → ℝ × ℝ) (hW : ContDiff ℝ ∞ W)
    (hper : Function.Periodic W (2 * Real.pi)) (hne : ∀ t, W (t + Real.pi) ≠ W t) :
    Knot.Link (𝓡 3) S3 1 :=
  Knot.Link.ofSphereCurve (fun _ t => doubledPoint (W t) t)
    (fun _ => contDiff_doubledPoint hW contDiff_id) (fun _ _ => doubledPoint_mem _ _)
    (fun _ t => by
      have h : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
      simp only [doubledPoint, doubledVec, hper t, h, Real.cos_add_nat_mul_two_pi,
        Real.sin_add_nat_mul_two_pi])
    (fun _ => deriv_doubledPoint_ne_zero hW)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, doubledPoint_injective hper hne h⟩)

/-! ### The curve on the surface -/

/-- The first two coordinates of the curve, before scaling. -/
def bridgeVector (t : ℝ) : ℝ × ℝ :=
  (Real.sin (3 * t) * √(bridgeHeightSq t),
    (bridgeRadius (-Real.cos t) ^ 2 - holeCentre ^ 2) /
      denom (bridgeRadius (-Real.cos t) ^ 2))

theorem contDiff_bridgeVector : ContDiff ℝ ∞ bridgeVector :=
  ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_bridgeHeightSq.sqrt fun t => (bridgeHeightSq_pos t).ne')).prodMk
    (((contDiff_bridgeRadius.pow 2).sub contDiff_const).div
      ((contDiff_const.mul (contDiff_bridgeRadius.pow 2)).add contDiff_const)
      fun t => (bridgePoint_dom t).2.2.ne')

theorem periodic_bridgeVector : Function.Periodic bridgeVector (2 * Real.pi) := fun t => by
  rw [bridgeVector, bridgeVector, periodic_bridgeHeightSq t, Real.cos_add_two_pi,
    show 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi]

/-- The height at the centred hole is `-1`. -/
theorem bridgeVector_inner {t : ℝ} (h : Real.cos (3 * t) = 1) :
    bridgeVector t = (0, -1) := by
  have hs : Real.sin (3 * t) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h)
  have hR : bridgeRadius (-Real.cos t) = innerRadius := by rw [bridgeRadius_eq, h]; ring
  rw [bridgeVector, hs, zero_mul, hR]
  congr 1
  have hd : denom (innerRadius ^ 2) = holeCentre ^ 2 - innerRadius ^ 2 := by
    have := slope_rel
    unfold denom offset
    linarith
  rw [hd, ← neg_sub (holeCentre ^ 2), neg_div, div_self]
  nlinarith [holeCentre_bounds.1, innerRadius_bounds.1, innerRadius_bounds.2]

/-- The height at the other contacts is positive. -/
theorem bridgeVector_outer {t : ℝ} (h : Real.cos (3 * t) = -1) :
    (bridgeVector t).1 = 0 ∧ 0 < (bridgeVector t).2 := by
  have hs : Real.sin (3 * t) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inr h)
  refine ⟨by simp [bridgeVector, hs], div_pos ?_ (bridgePoint_dom t).2.2⟩
  obtain ⟨hm, -⟩ := bridgeEnvelope_mem (x := -Real.cos t) (by linarith [Real.cos_le_one t])
    (by linarith [Real.neg_one_le_cos t])
  have hR : bridgeRadius (-Real.cos t) = bridgeEnvelope (-Real.cos t) := by
    rw [bridgeRadius_eq, h]; ring
  rw [hR]
  nlinarith [holeCentre_bounds.1, holeCentre_bounds.2, highEnd_bounds.1]

/-- The vector turned towards the one of the torus knot. -/
def turnedVector (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - Real.smoothTransition (2 * p.1)) • bridgeVector p.2 +
    Real.smoothTransition (2 * p.1) •
      (Real.sin (3 * p.2 + Real.smoothTransition (2 * p.1 - 1) * (Real.pi / 2)),
        -Real.cos (3 * p.2 + Real.smoothTransition (2 * p.1 - 1) * (Real.pi / 2)))

theorem contDiff_turnedVector : ContDiff ℝ ∞ turnedVector := by
  have hs : ∀ c : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1 - c) :=
    fun c => Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
      contDiff_const)
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1) := by
    simpa using hs 0
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      3 * p.2 + Real.smoothTransition (2 * p.1 - 1) * (Real.pi / 2) :=
    (contDiff_const.mul contDiff_snd).add ((hs 1).mul contDiff_const)
  exact ((contDiff_const.sub h0).smul (contDiff_bridgeVector.comp contDiff_snd)).add
    (h0.smul ((Real.contDiff_sin.comp ha).prodMk (Real.contDiff_cos.comp ha).neg))

theorem periodic_turnedVector (s : ℝ) :
    Function.Periodic (fun t => turnedVector (s, t)) (2 * Real.pi) := fun t => by
  have h : ∀ a : ℝ, 3 * (t + 2 * Real.pi) + a = 3 * t + a + (3 : ℕ) * (2 * Real.pi) := fun a => by
    push_cast; ring
  simp only [turnedVector, periodic_bridgeVector t, h, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi]

/-- Opposite parameters keep different vectors. -/
theorem turnedVector_ne (s t : ℝ) :
    turnedVector (s, t + Real.pi) ≠ turnedVector (s, t) := fun h => by
  set u := Real.smoothTransition (2 * s) with hu
  set φ := Real.smoothTransition (2 * s - 1) * (Real.pi / 2) with hφ
  have h3 : ∀ a : ℝ, 3 * (t + Real.pi) + a = 3 * t + a + Real.pi + 2 * Real.pi := fun a => by ring
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [turnedVector, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← hu, ← hφ, h3, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_add_pi, Real.cos_add_pi]
    at e1 e2
  rcases le_or_gt (1 / 2) s with hs | hs
  · have hu1 : u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hu1] at e1 e2
    have := Real.sin_sq_add_cos_sq (3 * t + φ)
    nlinarith
  · have hφ0 : φ = 0 := by
      rw [hφ, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    rw [hφ0, add_zero] at e1 e2
    have hu0 := Real.smoothTransition.nonneg (2 * s)
    have hu1 := Real.smoothTransition.le_one (2 * s)
    rw [← hu] at hu0 hu1
    have hsπ : Real.sin (3 * (t + Real.pi)) = -Real.sin (3 * t) := by
      rw [← add_zero (3 * (t + Real.pi)), h3, Real.sin_add_two_pi, Real.sin_add_pi, add_zero]
    have hcπ : Real.cos (3 * (t + Real.pi)) = -Real.cos (3 * t) := by
      rw [← add_zero (3 * (t + Real.pi)), h3, Real.cos_add_two_pi, Real.cos_add_pi, add_zero]
    simp only [bridgeVector, hsπ] at e1
    have hp : 0 < (1 - u) * (√(bridgeHeightSq (t + Real.pi)) + √(bridgeHeightSq t)) + 2 * u := by
      have := Real.sqrt_pos.2 (bridgeHeightSq_pos t)
      have := Real.sqrt_nonneg (bridgeHeightSq (t + Real.pi))
      rcases hu1.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (by linarith)
      · rw [h]; norm_num
    have hs0 : Real.sin (3 * t) = 0 := by
      refine (mul_eq_zero.1 (show Real.sin (3 * t) *
        ((1 - u) * (√(bridgeHeightSq (t + Real.pi)) + √(bridgeHeightSq t)) + 2 * u) = 0 by
          linear_combination -e1)).resolve_right hp.ne'
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs0 with hc | hc
    · have hb := bridgeVector_outer (t := t + Real.pi) (by rw [hcπ, hc])
      rw [bridgeVector_inner hc, hc] at e2
      have := mul_nonneg (show 0 ≤ 1 - u by linarith) hb.2.le
      simp at e2
      linarith
    · have hb := bridgeVector_outer (t := t) hc
      rw [bridgeVector_inner (t := t + Real.pi) (by rw [hcπ, hc, neg_neg]), hc] at e2
      have := mul_nonneg (show 0 ≤ 1 - u by linarith) hb.2.le
      simp at e2
      linarith

theorem bridgeVector_eq (t : ℝ) : turnedVector (0, t) = bridgeVector t := by
  simp [turnedVector, Real.smoothTransition.zero]

/-- The trefoil on the surface of genus two. -/
def bridgeKnot : Knot.Link (𝓡 3) S3 1 :=
  doubledKnot bridgeVector contDiff_bridgeVector periodic_bridgeVector fun t => by
    simpa [bridgeVector_eq] using turnedVector_ne 0 t

/-- The coordinates of the curve. -/
theorem bridgeKnot_apply (t : ℝ) :
    (bridgeKnot 0 t).1 = doubledPoint (bridgeVector t) t := rfl

/-- **The curve is isotopic to the torus knot `T(2, 3)`.** -/
theorem bridgeKnot_isotopicB :
    bridgeKnot.IsotopicB (Knot.torusKnot 2 3 (by decide)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun s => doubledKnot (fun t => turnedVector (s, t))
    (contDiff_turnedVector.comp (contDiff_const.prodMk contDiff_id)) (periodic_turnedVector s)
    (turnedVector_ne s), fun i => ?_, ?_, ?_⟩
  · exact Manifold.contMDiff_sphere_prod_of_contDiff
      (contDiff_doubledPoint (θ := fun p : ℝ × ℝ => p.2) contDiff_turnedVector contDiff_snd)
      fun p => doubledPoint_mem _ _
  · refine Knot.Link.ext fun i t => Subtype.ext ?_
    show doubledPoint (turnedVector (0, t)) t = _
    rw [bridgeVector_eq, Subsingleton.elim i 0, bridgeKnot_apply]
  · refine Knot.Link.ext fun i t => Subtype.ext ?_
    show doubledPoint (turnedVector (1, t)) t = Knot.torusCurve 2 3 _ t
    have h1 : turnedVector (1, t) = (Real.cos (3 * t), Real.sin (3 * t)) := by
      norm_num [turnedVector, Real.smoothTransition.one_of_one_le, Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two]
    rw [h1]
    ext j
    fin_cases j <;>
      simp [doubledPoint, doubledVec, Knot.torusCurve, Knot.torusPoint,
        show Int.gcd 2 3 = 1 from rfl, show (1 : ℝ) + 1 = 2 by norm_num,
        Real.cos_sq_add_sin_sq, mul_comm]

/-! ### The two sides -/

/-- The curve in the coordinates of the solid torus, at a fraction `c` of its height. -/
def bridgeLift (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (radial (bridgePoint t)) (c * (4 / 9 * (bridgeVector t).1))

theorem bridgeLift_dom (c t : ℝ) : 0 < normSq (planePart (bridgeLift c t)) := by
  obtain ⟨hR, -, hd⟩ := bridgePoint_dom t
  rw [← normSq_bridgePoint] at hd
  have hv : 0 < normSq (bridgePoint t) := by rw [normSq_bridgePoint]; positivity
  rw [bridgeLift, planePart_spacePoint, normSq_radial hv hd]
  exact level_pos hv hd

/-- The curve is the image of its coordinates. -/
theorem torusMap_bridgeLift (t : ℝ) : torusMap (bridgeLift 1 t) = bridgeKnot 0 t := by
  obtain ⟨hR, -, hd⟩ := bridgePoint_dom t
  have hd' : 0 < denom (normSq (bridgePoint t)) := by rwa [normSq_bridgePoint]
  have hv : 0 < normSq (bridgePoint t) := by rw [normSq_bridgePoint]; positivity
  set R := bridgeRadius (-Real.cos t) with hRdef
  have hL : 0 < level (R ^ 2) := level_pos (by positivity) hd
  have hax : CliffordSplitting.axisDist (bridgeLift 1 t) = level (R ^ 2) := by
    rw [axisDist_eq, bridgeLift, planePart_spacePoint, normSq_radial hv hd', normSq_bridgePoint]
  have hu : radial (bridgePoint t) =
      (√(level (R ^ 2)) : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I) := by
    rw [radial, normSq_bridgePoint, real_smul, bridgePoint, ← hRdef, ← mul_assoc,
      ← ofReal_mul, Real.sqrt_div hL.le, Real.sqrt_sq hR.le, div_mul_cancel₀ _ hR.ne']
  have hlev : (9 * level (R ^ 2) - 5) / 4 = (bridgeVector t).2 := by
    rw [bridgeVector, level, ← hRdef]
    field_simp
    unfold denom
    ring
  have hlift : reorder (CliffordSplitting.lift (bridgeLift 1 t)) =
      doubledVec (bridgeVector t) t := by
    obtain ⟨e0, e1, e2, e3⟩ := reorder_apply (CliffordSplitting.lift (bridgeLift 1 t))
    have hs : √(level (R ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    have q0 : bridgeLift 1 t 0 = √(level (R ^ 2)) * Real.cos (2 * t) := by
      rw [← (planePart_re_im _).1, bridgeLift, planePart_spacePoint, hu, re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
    have q1 : bridgeLift 1 t 1 = √(level (R ^ 2)) * Real.sin (2 * t) := by
      rw [← (planePart_re_im _).2, bridgeLift, planePart_spacePoint, hu, im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    have q2 : bridgeLift 1 t 2 = 4 / 9 * (bridgeVector t).1 := by
      rw [bridgeLift, spacePoint_two, one_mul]
    ext i
    fin_cases i
    · refine e0.trans ?_
      simp [CliffordSplitting.lift, doubledVec, q2]
      ring
    · refine e1.trans ?_
      simp [CliffordSplitting.lift, hax, hlev, doubledVec]
    · refine e2.trans ?_
      simp [CliffordSplitting.lift, hax, doubledVec, q0, mul_div_cancel_left₀ _ hs]
    · refine e3.trans ?_
      simp [CliffordSplitting.lift, hax, doubledVec, q1, mul_div_cancel_left₀ _ hs]
  apply Subtype.ext
  show reorder (‖CliffordSplitting.lift (bridgeLift 1 t)‖⁻¹ •
    CliffordSplitting.lift (bridgeLift 1 t)) = _
  rw [map_smul, ← reorder.norm_map, hlift, bridgeKnot_apply, doubledPoint]
  congr 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  congr 1
  simp [doubledVec]
  linear_combination Real.cos_sq_add_sin_sq (2 * t)

/-- A fraction `c` of the height is below the tunnel exactly where it is a proper fraction. -/
theorem bridgeLift_mem_openExterior {c t : ℝ} (hc : c ^ 2 < 1) (hs : Real.sin (3 * t) ≠ 0) :
    bridgeLift c t ∈ openExterior := by
  obtain ⟨hR, hR1, hd⟩ := bridgePoint_dom t
  have hd' : 0 < denom (normSq (bridgePoint t)) := by rwa [normSq_bridgePoint]
  have hv : 0 < normSq (bridgePoint t) := by rw [normSq_bridgePoint]; positivity
  have key := bridgeHeightSq_spec t
  have hpos : 0 < 16 / 81 * (Real.sin (3 * t) ^ 2 * bridgeHeightSq t) :=
    mul_pos (by norm_num) (mul_pos (sq_pos_iff.2 hs) (bridgeHeightSq_pos t))
  have hlo : innerRadius ^ 2 ≤ normSq (bridgePoint t) := by
    rw [normSq_bridgePoint]
    exact pow_le_pow_left₀ (by linarith [innerRadius_bounds.1])
      (bridgeRadius_mem (x := -Real.cos t) (by linarith [Real.cos_le_one t])
        (by linarith [Real.neg_one_le_cos t])).1 2
  have hT : 0 < thickness (radial (bridgePoint t)) := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [thickness_radial hv hd']
      refine div_nonneg (mul_nonneg ?_ (mul_nonneg ?_ (by linarith))) (sq_nonneg _)
      · have := slope_bounds.1
        have := slope_bounds.2
        exact div_nonneg (by nlinarith) (by norm_num)
      · rw [normSq_bridgePoint]; linarith
    · rw [← h, zero_mul] at key
      linarith
  refine ⟨by rwa [bridgeLift, planePart_spacePoint], ?_⟩
  rw [bridgeLift, planePart_spacePoint, spacePoint_two, unradial_radial hv hd', key, mul_pow,
    mul_pow, bridgeVector, mul_pow, Real.sq_sqrt (bridgeHeightSq_pos t).le]
  calc c ^ 2 * ((4 / 9) ^ 2 * (Real.sin (3 * t) ^ 2 * bridgeHeightSq t))
      = c ^ 2 * (16 / 81 * (Real.sin (3 * t) ^ 2 * bridgeHeightSq t)) := by norm_num
    _ < 1 * (16 / 81 * (Real.sin (3 * t) ^ 2 * bridgeHeightSq t)) :=
        mul_lt_mul_of_pos_right hc hpos
    _ = 16 / 81 * (Real.sin (3 * t) ^ 2 * bridgeHeightSq t) := one_mul _

/-- The full height is not below the tunnel. -/
theorem bridgeLift_notMem_openExterior (t : ℝ) : bridgeLift 1 t ∉ openExterior := fun h => by
  obtain ⟨hR, -, hd⟩ := bridgePoint_dom t
  rw [← normSq_bridgePoint] at hd
  have h2 := h.2
  rw [bridgeLift, planePart_spacePoint, spacePoint_two, one_mul,
    unradial_radial (by rw [normSq_bridgePoint]; positivity) hd, bridgeHeightSq_spec,
    bridgeVector, mul_pow, mul_pow, Real.sq_sqrt (bridgeHeightSq_pos t).le] at h2
  norm_num at h2

/-- The complement of the first side in coordinates. -/
theorem compl_sideOne : sideOneᶜ = torusMap '' openExterior := by
  rw [sideOne, ← compl_union_eq]
  congr 2
  exact Set.ext mem_closedTube_iff

/-- **The curve lies on both sides.** -/
theorem bridgeKnot_mem (t : ℝ) : bridgeKnot 0 t ∈ sideOne ∧ bridgeKnot 0 t ∈ sideTwo := by
  refine ⟨?_, ?_⟩
  · rw [← torusMap_bridgeLift]
    by_contra h
    rw [← Set.mem_compl_iff, compl_sideOne] at h
    obtain ⟨p, hp, he⟩ := h
    obtain ⟨hp0, -⟩ := annulus_of_thickness_pos hp.1
    refine bridgeLift_notMem_openExterior t ?_
    rwa [← injOn_torusMap (show 0 < normSq (planePart p) by linarith) (bridgeLift_dom 1 t) he]
  · have off : ∀ t, Real.sin (3 * t) ≠ 0 → bridgeKnot 0 t ∈ sideTwo := fun t hs => by
      have hc : Continuous fun c : ℝ => bridgeLift c t :=
        contDiff_spacePoint.continuous.comp (continuous_const.prodMk (by fun_prop))
      have hlim : Tendsto (fun c => torusMap (bridgeLift c t)) (𝓝[<] 1) (𝓝 (bridgeKnot 0 t)) := by
        rw [← torusMap_bridgeLift]
        exact ((((isLocalDiffeomorphAt_torusMap (bridgeLift_dom 1 t)).contMDiffAt.continuousAt).comp
          (f := fun c => bridgeLift c t) hc.continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with c hc
      rw [compl_sideOne]
      exact mem_image_of_mem _ (bridgeLift_mem_openExterior (by nlinarith [hc.1, hc.2]) hs)
    by_cases hs : Real.sin (3 * t) = 0
    · have hlim : Tendsto (fun n : ℕ => bridgeKnot 0 (t + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (bridgeKnot 0 t)) :=
        (((bridgeKnot.contMDiff 0).continuous.tendsto t)).comp
          (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => off _ ?_)
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
      have hc : Real.cos (3 * t) ≠ 0 := fun h => by
        have := Real.sin_sq_add_cos_sq (3 * t)
        rw [hs, h] at this
        norm_num at this
      rw [mul_add, Real.sin_add, hs, zero_mul, zero_add]
      exact mul_ne_zero hc (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [Real.pi_gt_three])).ne'
    · exact off t hs

end Manifold3.TunnelOne

end

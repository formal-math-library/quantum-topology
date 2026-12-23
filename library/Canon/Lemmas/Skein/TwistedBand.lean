/-
The band with `k` full twists around the unit circle, and the Gauss linking integral of its edges.
-/
import Canon.Lemmas.Skein.EdgeLinking
import Canon.Lemmas.Analysis.GaussLinking.ParallelValue
import Canon.Lemmas.Analysis.GaussLinking.HopfValue

/-!
# The twisted bands

For an integer `k`, the straight segments joining the points of the plane unit circle to the
points with the same angle of the closed curve `GaussLinking.parallelCurve k`, which winds `k`
times around the circle, sweep out an embedded annulus of Euclidean 3-space: the band with `k`
full twists.

## Main definitions and results

* `Skein.twistedBand k`: the band with `k` full twists, as a map of the plane.
* `Skein.isBandFamily_twistedBand`: it is an embedded annulus.
* `Skein.edgeCurve_twistedBand_one`, `Skein.edgeCurve_twistedBand_neg_one`: its two edges are the
  unit circle and the curve `GaussLinking.parallelCurve k`.
* `Skein.gaussLinking_edgeCurve_twistedBand`: the Gauss linking integral of the two edges is
  `4πk`.
-/

open Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- The band with `k` full twists: the straight-line band between the unit circle of the plane
`z = 0` (the edge `t = 1`) and the closed curve `GaussLinking.parallelCurve k`, which winds `k`
times around it (the edge `t = -1`). -/
def twistedBand (k : ℤ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let q : ℝ × ℝ × ℝ := ((1 + p.2) / 2) • planeCircle (2 * Real.pi * p.1) +
    ((1 - p.2) / 2) • parallelCurve k (2 * Real.pi * p.1)
  !₂[q.1, q.2.1, q.2.2]

/-- The twisted band in the coordinates of `ℝ × ℝ × ℝ`: the point `(s, t)` goes to the point
dividing the segment from the point of angle `2πs` of the curve `GaussLinking.parallelCurve k` to
the point of angle `2πs` of the unit circle in the ratio `(1 + t) : (1 - t)`. -/
theorem coords3_twistedBand (k : ℤ) (p : ℝ × ℝ) :
    coords3 (twistedBand k p) = ((1 + p.2) / 2) • planeCircle (2 * Real.pi * p.1) +
      ((1 - p.2) / 2) • parallelCurve k (2 * Real.pi * p.1) :=
  rfl

/-- The distance from the vertical axis of the point of parameters `(s, t)` of the twisted
band. -/
def twistedBandRadius (k : ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 + p.2) / 2 + (1 - p.2) / 2 / (√2 - Real.sin (k * (2 * Real.pi * p.1)))

/-- The points of the twisted band are off the vertical axis. -/
theorem twistedBandRadius_pos (k : ℤ) {s t : ℝ} (ht : |t| ≤ 1) :
    0 < twistedBandRadius k (s, t) := by
  have hD := sqrt_two_sub_sin_pos (k * (2 * Real.pi * s))
  rw [abs_le] at ht
  unfold twistedBandRadius
  rcases ht.2.lt_or_eq with h | h
  · have h1 : 0 < (1 - t) / 2 / (√2 - Real.sin (k * (2 * Real.pi * s))) :=
      div_pos (by linarith) hD
    have h2 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    exact add_pos_of_nonneg_of_pos h2 h1
  · simp only [h]
    norm_num

/-- The first coordinate of a point of the twisted band. -/
theorem coords3_twistedBand_fst (k : ℤ) (p : ℝ × ℝ) :
    (coords3 (twistedBand k p)).1 = twistedBandRadius k p * Real.cos (2 * Real.pi * p.1) := by
  rw [coords3_twistedBand]
  simp only [planeCircle, parallelCurve, twistedBandRadius, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul]
  ring

/-- The second coordinate of a point of the twisted band. -/
theorem coords3_twistedBand_snd (k : ℤ) (p : ℝ × ℝ) :
    (coords3 (twistedBand k p)).2.1 = twistedBandRadius k p * Real.sin (2 * Real.pi * p.1) := by
  rw [coords3_twistedBand]
  simp only [planeCircle, parallelCurve, twistedBandRadius, Prod.snd_add, Prod.fst_add,
    Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  ring

/-- The twisted band is a smooth map, in the coordinates of `ℝ × ℝ × ℝ`. -/
theorem contDiff_coords3_twistedBand (k : ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => coords3 (twistedBand k p) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.1 := contDiff_const.mul contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => planeCircle (2 * Real.pi * p.1) :=
    contDiff_planeCircle.comp hθ
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => parallelCurve k (2 * Real.pi * p.1) :=
    (contDiff_parallelCurve k).comp hθ
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + p.2) / 2 :=
    (contDiff_const.add contDiff_snd).div_const 2
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.2) / 2 :=
    (contDiff_const.sub contDiff_snd).div_const 2
  exact (ha.smul h1).add (hb.smul h2)

/-- The twisted band is a smooth map. -/
theorem contDiff_twistedBand (k : ℤ) : ContDiff ℝ ∞ (twistedBand k) := by
  have h := contDiff_coords3_twistedBand k
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact contDiff_fst.comp h
  · exact (contDiff_fst.comp contDiff_snd).comp h
  · exact (contDiff_snd.comp contDiff_snd).comp h

/-- The twisted band has period `1` in the first variable. -/
theorem twistedBand_add_one (k : ℤ) (s t : ℝ) :
    twistedBand k (s + 1, t) = twistedBand k (s, t) := by
  apply coords3_injective
  rw [coords3_twistedBand, coords3_twistedBand]
  have e : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  simp only [e, periodic_planeCircle _, periodic_parallelCurve k _]

/-- A point of the segment between two different points determines its position on the
segment. -/
theorem eq_of_segment_eq {P C : ℝ × ℝ × ℝ} (hPC : P ≠ C) {t t' : ℝ}
    (h : ((1 + t) / 2) • P + ((1 - t) / 2) • C = ((1 + t') / 2) • P + ((1 - t') / 2) • C) :
    t = t' := by
  have h1 : ((t - t') / 2) • (P - C) = 0 := by
    have e : ((t - t') / 2) • (P - C) = (((1 + t) / 2) • P + ((1 - t) / 2) • C) -
        (((1 + t') / 2) • P + ((1 - t') / 2) • C) := by
      module
    rw [e, h, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact absurd (sub_eq_zero.1 h2) hPC

/-- Two points of the strip with the same image under the twisted band have the same second
coordinate, and first coordinates differing by an integer. -/
theorem twistedBand_eq_imp (k : ℤ) {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : twistedBand k (s, t) = twistedBand k (s', t')) : t = t' ∧ ∃ m : ℤ, s' = s + m := by
  have hc := congrArg coords3 h
  have e0 := congrArg Prod.fst hc
  have e1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hc
  simp only [coords3_twistedBand_fst, coords3_twistedBand_snd] at e0 e1
  have hρ := twistedBandRadius_pos k (s := s) ht
  have hρ' := twistedBandRadius_pos k (s := s') ht'
  set ρ := twistedBandRadius k (s, t) with hρdef
  set ρ' := twistedBandRadius k (s', t') with hρ'def
  have hsq : ρ ^ 2 = ρ' ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * s')
    calc ρ ^ 2 = (ρ * Real.cos (2 * Real.pi * s)) ^ 2 + (ρ * Real.sin (2 * Real.pi * s)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, h1, mul_one]
      _ = (ρ' * Real.cos (2 * Real.pi * s')) ^ 2 + (ρ' * Real.sin (2 * Real.pi * s')) ^ 2 := by
          rw [e0, e1]
      _ = ρ' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, h2, mul_one]
  have hρeq : ρ = ρ' := by
    have := (sq_eq_sq_iff_abs_eq_abs ρ ρ').1 hsq
    rwa [abs_of_pos hρ, abs_of_pos hρ'] at this
  rw [← hρeq] at e0 e1
  have c0 := mul_left_cancel₀ hρ.ne' e0
  have c1 := mul_left_cancel₀ hρ.ne' e1
  have hang := Real.Angle.cos_sin_inj c0 c1
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hpi := Real.pi_pos
  have hs : s' = s + (-m : ℤ) := by
    have h3 : 2 * Real.pi * (s - s') = 2 * Real.pi * m := by linarith
    have h4 := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h3
    push_cast
    linarith
  refine ⟨?_, -m, hs⟩
  -- the two points lie on the same segment
  have hper₁ : planeCircle (2 * Real.pi * s') = planeCircle (2 * Real.pi * s) := by
    have e : 2 * Real.pi * s' = 2 * Real.pi * s + (-m : ℤ) * (2 * Real.pi) := by
      rw [hs]
      push_cast
      ring
    rw [e]
    exact periodic_planeCircle.int_mul (-m) _
  have hper₂ : parallelCurve k (2 * Real.pi * s') = parallelCurve k (2 * Real.pi * s) := by
    have e : 2 * Real.pi * s' = 2 * Real.pi * s + (-m : ℤ) * (2 * Real.pi) := by
      rw [hs]
      push_cast
      ring
    rw [e]
    exact (periodic_parallelCurve k).int_mul (-m) _
  rw [coords3_twistedBand, coords3_twistedBand] at hc
  simp only [hper₁, hper₂] at hc
  exact eq_of_segment_eq (planeCircle_ne_parallelCurve k _ _) hc

/-- The differential of the twisted band is injective at every point of the strip. -/
theorem injective_fderiv_twistedBand (k : ℤ) {s t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ (twistedBand k) (s, t)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨v₁, v₂⟩ := v
  have hρ := twistedBandRadius_pos k (s := s) ht
  have hpi := Real.pi_pos
  -- the band along the line through the point with direction `v`
  have hℓ : HasDerivAt (fun τ : ℝ => ((s + τ * v₁, t + τ * v₂) : ℝ × ℝ)) (v₁, v₂) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => s + τ * v₁) v₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add s
    have h2 : HasDerivAt (fun τ : ℝ => t + τ * v₂) v₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add t
    exact h1.prodMk h2
  have hf : HasFDerivAt (twistedBand k) (fderiv ℝ (twistedBand k) (s, t))
      ((fun τ : ℝ => ((s + τ * v₁, t + τ * v₂) : ℝ × ℝ)) 0) := by
    simpa using ((contDiff_twistedBand k).differentiable (by simp) (s, t)).hasFDerivAt
  have hc : HasDerivAt (fun τ : ℝ => coords3 (twistedBand k (s + τ * v₁, t + τ * v₂))) 0 0 := by
    have h1 := hf.comp_hasDerivAt 0 hℓ
    rw [hv] at h1
    have h2 := coords3.hasFDerivAt.comp_hasDerivAt 0 h1
    rw [map_zero] at h2
    exact h2
  -- the angular component of the velocity
  have hθ : HasDerivAt (fun τ : ℝ => 2 * Real.pi * (s + τ * v₁)) (2 * Real.pi * v₁) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add s).const_mul (2 * Real.pi)
  have hG : HasDerivAt (fun τ : ℝ =>
      (coords3 (twistedBand k (s + τ * v₁, t + τ * v₂))).2.1 *
        Real.cos (2 * Real.pi * (s + τ * v₁)) -
      (coords3 (twistedBand k (s + τ * v₁, t + τ * v₂))).1 *
        Real.sin (2 * Real.pi * (s + τ * v₁)))
      (-(twistedBandRadius k (s, t) * (2 * Real.pi * v₁))) 0 := by
    have h := ((hasDerivAt_c2 hc).fun_mul hθ.cos).fun_sub ((hasDerivAt_c1 hc).fun_mul hθ.sin)
    refine h.congr_deriv ?_
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, coords3_twistedBand_fst,
      coords3_twistedBand_snd]
    linear_combination (-(twistedBandRadius k (s, t) * (2 * Real.pi * v₁))) *
      Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  have hG0 : (fun τ : ℝ =>
      (coords3 (twistedBand k (s + τ * v₁, t + τ * v₂))).2.1 *
        Real.cos (2 * Real.pi * (s + τ * v₁)) -
      (coords3 (twistedBand k (s + τ * v₁, t + τ * v₂))).1 *
        Real.sin (2 * Real.pi * (s + τ * v₁))) = fun _ => 0 := by
    funext τ
    simp only [coords3_twistedBand_fst, coords3_twistedBand_snd]
    ring
  rw [hG0] at hG
  have hv₁ : v₁ = 0 := by
    have h1 := hG.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h2 : twistedBandRadius k (s, t) * (2 * Real.pi) * v₁ = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  subst hv₁
  -- the velocity across the band
  have hseg : HasDerivAt (fun τ : ℝ => coords3 (twistedBand k (s + τ * 0, t + τ * v₂)))
      ((v₂ / 2) • planeCircle (2 * Real.pi * s) +
        (-(v₂ / 2)) • parallelCurve k (2 * Real.pi * s)) 0 := by
    have ha : HasDerivAt (fun τ : ℝ => (1 + (t + τ * v₂)) / 2) (v₂ / 2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add t).const_add 1).div_const 2
    have hb : HasDerivAt (fun τ : ℝ => (1 - (t + τ * v₂)) / 2) (-(v₂ / 2)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add t).const_sub 1).div_const 2
      simpa [neg_div] using this
    have h := (ha.smul_const (planeCircle (2 * Real.pi * s))).add
      (hb.smul_const (parallelCurve k (2 * Real.pi * s)))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
    simp only [coords3_twistedBand, mul_zero, add_zero]
    rfl
  have h3 := hseg.unique hc
  have h4 : (v₂ / 2) • (planeCircle (2 * Real.pi * s) - parallelCurve k (2 * Real.pi * s)) = 0 := by
    rw [← h3]
    module
  have hv₂ : v₂ = 0 := by
    rcases smul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exact absurd (sub_eq_zero.1 h5) (planeCircle_ne_parallelCurve k _ _)
  rw [hv₂]
  rfl

/-- The twisted band is a family of bands (with one band). -/
theorem isBandFamily_twistedBand (k : ℤ) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twistedBand k) := by
  refine ⟨fun _ => (contDiff_twistedBand k).contMDiff, fun _ s t => twistedBand_add_one k s t,
    fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, twistedBand_eq_imp k ht ht' h⟩,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩
  rw [mfderiv_eq_fderiv]
  exact injective_fderiv_twistedBand k ht

/-- The edge `t = 1` of the twisted band is the unit circle of the plane `z = 0`. -/
theorem edgeCurve_twistedBand_one (k : ℤ) (s : ℝ) :
    edgeCurve (fun _ : Fin 1 => twistedBand k) 0 1 s = planeCircle (2 * Real.pi * s) := by
  unfold edgeCurve
  rw [coords3_twistedBand]
  simp

/-- The edge `t = -1` of the twisted band is the curve winding `k` times around the circle. -/
theorem edgeCurve_twistedBand_neg_one (k : ℤ) (s : ℝ) :
    edgeCurve (fun _ : Fin 1 => twistedBand k) 0 (-1) s = parallelCurve k (2 * Real.pi * s) := by
  unfold edgeCurve
  rw [coords3_twistedBand]
  simp

/-- **The framing integral of the twisted band.**  The Gauss linking integral of the two edges
of the band with `k` full twists is `4πk`. -/
theorem gaussLinking_edgeCurve_twistedBand (k : ℤ) :
    gaussLinking 1 (edgeCurve (fun _ : Fin 1 => twistedBand k) 0 1)
      (edgeCurve (fun _ : Fin 1 => twistedBand k) 0 (-1)) = 4 * Real.pi * k := by
  have e1 : edgeCurve (fun _ : Fin 1 => twistedBand k) 0 1 =
      fun s => planeCircle (2 * Real.pi * s) := funext (edgeCurve_twistedBand_one k)
  have e2 : edgeCurve (fun _ : Fin 1 => twistedBand k) 0 (-1) =
      fun s => parallelCurve k (2 * Real.pi * s) := funext (edgeCurve_twistedBand_neg_one k)
  have hpi := Real.pi_pos
  have h := gaussLinking_comp_mul_left (by positivity : (2 * Real.pi) ≠ 0) (2 * Real.pi)
    planeCircle (parallelCurve k)
  rw [div_self (by positivity)] at h
  have hH : gaussLinking (2 * Real.pi) planeCircle
      (fun t => (1 + Real.cos t, 0, Real.sin t)) = -(4 * Real.pi) := gaussLinking_hopf_eq
  rw [e1, e2, h, gaussLinking_planeCircle_parallelCurve, hH]
  ring

end Skein

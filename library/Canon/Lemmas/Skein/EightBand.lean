/-
An annulus in the thickened plane over the figure-eight curve.
-/
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Skein.TwistBands

/-!
# An annulus over the figure-eight curve

The figure-eight curve `t ↦ (sin t, sin 2t)` crosses itself at the origin, at the parameters `0`
and `π`.  At the height `1 / 2 + cos t / 4` over its point of parameter `t` runs a closed curve in
the thickened plane `ℝ² × [0, 1]` without double points, whose branch through the parameter `0`
lies above its branch through the parameter `π`.

* `Skein.eightStrip`, `Skein.eightHeight`: a narrow strip of the plane along the figure-eight curve
  and the height of the annulus over it.
* `Skein.eightBand`: they form an embedded annulus in the interior of the thickened plane.
* `Skein.eightBand_height`: a curve in this annulus over the figure-eight curve is above the middle
  level at the parameter `0` and below it at the parameter `π`.
-/

open scoped Manifold ContDiff
open Diagram (eightCurve)

noncomputable section

namespace Skein

/-- A strip of the plane along the figure-eight curve: the point of parameter `(s, u)` lies at `u`
times the eighth part of a normal vector from the point of parameter `s` of the curve. -/
def eightStrip (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin x.1 - x.2 / 8 * Real.cos (2 * x.1), Real.sin (2 * x.1) + x.2 / 16 * Real.cos x.1]

/-- The height of the annulus over the strip. -/
def eightHeight (s : ℝ) : unitInterval :=
  ⟨1 / 2 + Real.cos s / 4, by linarith [Real.neg_one_le_cos s], by linarith [Real.cos_le_one s]⟩

/-- The core of the strip is the figure-eight curve. -/
theorem eightStrip_core (s : ℝ) : eightStrip (s, 0) = eightCurve s := by
  simp [eightStrip, eightCurve]

/-- The strip is a smooth map. -/
theorem contDiff_eightStrip : ContDiff ℝ ∞ eightStrip := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_sin.comp contDiff_fst).sub ((contDiff_snd.div_const 8).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).add
      ((contDiff_snd.div_const 16).mul (Real.contDiff_cos.comp contDiff_fst))

/-- The determinant of the two partial derivatives of the strip is positive. -/
theorem eightStrip_det_pos (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (Real.cos s + u * (Real.sin (2 * s) / 4)) * (Real.cos s / 16) +
      (2 * Real.cos (2 * s) - u * (Real.sin s / 16)) * (Real.cos (2 * s) / 8) := by
  have h := Real.sin_sq_add_cos_sq s
  rw [Real.sin_two_mul, Real.cos_two_mul]
  set x := Real.sin s
  set y := Real.cos s
  have hy : y ^ 2 = 1 - x ^ 2 := by linarith
  have e : (y + u * (2 * x * y / 4)) * (y / 16) +
      (2 * (2 * y ^ 2 - 1) - u * (x / 16)) * ((2 * y ^ 2 - 1) / 8) =
      (5 - 17 * x ^ 2 + 16 * (x ^ 2) ^ 2 + u * (x * (3 - 2 * x ^ 2)) / 8) / 16 := by
    linear_combination (1 / 16 + u * x / 32 + (4 * y ^ 2 + 4 * (1 - x ^ 2) - 4) / 4 -
      u * x / 64) * hy
  rw [e]
  have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have h1 : (x * (3 - 2 * x ^ 2)) ^ 2 ≤ 2 := by
    have : (x ^ 2 - 2) * (2 * x ^ 2 - 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have h2 : |u * (x * (3 - 2 * x ^ 2))| ≤ 3 / 2 := by
    rw [abs_mul]
    have h3 := abs_le_of_sq_le_sq (h1.trans (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)) (by norm_num)
    have h4 := abs_le.2 hu
    calc |u| * |x * (3 - 2 * x ^ 2)| ≤ 1 * (3 / 2) := by gcongr
      _ = 3 / 2 := one_mul _
  have h3 := (abs_le.1 h2).1
  nlinarith [sq_nonneg (4 * x ^ 2 - 17 / 8)]

/-- The normal field along the figure-eight curve that spans the strip. -/
def eightNormal (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.cos (2 * t) / 8, Real.cos t / 16]

/-- The strip is the band of this field. -/
theorem eightStrip_eq_bandMap : eightStrip = NormalBand.bandMap eightCurve eightNormal := by
  funext x
  ext i
  fin_cases i <;> simp [eightStrip, eightCurve, NormalBand.bandMap, eightNormal] <;> ring

/-- The normal field is smooth. -/
theorem contDiff_eightNormal : ContDiff ℝ ∞ eightNormal := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.div_const 8
  · exact Real.contDiff_cos.div_const 16

/-- The derivative of the normal field. -/
theorem hasDerivAt_eightNormal (s : ℝ) : HasDerivAt eightNormal
    (!₂[Real.sin (2 * s) / 4, -Real.sin s / 16] : EuclideanSpace ℝ (Fin 2)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine ((((hasDerivAt_id s).const_mul 2).cos).neg.div_const 8).congr_deriv ?_
    simp only [id, mul_one, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · exact (Real.hasDerivAt_cos s).div_const 16

/-- The two partial derivatives of the strip are linearly independent. -/
theorem linearIndependent_eightStrip (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    LinearIndependent ℝ ![deriv eightCurve s + u • deriv eightNormal s, eightNormal s] := by
  rw [(Diagram.hasDerivAt_eightCurve s).deriv, (hasDerivAt_eightNormal s).deriv]
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [eightNormal] at e0 e1
  have ha : a = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (eightStrip_det_pos s hu).ne'
    linear_combination Real.cos s / 16 * e0 + Real.cos (2 * s) / 8 * e1
  subst ha
  refine ⟨rfl, ?_⟩
  have e0' : b * Real.cos (2 * s) = 0 := by linear_combination -8 * e0
  have e1' : b * Real.cos s = 0 := by linear_combination 16 * e1
  linear_combination -e0' + 2 * Real.cos s * e1' + b * Real.cos_two_mul s

/-- The differential of the strip is injective: it is nowhere folded. -/
theorem injective_mfderiv_eightStrip (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) eightStrip (s, u)) := by
  have h := (NormalBand.hasStrictFDerivAt_bandMap (Diagram.contDiff_eightCurve.of_le (by simp))
    (contDiff_eightNormal.of_le (by simp)) (s, u)).hasFDerivAt
  have h1 : fderiv ℝ eightStrip (s, u) = NormalBand.bandDeriv eightCurve eightNormal (s, u) := by
    rw [eightStrip_eq_bandMap]
    exact h.fderiv
  have key : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) eightStrip (s, u) :
      ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = NormalBand.bandDeriv eightCurve eightNormal (s, u) := by
    rw [mfderiv_eq_fderiv, h1]
    rfl
  have hinj : Function.Injective (NormalBand.bandDeriv eightCurve eightNormal (s, u)) :=
    NormalBand.bandDeriv_injective (linearIndependent_eightStrip s hu)
  intro x y hxy
  refine hinj ?_
  rw [← congrFun key x, ← congrFun key y]
  exact hxy

/-- Together with the height the strip is injective modulo `2π`. -/
theorem injOn_eightBand : Set.InjOn (fun x : ℝ × ℝ => (eightStrip x, eightHeight x.1))
    {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} := by
  rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨t, w⟩ ⟨ht, hw⟩ h
  have hc : Real.cos s = Real.cos t := by
    have := congrArg (fun q => ((Prod.snd q : unitInterval) : ℝ)) h
    simpa [eightHeight] using this
  have e0 := congrFun (congrArg (fun q => WithLp.ofLp (Prod.fst q)) h) 0
  have e1 := congrFun (congrArg (fun q => WithLp.ofLp (Prod.fst q)) h) 1
  simp only [eightStrip, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_two_mul,
    Real.cos_two_mul, hc] at e0 e1 hs hu ht hw
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 := Real.sin_sq_add_cos_sq t
  rw [hc] at h1
  have hprod : (Real.sin s - Real.sin t) * (Real.sin s + Real.sin t) = 0 := by
    linear_combination h1 - h2
  have key : Real.sin s = Real.sin t ∧ u = w := by
    rcases mul_eq_zero.1 hprod with h3 | h3
    · have h4 : (u - w) * Real.cos t = 0 := by linear_combination 16 * e1 - 32 * Real.cos t * h3
      have h5 : (u - w) * (2 * Real.cos t ^ 2 - 1) = 0 := by linear_combination 8 * h3 - 8 * e0
      exact ⟨sub_eq_zero.1 h3, sub_eq_zero.1 (by linear_combination 2 * Real.cos t * h4 - h5)⟩
    · have h4 : Real.cos t * (4 * Real.sin s + (u - w) / 16) = 0 := by
        linear_combination e1 + 2 * Real.cos t * h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · have h6 : Real.sin s = (w - u) / 16 := by
          rw [h5] at e0
          linear_combination e0 / 2 + h3 / 2
        rw [h5, h6] at h1
        nlinarith [hu.1, hu.2, hw.1, hw.2]
      · have h6 : (u - w) * ((2 * Real.cos t ^ 2 - 1) / 8 + 1 / 32) = 0 := by
          linear_combination h5 / 2 - e0 - h3
        have h7 : Real.sin s = (w - u) / 64 := by linear_combination h5 / 4
        have h8 : u - w = 0 := (mul_eq_zero.1 h6).resolve_right (by
          rw [h7] at h1
          nlinarith [hu.1, hu.2, hw.1, hw.2])
        exact ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc key.1
  have hk0 : k = 0 := by
    have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * Real.pi)
      (by linarith [hs.1, hs.2, ht.1, ht.2]) (by positivity)
    have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right (a := 2 * Real.pi)
      (by linarith [hs.1, hs.2, ht.1, ht.2]) (by positivity)
    have h5 : k < 1 := by exact_mod_cast h3
    have h6 : -1 < k := by exact_mod_cast h4
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [hk, key.2]

/-- **An embedded annulus over the figure-eight curve** in the interior of the thickened plane. -/
theorem eightBand :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞
        (fun x : ℝ × ℝ => (eightStrip x, eightHeight x.1)) ∧
      (∀ s u, (eightStrip (s + 2 * Real.pi, u), eightHeight (s + 2 * Real.pi)) =
        (eightStrip (s, u), eightHeight s)) ∧
      (∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
          (fun x : ℝ × ℝ => (eightStrip x, eightHeight x.1)) (s, u))) ∧
      Set.InjOn (fun x : ℝ × ℝ => (eightStrip x, eightHeight x.1))
        {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} ∧
      ∀ s u, (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)).IsInteriorPoint
        (eightStrip (s, u), eightHeight s) := by
  refine prodMk_band (g := fun x => eightHeight x.1) contDiff_eightStrip
    (contDiff_const.add ((Real.contDiff_cos.comp contDiff_fst).div_const 4))
    (fun s u => ⟨?_, ?_⟩) (fun s u hu v hv _ => ?_) injOn_eightBand fun x => ?_
  · have h : 2 * (s + 2 * Real.pi) = 2 * s + 2 * Real.pi + 2 * Real.pi := by ring
    simp only [eightStrip, Real.sin_add_two_pi, Real.cos_add_two_pi, h]
  · exact Subtype.ext (by simp [eightHeight])
  · have h := injective_mfderiv_eightStrip s hu
    rw [mfderiv_eq_fderiv] at h
    exact h (hv.trans (map_zero _).symm)
  · constructor
    · show 0 < 1 / 2 + Real.cos x.1 / 4
      linarith [Real.neg_one_le_cos x.1]
    · show 1 / 2 + Real.cos x.1 / 4 < 1
      linarith [Real.cos_le_one x.1]

/-- Where the strip covers a point of the figure-eight curve outside its two extreme parts, the
height is not `1 / 2`. -/
theorem cos_ne_zero_of_eightStrip_eq {s t u : ℝ} (hu : |u| ≤ 1)
    (h : eightStrip (t, u) = eightCurve s) (hs : |Real.sin s| ≤ 1 / 2) : Real.cos t ≠ 0 := by
  intro hc
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  simp only [eightStrip, eightCurve, Matrix.cons_val_zero, Real.cos_two_mul, hc] at e0
  have h1 := Real.sin_sq_add_cos_sq t
  rw [hc] at h1
  have hs' := abs_le.1 hs
  have hu' := abs_le.1 hu
  have h2 : Real.sin t = Real.sin s - u / 8 := by linear_combination e0
  rw [h2] at h1
  nlinarith [hs'.1, hs'.2, hu'.1, hu'.2]

/-- Where the strip covers a point of parameter `s` of the figure-eight curve, away from its double
point, the height is on the same side of `1 / 2` as at the parameter `s`. -/
theorem cos_mul_cos_pos_of_eightStrip_eq {s t u : ℝ} (hu : |u| ≤ 1)
    (h : eightStrip (t, u) = eightCurve s) (hs : 1 / 2 ≤ Real.sin s) (hc : Real.cos s ≠ 0) :
    0 < Real.cos t * Real.cos s := by
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  simp only [eightStrip, eightCurve, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sin_two_mul] at e0 e1
  have hu' := abs_le.1 hu
  have h1 : 1 / 4 ≤ Real.sin t := by
    have := Real.neg_one_le_cos (2 * t)
    have := Real.cos_le_one (2 * t)
    nlinarith
  have h2 : 0 < 2 * Real.sin t + u / 16 := by linarith [hu'.1]
  have h3 : 0 < (2 * Real.sin t + u / 16) * (Real.cos t * Real.cos s) := by
    have e : (2 * Real.sin t + u / 16) * (Real.cos t * Real.cos s) =
        2 * Real.sin s * Real.cos s ^ 2 := by linear_combination Real.cos s * e1
    rw [e]
    positivity
  exact (mul_pos_iff_of_pos_left h2).1 h3

/-- **The branch through `0` is the upper one:** a curve in the annulus that follows the
figure-eight curve lies above the level `1 / 2` at the parameter `0` and below it at `π`. -/
theorem eightBand_height {γ : ℝ → EuclideanSpace ℝ (Fin 2) × unitInterval} (hγ : Continuous γ)
    (hcore : ∀ s, (γ s).1 = eightCurve s)
    (hmem : ∀ s, ∃ t u, |u| ≤ 1 ∧ (eightStrip (t, u), eightHeight t) = γ s) :
    1 / 2 < ((γ 0).2 : ℝ) ∧ ((γ Real.pi).2 : ℝ) < 1 / 2 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun s => ((γ s).2 : ℝ) := continuous_subtype_val.comp (by fun_prop)
  have hheight (s : ℝ) : ∃ t u, |u| ≤ 1 ∧ eightStrip (t, u) = eightCurve s ∧
      ((γ s).2 : ℝ) = 1 / 2 + Real.cos t / 4 := by
    obtain ⟨t, u, hu, h⟩ := hmem s
    exact ⟨t, u, hu, (congrArg Prod.fst h).trans (hcore s), by rw [← h]; rfl⟩
  have hne (s : ℝ) (hs : |Real.sin s| ≤ 1 / 2) : ((γ s).2 : ℝ) ≠ 1 / 2 := fun h1 => by
    obtain ⟨t, u, hu, h, h2⟩ := hheight s
    exact cos_ne_zero_of_eightStrip_eq hu h hs (by linarith)
  have hsign (s : ℝ) (hs : 1 / 2 ≤ Real.sin s) (h0 : Real.cos s ≠ 0) :
      0 < (((γ s).2 : ℝ) - 1 / 2) * Real.cos s := by
    obtain ⟨t, u, hu, h, h2⟩ := hheight s
    have := cos_mul_cos_pos_of_eightStrip_eq hu h hs h0
    rw [h2]
    linarith
  have hsin (s : ℝ) (hs : s ∈ Set.Icc 0 (Real.pi / 6)) : |Real.sin s| ≤ 1 / 2 := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])),
      ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1]) (by linarith) hs.2
  have hcos : 0 < Real.cos (Real.pi / 6) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  constructor
  · have h1 := hsign (Real.pi / 6) Real.sin_pi_div_six.ge hcos.ne'
    have h2 := (mul_pos_iff_of_pos_right hcos).1 h1
    by_contra hcon
    obtain ⟨s, hs, h3⟩ := intermediate_value_Icc (by positivity : 0 ≤ Real.pi / 6) hc.continuousOn
      ⟨not_lt.1 hcon, by linarith⟩
    exact hne s (hsin s hs) h3
  · have h1 := hsign (Real.pi - Real.pi / 6) (by rw [Real.sin_pi_sub, Real.sin_pi_div_six])
      (by rw [Real.cos_pi_sub]; linarith)
    rw [Real.cos_pi_sub] at h1
    have h2 : ((γ (Real.pi - Real.pi / 6)).2 : ℝ) < 1 / 2 := by nlinarith
    by_contra hcon
    obtain ⟨s, hs, h3⟩ := intermediate_value_Icc (by linarith : Real.pi - Real.pi / 6 ≤ Real.pi)
      hc.continuousOn ⟨h2.le, not_lt.1 hcon⟩
    refine hne s ?_ h3
    rw [← Real.sin_pi_sub]
    exact hsin _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

end Skein

end

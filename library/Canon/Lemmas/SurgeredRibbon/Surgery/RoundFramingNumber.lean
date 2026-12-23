/-
The linking number of a round circle with its push-off along a framing that turns about it.
-/
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.SurgeredRibbon.Surgery.RoundCircle

/-!
# The framing number of the round ribbons

The round circle with the framing that turns `k` times about it links its push-off `k` times.

## Main results

* `RibbonGraphB.sphereLinkingNumber_corePair_roundCircle`
-/

open scoped Manifold ContDiff unitInterval
open Set Metric

noncomputable section

namespace RibbonGraphB

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The last two coordinates of the point that goes to a push-off of the round circle, up to a
positive factor. -/
theorem exists_roundPlacement_symm_apply {q : ℝ × ℝ × ℝ} {ρ δ : ℝ} (hρ : 0 < ρ) (k : ℤ) (s : ℝ) :
    ∃ c > (0 : ℝ), ∀ y : S3, roundPlacement q hρ y =
        CGP.sphereChart (roundCircle q ρ s + δ • roundFraming k s) →
      (y : EuclideanSpace ℝ (Fin 4)) 2 = c * (δ * Real.cos (2 * Real.pi * k * s)) ∧
      (y : EuclideanSpace ℝ (Fin 4)) 3 =
        c * (δ * (Real.sin (2 * Real.pi * k * s) + δ / ρ / 2)) := by
  set e := δ / ρ with he
  set θ := 2 * Real.pi * s
  set η := 2 * Real.pi * k * s
  set u : EuclideanSpace ℝ (Fin 3) := !₂[e * Real.cos η, (1 + e * Real.sin η) * Real.cos θ,
    (1 + e * Real.sin η) * Real.sin θ] with hu
  have hδ : δ = ρ * e := by
    rw [he]
    field_simp
  have hn : ‖u‖ ^ 2 = e ^ 2 + 2 * e * Real.sin η + 1 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (1 + e * Real.sin η) ^ 2 * Real.cos_sq_add_sin_sq θ +
      e ^ 2 * Real.cos_sq_add_sin_sq η
  refine ⟨2 / (ρ * (‖u‖ ^ 2 + 1)), by positivity, fun y hy => ?_⟩
  have h0 : CGP.SphereSimilarity.diffeomorph hρ.ne' !₂[q.1, q.2.1, q.2.2] (cycleDiffeomorph y) =
      CGP.SphereSimilarity.diffeomorph hρ.ne' !₂[q.1, q.2.1, q.2.2] (Knot.stereoInv u) := by
    rw [← roundPlacement_apply q hρ, hy, CGP.SphereSimilarity.diffeomorph_stereoInv,
      CGP.sphereChart]
    congr 1
    ext j
    fin_cases j <;> simp [roundCircle, roundFraming, hu, hδ] <;> ring
  have h1 := (CGP.SphereSimilarity.diffeomorph hρ.ne' _).injective h0
  have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 2 * (e * Real.cos η) / (‖u‖ ^ 2 + 1) := by
    have h := congrArg (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4)) 0) h1
    simp only [coe_cycleDiffeomorph, Knot.stereoInv_apply] at h
    exact h
  have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) := by
    have h := congrArg (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4)) 3) h1
    simp only [coe_cycleDiffeomorph, Knot.stereoInv_apply] at h
    exact h
  have hpos : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [h2, h3, hδ]
  constructor
  · field_simp
  · field_simp
    rw [hn]
    ring

/-- **The framing number of the round ribbons.**  If the parallel of a tube of the round circle is
its push-off by less than its diameter along the framing that turns `k` times, the circle links the
parallel `k` times. -/
theorem sphereLinkingNumber_corePair_roundCircle {q : ℝ × ℝ × ℝ} {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδρ : δ < 2 * ρ) {k : ℤ} {K : Knot.Link (𝓡 3) S3 1}
    (hK : ∀ t, K 0 t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi)))) (A : Knot.Tube K)
    (hA : ∀ s, A 0 (2 * Real.pi * s, 1) =
      CGP.sphereChart (roundCircle q ρ s + δ • roundFraming k s)) :
    (A.corePair 0).sphereLinkingNumber 0 1 = k := by
  set P := roundPlacement q hρ with hP
  let T : Knot.Tube greatCircle := (A.mapDiffeo P.symm).copy greatCircle fun i t => by
    refine P.injective ((roundPlacement_greatCircle q hρ i t).trans ?_)
    rw [← hK, Subsingleton.elim i 0]
    exact (P.apply_symm_apply _).symm
  rw [← Export.SphereGluing.sphereLinkingNumber_corePair_of_eq (T := A) (T' := T) P.symm
    (preserves_roundPlacement q hρ).diffeomorph_symm (i := 0) (j := 0) fun _ => rfl]
  refine Multiplicative.ofAdd.injective ?_
  rw [← groupEquivOfEq_parallelLoop_eq_sphereLinkingNumber]
  choose c hc hcy using exists_roundPlacement_symm_apply (q := q) (δ := δ) hρ k
  let w : ℝ → ℂ := fun s =>
    1 + ((δ / ρ / 2 : ℝ) : ℂ) * Complex.I * Complex.exp (-((2 * Real.pi * k * s : ℝ) * Complex.I))
  have hw : ∀ s, 0 < (w s).re := fun s => by
    have h1 : (w s).re = 1 + δ / ρ / 2 * Real.sin (2 * Real.pi * k * s) := by
      show (1 + ((δ / ρ / 2 : ℝ) : ℂ) * Complex.I *
        Complex.exp (-((2 * Real.pi * k * s : ℝ) * Complex.I))).re = _
      rw [← neg_mul, ← Complex.ofReal_neg, mul_assoc, Complex.add_re, Complex.re_ofReal_mul,
        Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg, Complex.one_re]
    have h2 : δ / ρ / 2 < 1 := by
      rw [div_div, div_lt_one (by positivity)]
      linarith
    rw [h1]
    nlinarith [Real.neg_one_le_sin (2 * Real.pi * k * s), div_pos (div_pos hδ hρ) two_pos]
  have hwc : Continuous fun s => (w s).arg := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    refine (Complex.continuousAt_arg (Or.inl (hw s))).comp ?_
    exact Continuous.continuousAt (by fun_prop)
  have hpol : ∀ s, ((‖w s‖ : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * k * s + (w s).arg : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((2 * Real.pi * k * s : ℝ) * Complex.I) + ((δ / ρ / 2 : ℝ) : ℂ) * Complex.I :=
    fun s => by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm,
        Complex.norm_mul_exp_arg_mul_I]
      simp only [w]
      rw [mul_add, mul_one, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]
  refine ((Sphere3.groupEquivOfEq_eq_iff (range_greatCircle 0) _
    ⟨fun s => 2 * Real.pi * k * s + (w s).arg,
      (continuous_const.mul continuous_subtype_val).add (hwc.comp continuous_subtype_val)⟩
    (fun s => c s * δ * ‖w s‖) (fun s => ?_) (fun s => ?_) (fun s => ?_) k).2 ?_)
  · exact mul_pos (mul_pos (hc _) hδ) (norm_pos_iff.2 fun h => by simpa [h] using hw s)
  · have h := congrArg Complex.re (hpol s)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.add_re,
      Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at h
    rw [mul_assoc, ContinuousMap.coe_mk, h, mul_assoc]
    refine (hcy s _ ?_).1
    exact (P.apply_symm_apply _).trans (hA s)
  · have h := congrArg Complex.im (hpol s)
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.add_im,
      Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h
    rw [mul_assoc, ContinuousMap.coe_mk, h, mul_assoc]
    refine (hcy s _ ?_).2
    exact (P.apply_symm_apply _).trans (hA s)
  · have h1 : w 1 = w 0 := by
      simp only [w]
      congr 2
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      push_cast
      ring
    simp [h1]
    ring

/-- The framing number of a round component with the framing that turns `k` times. -/
theorem sphereLinkingNumber_corePair_of_round {q : ℝ × ℝ × ℝ} {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδρ : δ < 2 * ρ) {k : ℤ} {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {i : Fin m}
    (hL : ∀ t, L i t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi)))) (A : Knot.Tube L)
    (hA : ∀ s, A i (2 * Real.pi * s, 1) =
      CGP.sphereChart (roundCircle q ρ s + δ • roundFraming k s)) :
    (A.corePair i).sphereLinkingNumber 0 1 = k := by
  let e : Fin 1 ↪ Fin m := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let T : Knot.Tube (L.sublink e) :=
    (A.relabel e fun _ => false).copy (L.sublink e) fun _ _ => rfl
  rw [← sphereLinkingNumber_corePair_roundCircle hρ hδ hδρ (K := L.sublink e) hL T hA,
    show T.corePair 0 = A.corePair i from Knot.Link.ext fun _ _ => rfl]

/-- A round component does not link a component off the cube around it. -/
theorem sphereLinkingNumber_eq_zero_of_round {q : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ}
    (L : Knot.Link (𝓡 3) S3 m) {j k : Fin m}
    (hk : ∀ t, L k t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi))))
    (hj : ∀ t, L j t ∉ CGP.sphereChart '' closedBall q ρ) : L.sphereLinkingNumber j k = 0 := by
  let D : ℂ → ℝ × ℝ × ℝ := fun w => (q.1, q.2.1 + ρ * w.re, q.2.2 + ρ * w.im)
  have hD : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ D := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    exact contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul h1)).prodMk
      (contDiff_const.add (contDiff_const.mul h2)))
  refine L.sphereLinkingNumber_eq_zero_of_disc j k (d := fun w => CGP.sphereChart (D w))
    (contMDiff_stereoInv_coords.comp hD) (fun t => ?_) ?_
  · rw [hk, Complex.exp_mul_I]
    congr 1
    simp only [D, roundCircle]
    rw [mul_div_cancel₀ t (by positivity)]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · rintro w hw ⟨t, ht⟩
    refine hj t ⟨D w, ?_, ht.symm⟩
    rw [mem_closedBall_space]
    rw [mem_closedBall_zero_iff] at hw
    have h1 := (Complex.abs_re_le_norm w).trans hw
    have h2 := (Complex.abs_im_le_norm w).trans hw
    simp only [D, sub_self, abs_zero, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
    exact ⟨hρ.le, by nlinarith, by nlinarith⟩

end RibbonGraphB

import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.FiniteType.SingularKnot

/-!
# The meridian circle of radius three of the unknot

Run backwards it is carried to a circle of the product of the circle and the two-sphere by zero
surgery on the unknot, and it links the unknot `-1` times.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real Function Filter

namespace Canon.CircleSurgery

/-- The meridian circle of radius three of the unknot, run backwards, as a link. -/
def zeroLocus : Link where
  numComponents := 1
  curve _ t := circleTube 0 (0, (3 : ℝ) * unitPoint (-t))
  smooth _ := (contDiff_circleTube 0).comp (contDiff_const.prodMk (by
    simp only [unitPoint, Circle.coe_exp]
    exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_neg)).mul contDiff_const).cexp)))
  periodic _ t := by
    simp [unitPoint, add_comm, Circle.exp_sub, ← sub_eq_add_neg, mul_sub]
  deriv_ne_zero _ t h := by
    have hw : HasDerivAt (fun s : ℝ => ((3 : ℝ) : ℂ) * Complex.exp ((2 * π * -s : ℝ) * Complex.I))
        ((3 : ℝ) * (Complex.exp ((2 * π * -t : ℝ) * Complex.I) *
          (((2 * π * -1 : ℝ) : ℂ) * Complex.I))) t := by
      refine (HasDerivAt.cexp ?_).const_mul _
      exact (((hasDerivAt_id t).neg.const_mul (2 * π)).ofReal_comp).mul_const _
    have hc := ((contDiff_circleTube 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk hw)
    have h' := (fderiv_circleTube_bijective 0 _).1 ((hc.deriv.symm.trans (by
      simpa [unitPoint, Function.comp_def, Complex.exp_neg] using h)).trans (map_zero _).symm)
    simp [Complex.exp_ne_zero, pi_ne_zero] at h'
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim (α := Fin 1) i j, ?_⟩
    obtain ⟨he, -⟩ := (circleTube_eq_iff _ _ _).1 h
    have he' : Circle.exp (2 * π * -s) = Circle.exp (2 * π * -t) := by
      refine Circle.ext ?_
      have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (show (3 : ℝ) ≠ 0 by norm_num)) he
      exact this
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he'
    refine ⟨n, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    linear_combination hn

/-- The meridian circle is carried to the circle over `(3/5, 0, -4/5)`, against the parameter. -/
lemma flatExterior_zeroLocus (j : Fin zeroLocus.numComponents) (t : ℝ) :
    flatExterior (toSphereThree (zeroLocus.curve j t)) = stereoProd 1 (-t, 3) := by
  have h := isSurgeryGluing_flat.gluing ⟨0, Nat.zero_lt_one⟩ (-t) 0 3 (by norm_num)
  rw [show (((3 : ℝ) : ℂ) * unitPoint 0) = 3 by simp [unitPoint]] at h
  exact h.symm

lemma zeroLocus_notMem (j : Fin zeroLocus.numComponents) (t : ℝ) :
    zeroLocus.curve j t ∉ (Link.unlink 1).image := by
  simp only [Link.image, mem_iUnion, mem_range, not_exists]
  intro i s h
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  rw [← circleTube_zero 0] at h
  have he : ((3 : ℝ) : ℂ) * (Circle.exp (2 * π * -t) : ℂ) = 0 :=
    ((circleTube_eq_iff _ _ _).1 h).1.symm
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by norm_num)) (Circle.coe_ne_zero _) he

lemma areDisjointLoops_zeroLocus (i : Fin (Link.unlink 1).numComponents)
    (j : Fin zeroLocus.numComponents) :
    AreDisjointLoops (zeroLocus.curve j) ((Link.unlink 1).curve i) where
  contDiff_left := (zeroLocus.smooth j).of_le (by simp)
  contDiff_right := ((Link.unlink 1).smooth i).of_le (by simp)
  periodic_left := zeroLocus.periodic j
  periodic_right := (Link.unlink 1).periodic i
  apply_ne s t h := zeroLocus_notMem j s (mem_iUnion.2 ⟨i, t, h.symm⟩)

/-- The Gauss integral of the meridian circle run backwards and the unknot is `-1`. -/
lemma gaussLinkingIntegral_zeroLocus (i : Fin (Link.unlink 1).numComponents)
    (j : Fin zeroLocus.numComponents) :
    gaussLinkingIntegral (zeroLocus.curve j) ((Link.unlink 1).curve i) = -1 := by
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  refine (gaussLinkingIntegral_comm (areDisjointLoops_zeroLocus _ j)).symm.trans ?_
  rw [curve_unlink_one]
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    circleTube 0 (0, (exp q.1 : ℂ) * Complex.exp ((2 * π * q.2 : ℝ) * Complex.I))
  have hF : ContDiff ℝ ∞ F := (contDiff_circleTube 0).comp (contDiff_const.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_exp.comp contDiff_fst)).mul
      (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
        contDiff_const).cexp)))
  have hper : ∀ x : ℝ, Periodic (fun t => F (x, t)) 1 := fun x t => by
    simp only [F]
    have : Complex.exp ((2 * π * (t + 1) : ℝ) * Complex.I) =
        Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩
    rw [this]
  have hdis : ∀ x : ℝ, AreDisjointLoops HopfPair.horizontalCircle fun t => F (x, t) := fun x =>
    { contDiff_left := HopfPair.contDiff_horizontalCircle
      contDiff_right := (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      periodic_left := HopfPair.periodic_horizontalCircle
      periodic_right := hper x
      apply_ne := fun s t h => by
        rw [← curve_unlink_one, ← circleTube_zero 0] at h
        have he := ((circleTube_eq_iff _ _ _).1 h).1
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos x).ne') (Complex.exp_ne_zero _)
          he.symm }
  have h3 : zeroLocus.curve j = fun t => F (log 3, -t) := by
    funext t
    simp [zeroLocus, F, unitPoint, exp_log, -Complex.ofReal_exp]
  rw [h3, gaussLinkingIntegral_comp_neg_right (hdis (log 3))]
  have h1 := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ : ℝ => HopfPair.horizontalCircle) (Δ := fun x t => F (x, t))
    (HopfPair.contDiff_horizontalCircle.continuous.comp continuous_snd)
    ((HopfPair.contDiff_horizontalCircle.continuous_deriv le_rfl).comp continuous_snd)
    hF.continuous (continuous_deriv_longitude hF) hdis (log 3) 0
  rw [h1, show (fun t => F (0, t)) = fun t => pairChart (longitudePair 1 (1, t)) by
    funext t; simp [F, circleTube, twistCoord, longitudePair], gauss_meridian]

/-- The meridian circle of radius three run backwards links the unknot `-1` times. -/
lemma linkingNumber_zeroLocus (i : Fin (Link.unlink 1).numComponents)
    (j : Fin zeroLocus.numComponents) :
    linkingNumber (areDisjointLoops_zeroLocus i j) = -1 :=
  linkingNumber_eq_of_eq_intCast _ (by simp [gaussLinkingIntegral_zeroLocus])

/-- The meridian circle of radius three of the unknot, run forwards, as a link. -/
def zeroLocusReversed : Link where
  numComponents := 1
  curve _ t := zeroLocus.curve ⟨0, Nat.zero_lt_one⟩ (-t)
  smooth _ := (zeroLocus.smooth _).comp contDiff_neg
  periodic _ t := by
    show zeroLocus.curve ⟨0, Nat.zero_lt_one⟩ (-(t + 1)) = _
    rw [show -(t + 1) = -t - 1 by ring]
    exact (zeroLocus.periodic _).sub_eq _
  deriv_ne_zero _ t := by
    rw [deriv_comp_neg, neg_ne_zero]
    exact zeroLocus.deriv_ne_zero _ _
  eq_imp i j s t h := ⟨Subsingleton.elim (α := Fin 1) i j, by
    obtain ⟨k, hk⟩ := (zeroLocus.eq_imp _ _ _ _ h).2
    exact ⟨-k, by push_cast; linarith⟩⟩

lemma areDisjointLoops_zeroLocusReversed (i : Fin (Link.unlink 1).numComponents)
    (j : Fin zeroLocusReversed.numComponents) :
    AreDisjointLoops (zeroLocusReversed.curve j) ((Link.unlink 1).curve i) where
  contDiff_left := (zeroLocusReversed.smooth j).of_le (by simp)
  contDiff_right := ((Link.unlink 1).smooth i).of_le (by simp)
  periodic_left := zeroLocusReversed.periodic j
  periodic_right := (Link.unlink 1).periodic i
  apply_ne s t h := zeroLocus_notMem ⟨0, Nat.zero_lt_one⟩ (-s) (mem_iUnion.2 ⟨i, t, h.symm⟩)

/-- Run forwards, it links the unknot once. -/
lemma linkingNumber_zeroLocusReversed (i : Fin (Link.unlink 1).numComponents)
    (j : Fin zeroLocusReversed.numComponents) :
    linkingNumber (areDisjointLoops_zeroLocusReversed i j) = 1 := by
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have hd := areDisjointLoops_zeroLocus i ⟨0, Nat.zero_lt_one⟩
  rw [show gaussLinkingIntegral (zeroLocusReversed.curve j) ((Link.unlink 1).curve i) =
      gaussLinkingIntegral ((Link.unlink 1).curve i) (zeroLocusReversed.curve j) from
    (gaussLinkingIntegral_comm (areDisjointLoops_zeroLocusReversed i j)).symm]
  show gaussLinkingIntegral _ (fun t => zeroLocus.curve ⟨0, Nat.zero_lt_one⟩ (-t)) = _
  rw [gaussLinkingIntegral_comp_neg_right hd.symm, gaussLinkingIntegral_comm hd,
    gaussLinkingIntegral_zeroLocus]
  norm_num

end Canon.CircleSurgery

end

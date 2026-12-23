import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotLocus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LinkingParity

/-!
# A small meridian circle of the first of two unlinked circles

Run backwards it links the first circle `-1` times and the second one not at all.

## Main results

* `Canon.CircleSurgery.linkingNumber_smallMeridian`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Real

namespace Canon.CircleSurgery

/-- The members of a smooth family of loops link a loop off them equally often. -/
lemma gaussLinkingIntegral_family_eq {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ F)
    (hp : ∀ x, Periodic (fun t => F (x, t)) 1) {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : ContDiff ℝ 1 δ) (hδp : Periodic δ 1) {a b : ℝ}
    (h : ∀ x ∈ uIcc a b, ∀ t s, F (x, t) ≠ δ s) :
    gaussLinkingIntegral (fun t => F (a, t)) δ = gaussLinkingIntegral (fun t => F (b, t)) δ := by
  have : PreconnectedSpace ↥(uIcc a b) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
  have hc : Continuous fun q : uIcc a b × ℝ => ((q.1 : ℝ), q.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact gaussLinkingIntegral_eq_of_homotopy (X := uIcc a b) (Γ := fun x t => F ((x : ℝ), t))
    (Δ := fun _ => δ) (hF.continuous.comp hc) ((continuous_deriv_longitude hF).comp hc)
    (hδ.continuous.comp continuous_snd) ((hδ.continuous_deriv le_rfl).comp continuous_snd)
    (fun x => ⟨(hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hδ, hp x, hδp,
      h x x.2⟩) ⟨a, left_mem_uIcc⟩ ⟨b, right_mem_uIcc⟩

/-- The meridian circle of radius one half of the first circle of the unlink, run backwards, as a
link. -/
def smallMeridian : Link where
  numComponents := 1
  curve _ t := circleTube 0 (0, ((1 / 2 : ℝ) : ℂ) * unitPoint (-t))
  smooth _ := (contDiff_circleTube 0).comp (contDiff_const.prodMk (by
    simp only [unitPoint, Circle.coe_exp]
    exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_neg)).mul contDiff_const).cexp)))
  periodic _ t := by
    simp [unitPoint, ← sub_eq_add_neg, Circle.exp_sub, mul_sub, add_comm]
  deriv_ne_zero _ t h := by
    have hw : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ) : ℂ) *
        Complex.exp ((2 * π * -s : ℝ) * Complex.I))
        ((1 / 2 : ℝ) * (Complex.exp ((2 * π * -t : ℝ) * Complex.I) *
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
    have he' : Circle.exp (2 * π * -s) = Circle.exp (2 * π * -t) :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (show (1 / 2 : ℝ) ≠ 0 by norm_num)) he)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he'
    refine ⟨n, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    linear_combination hn

/-- The small circle is in the ball of radius `19 / 10`, which the second circle avoids. -/
lemma norm_smallMeridian_le (j : Fin smallMeridian.numComponents) (t : ℝ) :
    ‖smallMeridian.curve j t‖ ≤ 19 / 10 := by
  show ‖circleTube 0 (0, ((1 / 2 : ℝ) : ℂ) * unitPoint (-t))‖ ≤ 19 / 10
  set z := ((1 / 2 : ℝ) : ℂ) * unitPoint (-t) with hz
  have hn : Complex.normSq z = 1 / 4 := by
    rw [hz, map_mul, unitPoint, Circle.normSq_coe, Complex.normSq_ofReal]; norm_num
  have hsum : z.re ^ 2 + z.im ^ 2 = 1 / 4 := by
    rw [← hn, Complex.normSq_apply]; ring
  have hs : 1.1 ≤ √(1 + Complex.normSq z) := by
    rw [hn]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have him : z.im ≤ 1 / 2 := by nlinarith [sq_nonneg z.re]
  have hd : 0 < √(1 + Complex.normSq z) - z.im := by linarith
  have e : circleTube 0 (0, z) =
      (√(1 + Complex.normSq z) - z.im)⁻¹ • (!₂[1, 0, z.re] : EuclideanSpace ℝ (Fin 3)) := by
    simp [circleTube, pairChart, twistCoord]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd,
    EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (y := (1.12 : ℝ) ^ 2) ?_).trans ?_
  · simp [Fin.sum_univ_three]
    nlinarith [sq_nonneg z.im]
  · rw [Real.sqrt_sq (by norm_num)]
    linarith

/-- The second circle of the unlink avoids that ball. -/
lemma lt_norm_curve_one (t : ℝ) :
    19 / 10 < ‖(Link.unlink 2).curve (⟨1, by decide⟩ : Fin 2) t‖ := by
  have h : |(Link.unlink 2).curve (⟨1, by decide⟩ : Fin 2) t 0| ≤
      ‖(Link.unlink 2).curve (⟨1, by decide⟩ : Fin 2) t‖ := by
    simpa using PiLp.norm_apply_le ((Link.unlink 2).curve (⟨1, by decide⟩ : Fin 2) t) 0
  simp [Link.unlink, Link.unitCircleAt] at h ⊢
  have := Real.neg_one_le_cos (2 * π * t)
  linarith [le_abs_self (3 + Real.cos (2 * π * t))]

/-- The first circle of two is that of the unknot. -/
lemma curve_unlink_two_zero :
    (Link.unlink 2).curve (⟨0, by decide⟩ : Fin 2) =
      (Link.unlink 1).curve ⟨0, Nat.zero_lt_one⟩ :=
  rfl

lemma areDisjointLoops_smallMeridian (i : Fin (Link.unlink 2).numComponents)
    (j : Fin smallMeridian.numComponents) :
    AreDisjointLoops (smallMeridian.curve j) ((Link.unlink 2).curve i) where
  contDiff_left := (smallMeridian.smooth j).of_le (by simp)
  contDiff_right := ((Link.unlink 2).smooth i).of_le (by simp)
  periodic_left := smallMeridian.periodic j
  periodic_right := (Link.unlink 2).periodic i
  apply_ne s t h := by
    rcases (show (i : Fin 2) = ⟨0, by decide⟩ ∨ (i : Fin 2) = ⟨1, by decide⟩ by
      rcases i with ⟨_ | _ | n, hn⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hn (by show ¬ n + 2 < 2; omega)]) with rfl | rfl
    · replace h : smallMeridian.curve j s = circleTube 0 (t, 0) :=
        (h.trans (congrFun curve_unlink_two_zero t)).trans (circleTube_zero 0 t).symm
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by norm_num)) (Circle.coe_ne_zero _)
        ((circleTube_eq_iff _ _ _).1 h).1
    · exact ((norm_smallMeridian_le j s).trans_lt (lt_norm_curve_one t)).ne (congrArg _ h)

/-- It links the first circle `-1` times and the second not at all. -/
theorem linkingNumber_smallMeridian (j : Fin smallMeridian.numComponents) :
    linkingNumber (areDisjointLoops_smallMeridian (⟨0, by decide⟩ : Fin 2) j) = -1 ∧
      linkingNumber (areDisjointLoops_smallMeridian (⟨1, by decide⟩ : Fin 2) j) = 0 := by
  refine ⟨?_, ?_⟩
  · refine (linkingNumber_eq_of_eq_intCast _ ?_).trans
      (linkingNumber_zeroLocus ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
    rw [linkingNumber_cast, curve_unlink_two_zero]
    have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => circleTube 0 (0, (q.1 : ℂ) * unitPoint (-q.2)) := by
      refine (contDiff_circleTube 0).comp (contDiff_const.prodMk ?_)
      simp only [unitPoint, Circle.coe_exp]
      exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_snd.neg)).mul contDiff_const).cexp)
    have hfam := gaussLinkingIntegral_family_eq hF
      (fun x t => by simp [unitPoint, ← sub_eq_add_neg, Circle.exp_sub, mul_sub, add_comm])
      ((Link.unlink 1).smooth ⟨0, Nat.zero_lt_one⟩ |>.of_le (by simp))
      ((Link.unlink 1).periodic _) (a := 1 / 2) (b := 3) (fun x hx t s e => by
        rw [uIcc_of_le (by norm_num)] at hx
        rw [← circleTube_zero 0] at e
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [hx.1])) (Circle.coe_ne_zero _)
          ((circleTube_eq_iff _ _ _).1 e).1)
    exact hfam
  · exact (linkingNumber_comm _).symm.trans (SpatialFramedLink.linkingNumber_eq_zero_of_ball _
      lt_norm_curve_one (norm_smallMeridian_le j))

end Canon.CircleSurgery

end

/-
Coordinates in which the linear saddle flow is a translation.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Straightening the linear saddle flow

Near a point `(a, b)` of `ℂ × ℂ` with `a ≠ 0` there are coordinates in which the linear flow that
multiplies the first factor by `exp (-k t)` and the second by `exp (k t)` is the translation by `t`.

## Main definitions

* `Manifold.SaddleFlow.straight k a b`: these coordinates, centred at `(a, b)`.

## Main results

* `Manifold.SaddleFlow.straight_add`: the flow is a translation in them.
* `Manifold.SaddleFlow.isLocalDiffeomorphAt_straight`: they are smooth both ways near the centre.
-/

open Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SaddleFlow

/-- Coordinates near the point `(a, b)` in which multiplication by `exp (-k t)` on the first factor
and by `exp (k t)` on the second is the translation by `t`. -/
def straight (k : ℝ) (a b : ℂ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (-k * q.1) * a, Real.exp (k * q.1.re) • (b + q.2))

/-- The coordinates are centred at `(a, b)`. -/
theorem straight_zero (k : ℝ) (a b : ℂ) : straight k a b 0 = (a, b) := by
  simp [straight]

/-- The linear flow is a translation in these coordinates. -/
theorem straight_add (k t : ℝ) (a b : ℂ) (q : ℂ × ℂ) :
    straight k a b (t + q.1, q.2) =
      (Real.exp (-k * t) • (straight k a b q).1, Real.exp (k * t) • (straight k a b q).2) := by
  refine Prod.ext ?_ ?_
  · simp only [straight, Complex.real_smul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp only [straight, smul_smul, ← Real.exp_add]
    congr 2
    simp
    ring

/-- The coordinates are smooth both ways near their centre if its first entry is not zero. -/
theorem isLocalDiffeomorphAt_straight {k : ℝ} {a : ℂ} (hk : k ≠ 0) (ha : a ≠ 0) (b : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (straight k a b) 0 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => Complex.exp (-k * q.1) * a)
      (((-k * a : ℂ) • (1 : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 := by
    have : HasDerivAt (fun z : ℂ => Complex.exp (-k * z) * a) (-k * a : ℂ) (0 : ℂ × ℂ).1 := by
      have h := (((hasDerivAt_id (0 : ℂ)).const_mul (-k : ℂ)).cexp).mul_const a
      simpa using h
    exact this.complexToReal_fderiv.comp 0 hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => Real.exp (k * q.1.re) • (b + q.2))
      ((k • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight b +
        ContinuousLinearMap.snd ℝ ℂ ℂ) 0 := by
    have hr : HasFDerivAt (fun q : ℂ × ℂ => Real.exp (k * q.1.re))
        (k • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 := by
      have h := ((Complex.reCLM.hasFDerivAt.comp (0 : ℂ × ℂ) hasFDerivAt_fst).const_mul k).exp
      simpa using h
    have h := hr.smul (hasFDerivAt_snd.const_add b)
    refine h.congr_fderiv ?_
    ext q <;> simp [add_comm]
  have hka : (-k * a : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hk)) ha
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Eventually.of_forall fun q => ?_)
    (h1.prodMk h2) ⟨fun q q' h => ?_, fun q => ?_⟩
  · show ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
      (Complex.exp (-k * q.1) * a, Real.exp (k * Complex.reCLM q.1) • (b + q.2))) q
    fun_prop
  · have e1 : (-k * a : ℂ) * q.1 = (-k * a : ℂ) * q'.1 := congrArg Prod.fst h
    have e2 : (k * q.1.re) • b + q.2 = (k * q'.1.re) • b + q'.2 := congrArg Prod.snd h
    have e3 := mul_left_cancel₀ hka e1
    rw [e3] at e2
    exact Prod.ext e3 (add_left_cancel e2)
  · refine ⟨(q.1 / (-k * a : ℂ), q.2 - (k * (q.1 / (-k * a : ℂ)).re) • b), Prod.ext ?_ ?_⟩
    · exact mul_div_cancel₀ q.1 hka
    · exact add_sub_cancel _ q.2

/-- At every point of `ℂ × ℂ` but the origin there are coordinates in which the flow
`(u, w) ↦ (exp (-2t) u, exp (2t) w)` is the translation by `t`. -/
theorem exists_straight {p : ℂ × ℂ} (hp : p ≠ 0) : ∃ s : ℂ × ℂ → ℂ × ℂ, s 0 = p ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ s 0 ∧ ∀ (t : ℝ) (q : ℂ × ℂ),
      s (t + q.1, q.2) = (Real.exp (-2 * t) • (s q).1, Real.exp (2 * t) • (s q).2) := by
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    refine ⟨fun q => (straight (-2) p.2 p.1 q).swap, congrArg Prod.swap (straight_zero _ _ _), ?_,
      fun t q => ?_⟩
    · exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_straight (by norm_num) h2 p.1)
        ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph _)
    · refine (congrArg Prod.swap (straight_add (-2) t _ _ q)).trans ?_
      simp
  · exact ⟨straight 2 p.1 p.2, straight_zero _ _ _,
      isLocalDiffeomorphAt_straight two_ne_zero h1 p.2, fun t q => straight_add 2 t _ _ q⟩

end Manifold.SaddleFlow

end

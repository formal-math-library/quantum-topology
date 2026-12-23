import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# The turns of a framing against the blackboard field

A field along a curve with immersed vertical projection has, in the normal plane, a coordinate
along the blackboard field and one along the vertical. The winding of this pair counts the turns
of the field; the linking number with the shifted curve is that of the blackboard field plus the
turns.
-/

noncomputable section

open scoped ContDiff Real
open Complex Function
open Canon.Link (planeCross)

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The vector `w` modulo the velocity `v`, in coordinates along the blackboard direction of `v`
and the vertical, both multiplied by the squared length of the shadow of `v`. -/
def shadowNormalCoord (v w : E) : ℂ :=
  ⟨planeCross (v 0, v 1) (w 0, w 1),
    w 2 * (v 0 ^ 2 + v 1 ^ 2) - (v 0 * w 0 + v 1 * w 1) * v 2⟩

@[simp] lemma shadowNormalCoord_re (v w : E) :
    (shadowNormalCoord v w).re = v 0 * w 1 - v 1 * w 0 := rfl

@[simp] lemma shadowNormalCoord_im (v w : E) :
    (shadowNormalCoord v w).im =
      w 2 * (v 0 ^ 2 + v 1 ^ 2) - (v 0 * w 0 + v 1 * w 1) * v 2 := rfl

lemma continuous_shadowNormalCoord :
    Continuous fun p : E × E => shadowNormalCoord p.1 p.2 := by
  refine equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;> fun_prop

/-- The coordinate vanishes at multiples of the velocity only. -/
lemma shadowNormalCoord_ne_zero {v w : E} (hv : 0 < v 0 ^ 2 + v 1 ^ 2)
    (h : ∀ c : ℝ, w ≠ c • v) : shadowNormalCoord v w ≠ 0 := by
  intro e
  have e0 := congrArg Complex.re e
  have e1 := congrArg Complex.im e
  simp only [shadowNormalCoord_re, shadowNormalCoord_im, zero_re, zero_im] at e0 e1
  refine h ((v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2)) ?_
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  rw [eq_div_iff hv.ne']
  fin_cases j <;> simp
  · linear_combination (-(v 1)) * e0
  · linear_combination v 0 * e0
  · linear_combination e1

namespace IsShadowImmersed

variable {γ v : ℝ → E} (hγ : IsShadowImmersed γ)
include hγ

/-- The normal coordinate of a framing is a loop in the punctured plane. -/
lemma shadowNormalCoord_ne_zero (hv : IsFraming γ v) (t : ℝ) :
    shadowNormalCoord (deriv γ t) (v t) ≠ 0 :=
  Canon.shadowNormalCoord_ne_zero (hγ.sq_pos t) (hv.ne_smul_deriv t)

/-- The blackboard field turned `k` times winds `k` times. -/
lemma hasLogShift_turnedField (k : ℤ) : HasLogShift
    (fun t => shadowNormalCoord (deriv γ t) (turnedField γ (fun t => k * (2 * π) * t) t)) k := by
  have hd := contDiff_euclidean.1 hγ.contDiff_deriv
  refine ⟨fun t => (Real.log (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) : ℝ) +
      ((k * (2 * π) * t : ℝ) : ℂ) * I, ?_, fun t => ?_, fun t => ?_⟩
  · exact (continuous_ofReal.comp ((((hd 0).continuous.pow 2).add
      ((hd 1).continuous.pow 2)).log fun t => (hγ.sq_pos t).ne')).add (by fun_prop)
  · rw [exp_add, ← ofReal_exp, Real.exp_log (hγ.sq_pos t)]
    refine Complex.ext ?_ ?_
    · rw [re_ofReal_mul, exp_ofReal_mul_I_re]
      simp [turnedField, normalField, blackboardField]
      ring
    · rw [im_ofReal_mul, exp_ofReal_mul_I_im]
      simp [turnedField, normalField, blackboardField]
      ring
  · simp only [hγ.periodic_deriv t]
    push_cast
    ring

/-- The linking number with the shifted curve is that of the blackboard field plus the turns. -/
theorem exists_hasPushOffLinking_winding (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ k : ℤ, s = t₀ + k) :
    ∃ K : ℤ, HasPushOffLinking γ (blackboardField γ) K ∧
      ∀ v, IsFraming γ v → ∀ k : ℤ,
        HasLogShift (fun t => shadowNormalCoord (deriv γ t) (v t)) k →
          HasPushOffLinking γ v (K + k) := by
  obtain ⟨K, hK⟩ := hγ.exists_hasPushOffLinking_turned hinj h₀
  refine ⟨K, ?_, fun v hv k hk => ?_⟩
  · have e : turnedField γ (fun t => ((0 : ℤ) : ℝ) * (2 * π) * t) = blackboardField γ := by
      funext t; simp [turnedField, normalField]
    have h := hK 0
    rwa [e, add_zero] at h
  obtain ⟨j, hj⟩ := hγ.exists_areFramingsHomotopic_turnedField hv
  obtain ⟨F, hFc, hF, hF0, hF1⟩ := hj (fun t => j * (2 * π) * t)
    (contDiff_const.mul contDiff_id) fun t => by ring
  have hd : ∀ u, Periodic (fun t => shadowNormalCoord (deriv γ t) (F u t)) 1 := fun u t => by
    show shadowNormalCoord _ _ = shadowNormalCoord _ _
    rw [hγ.periodic_deriv t, (hF u).periodic t]
  have hw := hasLogShift_of_homotopy (F := fun u t => shadowNormalCoord (deriv γ t) (F u t))
    (continuous_shadowNormalCoord.comp
      ((hγ.contDiff_deriv.continuous.comp continuous_snd).prodMk hFc.continuous))
    hd (fun u t => hγ.shadowNormalCoord_ne_zero (hF u) t) (a := 0) (by rw [hF0]; exact hk) 1
  rw [hF1] at hw
  obtain rfl : j = k := (hγ.hasLogShift_turnedField j).unique hw
  have hrev : ContDiff ℝ ∞ (Function.uncurry fun u t => F (1 - u) t) :=
    hFc.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := fun u t => F (1 - u) t)
    (hγ.smooth.comp contDiff_snd) hrev (fun _ => hγ.periodic) (fun _ => hinj)
    (fun _ t h => by simpa [h] using hγ.sq_pos t) (fun u => hF (1 - u))
    (k := K + j) (by simpa [hF1] using hK j)
  simpa [hF0] using this

end IsShadowImmersed

end Canon

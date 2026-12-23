/-
A homeomorphism of the interval that is not piecewise linear.
-/
import Canon.Lemmas.StatementNotions.PLManifold.Descent

/-!
# Squaring is not piecewise linear

Squaring is a homeomorphism of the unit interval.  It is not piecewise linear, because an affine
function agrees with it in at most two points.

## Main results

* `PLBlob.exists_homeomorph_not_isPL`: the example.
-/

open Set Polynomial

namespace PLBlob

/-- Squaring is a homeomorphism of the unit interval that is not piecewise linear. -/
theorem exists_homeomorph_not_isPL :
    ∃ e : cube 1 ≃ₜ cube 1, (∀ x, (e x).1 0 = x.1 0 ^ 2) ∧ ¬IsPL e := by
  let f (x : cube 1) : cube 1 := ⟨fun _ => x.1 0 ^ 2, fun _ => sq_nonneg (x.1 0),
    fun _ => pow_le_one₀ (x.2.1 0) (x.2.2 0)⟩
  have hf : Continuous f := .subtype_mk (continuous_pi fun _ =>
    ((continuous_apply 0).comp continuous_subtype_val).pow 2) _
  have hext {x y : cube 1} (h : x.1 0 = y.1 0) : x = y :=
    Subtype.ext (funext (Fin.forall_fin_one.2 h))
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => hext ?_, fun y => ?_⟩
    · exact (sq_eq_sq₀ (x.2.1 0) (y.2.1 0)).1 (congrFun (congrArg Subtype.val h) 0)
    · exact ⟨⟨fun _ => √(y.1 0), fun _ => Real.sqrt_nonneg _,
        fun _ => Real.sqrt_le_one.2 (y.2.2 0)⟩, hext (Real.sq_sqrt (y.2.1 0))⟩
  refine ⟨hf.homeoOfEquivCompactToT2 (f := .ofBijective f hb), fun _ => rfl, fun h => ?_⟩
  obtain ⟨A, hA⟩ := h.exists_finset isCompact_Icc
  refine (Icc_infinite (zero_lt_one' ℝ)) ((A.finite_toSet.biUnion fun a _ =>
    finite_setOfPred_isRoot (p := X ^ 2 - C (a.linear 1 0) * X - C (a 0 0)) fun h => ?_).subset
      fun t ht => ?_)
  · simpa [coeff_X, coeff_C] using congrArg (coeff · 2) h
  · obtain ⟨a, ha, h⟩ := hA ⟨fun _ => t, fun _ => ht.1, fun _ => ht.2⟩
    refine mem_iUnion₂.2 ⟨a, ha, ?_⟩
    have h₁ : t ^ 2 = a (t • 1) 0 := (congrFun h 0).trans
      (congrArg (a · 0) (funext fun _ => (mul_one t).symm))
    rw [a.decomp, Pi.add_apply, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h₁
    change eval t _ = 0
    rw [eval_sub, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C, h₁]
    ring

end PLBlob

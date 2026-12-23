import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTwistForm

/-!
# The ribbon element of the truncated quantum group

The element `Canon.FormalQuantumGroup.truncRibbon` of `U_ℏ / ℏ ^ N`, formed with the R-matrix and
the balanced element of this Hopf algebra, is the class of the official ribbon element of `U_ℏ`.

## Main results

* `truncProj_ribbonElement`: the ribbon element modulo `ℏ ^ N`.
-/

namespace Published3.Links.TruncatedRibbon

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open Published3.Links.FormalQuantumGroup (equiv)
open Published3.Links.FormalTwistForm (isRibbonSum_iff)

section Truncation

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

/-- An element of `U_ℏ` that reads in the truncation as `t`, when it is seen in `U_√ℏ`, has the
class `t`. -/
theorem truncProj_eq_of_isTruncClass {y : Canon.FormalQuantumGroup a d} {t : Truncation a d N}
    (h : IsTruncClass N (rootLeg a d 0 y) t) : truncProj a d N y = t := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨v, hv⟩ := mem_powerMultiples.1 hz
  have e := congrArg (evenValue a d) hv
  rw [map_sub, evenValue_rootLeg, evenValue_rootLeg, ← Canon.HAdic.squareParameter_X_pow (k := k),
    evenValue_squareParameter_smul, Algebra.smul_def] at e
  rw [← sub_eq_zero, ← map_sub, ← e, map_mul]
  refine mul_eq_zero_of_left ?_ _
  change truncMk a d N (scalarSeries (X ^ N)) = 0
  rw [scalarSeries, map_pow, map_X, truncMk_X_pow]

end Truncation

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

/-- **The ribbon element.**  The ribbon element of the truncated quantum group is the class of the
official ribbon element. -/
theorem truncProj_ribbonElement [IsSymmetrisedCartan C.toOther.a d] (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) (h : IsStandardData C.toOther d w) (N : ℕ) :
    truncProj C.toOther.a d N ((equiv C d h.coe_scaling).symm (Hadic.ribbonElement k C hC w)) =
      truncRibbon N h := by
  refine truncProj_eq_of_isTruncClass ?_
  rw [← (isRibbonSum_iff hC w h _).1 (isRibbonSum_ribbonUnit h), ← antipode_truncRibbon h,
    truncRibbon, HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced, neg_neg]
  exact h.isTruncClass_ribbonUnit N

end Published3.Links.TruncatedRibbon

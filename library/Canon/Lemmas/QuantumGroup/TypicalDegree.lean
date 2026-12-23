/-
The degree of the modules `V_α` of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity

/-!
# The degree of the modules `V_α`

* `QuantumGroup.UnrolledSl2.hasDegree_typicalModule_iff`: for `r ≥ 1` the module `V_α` is
  homogeneous of exactly one degree, the class of `α + r - 1` modulo `2ℤ`.
* `QuantumGroup.UnrolledSl2.hasDegree_zero_typicalModule_zero`: for odd `r` the module `V_0` is
  homogeneous of degree `0`.
-/

namespace QuantumGroup

namespace UnrolledSl2

/-- For `r ≥ 1` the module `V_α` is homogeneous of degree `g` exactly when `g` is the class of
`α + r - 1` modulo `2ℤ`, the class of its highest weight. -/
theorem hasDegree_typicalModule_iff (r : ℕ) [NeZero r] (α : ℂ)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    WeightModuleB.hasDegree r g (typicalModule r α) ↔
      g = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · intro h
    exact (h (α + r - 1) ((hasEigenvalue_highestWeightRep_H_iff _ _).2
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, by simp⟩)).symm
  · rintro rfl
    exact hasDegree_highestWeightRep _ le_rfl

/-- For odd `r` the module `V_0` is homogeneous of degree `0`: its weights `r - 1 - 2k` are even
integers. -/
theorem hasDegree_zero_typicalModule_zero {r : ℕ} [NeZero r] (hr : Odd r) :
    WeightModuleB.hasDegree r 0 (typicalModule r 0) := by
  rw [hasDegree_typicalModule_iff]
  obtain ⟨k, hk⟩ := hr
  refine ((QuotientAddGroup.eq_zero_iff _).2 ?_).symm
  exact ⟨(k : ℤ), by subst hk; simp only [zsmul_eq_mul, Int.cast_natCast]; push_cast; ring⟩

end UnrolledSl2

end QuantumGroup

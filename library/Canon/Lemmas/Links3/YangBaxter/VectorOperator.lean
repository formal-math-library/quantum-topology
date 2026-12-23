import Canon.Lemmas.YangBaxter.VectorRep
import Canon.Published3.YangBaxter.VectorOperator

/-!
# The enhanced Yang–Baxter operator of a vector representation and its link invariant

The operator `vectorOperator` is the one of the lemma library, whose invariant of a closed braid is
`YangBaxter.orthogonalInvariant` for the orthogonal series.
-/

namespace Published3

open TensorProduct

/-- Two enhanced Yang–Baxter operators with the same `R`, `μ`, `a` and `b` are equal. -/
theorem enhancedOperator_ext {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {E F : YangBaxter.EnhancedYangBaxterOperator V} (hR : E.R = F.R) (hμ : E.μ = F.μ)
    (ha : E.a = F.a) (hb : E.b = F.b) : E = F := by
  cases E
  cases F
  subst hR hμ ha hb
  rfl

variable (ε : ℤˣ) (N : ℕ) (q : ℂˣ)

/-- The operator of a vector representation is that of its Kauffman braiding. -/
theorem vectorOperator_eq_enhanced (h : ε = 1 ∨ Even N) :
    vectorOperator ε N q h = (vectorKauffman ε N q h).enhanced ε :=
  enhancedOperator_ext rfl (enhanced_vectorKauffman_μ ε N q h).symm
    (enhanced_vectorKauffman_a ε N q h).symm rfl

/-- The operator of a vector representation is the one of the lemma library. -/
theorem vectorOperator_eq (hz : (q : ℂ) ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorOperator ε N q (h.imp_right even_iff_two_dvd.2) =
      YangBaxter.vectorOperator ε N q q.ne_zero hz h := by
  refine enhancedOperator_ext (LinearEquiv.toLinearMap_injective ?_)
    (LinearEquiv.toLinearMap_injective ?_) (Units.ext ?_) rfl
  · rw [YangBaxter.vectorOperator_R]
    rfl
  · rw [YangBaxter.vectorOperator_μ]
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, ← Units.val_zpow_eq_zpow_val]
    rfl
  · rw [YangBaxter.vectorOperator_a, ← Units.val_zpow_eq_zpow_val]
    rfl

end Published3

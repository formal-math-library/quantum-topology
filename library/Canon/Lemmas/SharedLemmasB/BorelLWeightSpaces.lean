import Canon.Lemmas.GarsideBaxter.Baxter.RestrictCharacter
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes

/-!
# The two notions of ℓ-weight space

An ℓ-weight of a module over the Borel subalgebra is a family of power series, the eigenvalues of
the `φ⁺_{i,m}`, and `GarsideBaxter.Borel.lWeightSpace` uses these operators alone. An ℓ-weight of a
module of type 1 over the whole quantum affine algebra is a monomial, and
`QuantumAffine.lWeightSpace` uses the `φ⁻_{i,-m}` as well. Restricting such a module to the Borel
subalgebra does not change its ℓ-weight spaces.
-/

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Baxter
open scoped ModuleCat

namespace SharedLemmasB

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The ℓ-weight spaces agree**: that of a monomial on a module is that of its series on the
restriction to the Borel subalgebra. -/
theorem lWeightSpace_restrict_monomial (V : TypeOneModule C q) (m : I × ℂˣ →₀ ℤ) :
    GarsideBaxter.Borel.lWeightSpace C q (Borel.restrict C q V) (monomialLWeight C q m) =
      (QuantumAffine.lWeightSpace C q V m).map (toRestrict V).toLinearMap := by
  rw [lWeightSpace_restrict V fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m,
    plusSpace_monomialLWeight hC V.typeOne hq,
    lWeightSpace_eq_lSpace V.typeOne.1 (qPow_sub_inv_ne_zero hq)]

/-- The restriction has no further ℓ-weights. -/
theorem exists_monomial_of_lWeightSpace_restrict_ne_bot (V : TypeOneModule C q)
    {Ψ : I → PowerSeries ℂ}
    (h : GarsideBaxter.Borel.lWeightSpace C q (Borel.restrict C q V) Ψ ≠ ⊥) :
    ∃ m, Ψ = monomialLWeight C q m := by
  rw [lWeightSpace_restrict V fun i m => GarsideBaxter.Borel.phi_mem_borel hC hind hq i m] at h
  refine exists_monomial_of_plusSpace_ne_bot hC V.typeOne hq fun h0 => h ?_
  rw [h0, Submodule.map_bot]

end SharedLemmasB

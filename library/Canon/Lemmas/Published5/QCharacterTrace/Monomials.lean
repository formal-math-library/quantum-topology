/-
The monomials of q-characters as power series over a commutative algebra.
-/
import Canon.Lemmas.Published5.QCharacterTrace.TensorTrace

/-!
# The monomials of q-characters as power series

Frenkel and Reshetikhin's variables `Y_{i,a}` are exponential series over a commutative algebra `H`.

## Main definitions

* `Published5.QCharacterTrace.expHom`: the exponential series.
* `Published5.QCharacterTrace.monomialHom`: the monomials in the `Y_{i,a}`.

## Main results

* `Published5.QCharacterTrace.mk_partialTrace_eq_finsum`: the partial trace is the sum of the
  monomials of the ℓ-weight spaces, with their dimensions.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct _root_.QuantumAffine
open StatementNotions.MeromorphicTensor (hMode)

namespace Published5.QCharacterTrace

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {V H : Type*}
  [CommRing H] [Algebra ℂ H]

/-- The exponential `exp (∑_{m > 0} a_m z ^ m)` as a homomorphism. -/
noncomputable def expHom : Multiplicative (ℕ → H) →* PowerSeries H where
  toFun a := PowerSeries.mk (expCoeff a.toAdd)
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, expCoeff, Finset.sum_eq_single 0 (fun l _ hl => ?_) (by simp)]
    · simp
    · have h0 : (PowerSeries.mk fun m => if m = 0 then 0
          else (1 : Multiplicative (ℕ → H)).toAdd m) = 0 := by
        ext m
        simp
      rw [h0, zero_pow hl, map_zero, smul_zero]
  map_mul' a b := mk_expCoeff_add_of_commRing a.toAdd b.toAdd

variable (C q) in
/-- The monomials as power series over `H`: that of `∏ Y_{i,a}^{u_{i,a}}` is the product of the
value `θ` of its weight with an exponential. -/
noncomputable def monomialHom (θ : Multiplicative (I → ℤ) →* H) (h : I → ℕ → H) :
    Multiplicative (I × ℂˣ →₀ ℤ) →* PowerSeries H :=
  ((PowerSeries.C (R := H)).toMonoidHom.comp (θ.comp monomialWeight.toMultiplicative)) *
    expHom.comp (monomialExponent C q h).toMultiplicative

variable [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]

/-- **The partial trace as a sum of monomials.** -/
theorem mk_partialTrace_eq_finsum (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (hV : IsTypeOne C q V)
    (h : I → ℕ → H) {f g : (I → ℤ) → H} {θ : Multiplicative (I → ℤ) →* H}
    (hθ : ∀ y, f y * g y = θ (.ofAdd y)) :
    PowerSeries.mk (fun n => partialForm H (LinearMap.trace ℂ V) (weightSum C q V f *
      expCoeff (fun m => -((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) • ∑ i, ∑ j, ((m : ℂ) / qInt q m *
        (Matrix.diagonal (fun l => qInt (q ^ m) (C.d l)) * quantumCartanMatrix C (q ^ m))⁻¹ i j) •
          ((qInt q (C.d i) • Algebra.lsmul ℂ ℂ V (hMode C q 1 i m)) ⊗ₜ[ℂ] h j m)) n *
      weightSum C q V g)) =
    ∑ᶠ mon, finrank ℂ (lWeightSpace C q V mon) • monomialHom C q θ h (.ofAdd mon) := by
  ext n
  rw [PowerSeries.coeff_mk, partialTrace_eq_finsum hC hind hgcd hq hV]
  have hfin : {mon | lWeightSpace C q V mon ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep
    (Checks.QuantumAffine.isInternal_lWeightSpace hq hV hC).submodule_iSupIndep
  refine Eq.trans (finsum_congr fun mon => ?_)
    ((PowerSeries.coeff (R := H) n).toAddMonoidHom.map_finsum
      (hfin.subset fun mon hmon h0 => hmon (by rw [h0, finrank_bot, zero_smul]))).symm
  change _ = PowerSeries.coeff n (finrank ℂ (lWeightSpace C q V mon) •
    (PowerSeries.C (θ (.ofAdd (monomialWeight mon))) *
      PowerSeries.mk (expCoeff (monomialExponent C q h mon))))
  rw [map_nsmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hθ, nsmul_eq_mul]

end Published5.QCharacterTrace

/-
The trace of `K_ν` on a representation of type 1 of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Character.Basic
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# The trace of `K_ν` on a representation of type 1

A finite-dimensional representation of type 1 of the restricted quantum group over a field is
the direct sum of its weight spaces, and `K_ν`, `ν` in the root lattice, acts on the weight
space of `μ` as the scalar `ζ ^ (μ | ν)`.

* `QuantumGroup.RestrictedUq.trace_K_eq_finsum_finrank`: the trace of `K_ν` is the sum over the
  weights `μ` of the dimension of the weight space of `μ` times `ζ ^ (μ | ν)`.
* `QuantumGroup.RestrictedUq.trace_K_eq_finsum`: the same sum with the coefficients of the
  formal character, that is, the value of the formal character at `ν`.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- `K_ν` maps every weight space to itself. -/
theorem mapsTo_K_weightSpace (ν : I →₀ ℤ) (μ : I → ℤ) :
    Set.MapsTo (ρ (K (RootDatum.rootLattice C) k ζ ν)) (weightSpace ρ μ) (weightSpace ρ μ) := by
  intro v hv
  rw [SetLike.mem_coe] at hv ⊢
  rw [K_apply_of_mem_weightSpace hv]
  exact Submodule.smul_mem _ _ hv

/-- The trace of `K_ν`, `ν` in the root lattice, on a finite-dimensional representation of
type 1 is the sum over the weights `μ` of the dimension of the weight space of `μ` times
`ζ ^ (μ | ν)`. -/
theorem trace_K_eq_finsum_finrank [Module.Finite k V] (hρ : IsTypeOne ρ) (ν : I →₀ ℤ) :
    LinearMap.trace k V (ρ (K (RootDatum.rootLattice C) k ζ ν)) =
      ∑ᶠ μ : I → ℤ, (Module.finrank k (weightSpace ρ μ) : k) * ((ζ ^ C.weight μ ν : kˣ) : k) := by
  classical
  have hfin := finite_setOf_weightSpace_ne_bot ρ
  rw [LinearMap.trace_eq_sum_trace_restrict'
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace ρ) hρ)
      hfin (mapsTo_K_weightSpace ρ ν),
    finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    have h : (ρ (K (RootDatum.rootLattice C) k ζ ν)).restrict (mapsTo_K_weightSpace ρ ν μ) =
        ((ζ ^ C.weight μ ν : kˣ) : k) • LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (K_apply_of_mem_weightSpace v.2 ν)
    rw [h, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  · intro μ hμ
    rw [Function.mem_support] at hμ
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rintro h
    rw [h, finrank_bot, Nat.cast_zero, zero_mul] at hμ
    exact hμ rfl

/-- The trace of `K_ν`, `ν` in the root lattice, on a finite-dimensional representation of
type 1 is the value of its formal character at `ν`: the sum over the weights `μ` of the
coefficient of the character at `μ` times `ζ ^ (μ | ν)`. -/
theorem trace_K_eq_finsum [Module.Finite k V] (hρ : IsTypeOne ρ) (ν : I →₀ ℤ) :
    LinearMap.trace k V (ρ (K (RootDatum.rootLattice C) k ζ ν)) =
      ∑ᶠ μ : I → ℤ, ((character ρ).coeff μ : k) * ((ζ ^ C.weight μ ν : kˣ) : k) := by
  rw [trace_K_eq_finsum_finrank ρ hρ ν]
  exact finsum_congr fun μ => by rw [coeff_character, Int.cast_natCast]

end QuantumGroup.RestrictedUq

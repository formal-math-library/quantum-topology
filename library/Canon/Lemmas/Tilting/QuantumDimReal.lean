/-
Traces of the elements `K_μ` on modules of type 1 of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Ribbon.HighestWeightTensor
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# The trace of `K_μ` on a module of type 1

On a finite-dimensional module of type 1 of the restricted quantum group at `ζ`, the element
`K_μ` is diagonal in a basis of weight vectors, with the entries `ζ ^ (μ | y)` for the weights
`y` of the basis vectors.  So its trace is the sum of these scalars, and over the complex
numbers, at a root of unity `ζ`, the trace of `K_{-μ}` is the complex conjugate of the trace of
`K_μ`.  For `μ = 2ρ` these are the two quantum dimensions of the module.

## Main results

* `QuantumGroup.RestrictedUq.trace_K_eq_sum`: the trace of `K_μ` in a basis of weight vectors.
* `QuantumGroup.RestrictedUq.IsTypeOne.star_trace_K`: at a complex root of unity, the conjugate
  of the trace of `K_μ` is the trace of `K_{-μ}`.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I}

section Field

variable {k : Type*} [Field k] {ζ : kˣ} {X : Type*} [AddCommGroup X] [Module k X]
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

/-- In a basis of weight vectors, of weights `y j`, the trace of `K_μ` is the sum of the
scalars `ζ ^ (μ | y j)`. -/
theorem trace_K_eq_sum {n : ℕ} (b : Module.Basis (Fin n) k X) (y : Fin n → I → ℤ)
    (hb : ∀ j, b j ∈ weightSpace σ (y j)) (μ : I →₀ ℤ) :
    LinearMap.trace k X (σ (K (RootDatum.rootLattice C) k ζ μ)) =
      ∑ j, ((ζ ^ C.weight (y j) μ : kˣ) : k) := by
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, K_apply_of_mem_weightSpace (hb j) μ, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end Field

section Complex

variable {ζ : ℂˣ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
  {σ : RestrictedUq (RootDatum.rootLattice C) ℂ ζ →ₐ[ℂ] Module.End ℂ X}

/-- On a finite-dimensional complex module of type 1 of the restricted quantum group at a root
of unity, the complex conjugate of the trace of `K_μ` is the trace of `K_{-μ}`. -/
theorem IsTypeOne.star_trace_K (hζ : IsOfFinOrder ζ) (hσ : IsTypeOne σ) (μ : I →₀ ℤ) :
    (starRingEnd ℂ) (LinearMap.trace ℂ X (σ (K (RootDatum.rootLattice C) ℂ ζ μ))) =
      LinearMap.trace ℂ X (σ (K (RootDatum.rootLattice C) ℂ ζ (-μ))) := by
  obtain ⟨n, b, y, hb⟩ := hσ.exists_basis_mem_weightSpace
  rw [trace_K_eq_sum b y hb, trace_K_eq_sum b y hb, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ‖((ζ ^ C.weight (y j) μ : ℂˣ) : ℂ)‖ = 1 :=
    (Units.isOfFinOrder_val.2 (hζ.zpow (i := C.weight (y j) μ))).norm_eq_one
  rw [← Complex.inv_eq_conj h1, map_neg, zpow_neg, Units.val_inv_eq_inv_val]

end Complex

end QuantumGroup.RestrictedUq

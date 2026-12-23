import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroupSeries
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalUniversalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanExpansion
import Canon.Published3.QuantumGroup.GaussianElement

/-!
# Gaussian elements of the quantum group over formal power series

`Canon.FormalQuantumGroup.gaussCartan` is the class of a product of two series over the free
algebra, with the entries of the inverse Gram matrix of the coroots as coefficients.  Under the
isomorphism with the official quantum group at `q = e^{ℏ / 2}` it is the official Gaussian element.

## Main result

* `Published3.Links.FormalQuantumGroup.equiv_gaussCartan`
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries _root_.QuantumGroup Canon.FormalQuantumGroup
open _root_.QuantumGroup.UhB (halfParameter)

attribute [local instance] seriesAlgebra isAdicComplete_series

section Exponential

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- In the ring of series over an algebra the series `e^{ℏ c y}` is the official exponential. -/
private theorem expSeries_smul_eq_exp {A : Type*} [Ring A] [Algebra k A] (c : k) (y : A) :
    expSeries (k := k) (c • y) =
      Hadic.exp k ((X * PowerSeries.C c : k⟦X⟧) • (PowerSeries.C y : A⟦X⟧)) := by
  rw [← UhB.cartanEval_exp_eq_exp, exp_subst_cartanArg, cartanEval_C, mapAlgHom_expSeries_apply,
    map_smul, Polynomial.aeval_X]

variable {C : CartanDatum I} {d : I → kˣ}

/-- The class of the series `e^{ℏ c y}` goes to the exponential of the class of `y`. -/
private theorem equiv_mk_expSeries (hd : ∀ i, (d i : k) = C.d i) (c : k) (y : Free I k) :
    equiv C d hd (mk C.toOther.a d (expSeries (k := k) (c • y))) =
      Hadic.exp k ((X * PowerSeries.C c : k⟦X⟧) •
        equiv C d hd (mk C.toOther.a d (PowerSeries.C y))) := by
  let φ : (Free I k)⟦X⟧ →ₐ[k⟦X⟧] UhB k C (halfParameter k) :=
    { toRingHom := (equiv C d hd).toAlgHom.toRingHom.comp (mk C.toOther.a d : _ →+* _)
      commutes' := fun r => (equiv C d hd).commutes r }
  rw [expSeries_smul_eq_exp, mul_smul, mul_smul]
  refine (Hadic.map_exp_smul k φ _).trans ?_
  rw [map_smul]
  rfl

end Exponential

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

/-- **The Gaussian elements** `K_γ exp (c ℏ ∑ d_i c_ij d_j H_i H_j)`. -/
theorem equiv_gaussCartan (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (γ : I →₀ ℤ)
    (c : k) :
    equiv C d hd (gaussCartan d C.toOther γ c) =
      Published3.QuantumGroup.gaussianElement k C (halfParameter k) hC γ (PowerSeries.C c) := by
  rw [gaussCartan, Published3.QuantumGroup.gaussianElement, map_mul]
  refine congrArg₂ _ (equiv_K hd γ) ((equiv_mk_expSeries hd c _).trans ?_)
  refine congrArg (fun z => Hadic.exp k ((X * PowerSeries.C c : k⟦X⟧) • z)) ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (PowerSeries.C ((gramMatrix C.toOther.a d)⁻¹ i j • (freeH i * freeH j)) :
      (Free I k)⟦X⟧) = scalarSeries (PowerSeries.C ((gramMatrix C.toOther.a d)⁻¹ i j)) *
        (PowerSeries.C (freeH i) * PowerSeries.C (freeH j)) := by
    rw [scalarSeries, PowerSeries.map_C, Algebra.smul_def, map_mul, map_mul]
  rw [h, mk_scalarSeries_mul, map_smul, map_mul, map_mul, gramMatrix_inv_apply hd hC,
    ← equiv_H hd, ← equiv_H hd]
  rfl

end Published3.Links.FormalQuantumGroup

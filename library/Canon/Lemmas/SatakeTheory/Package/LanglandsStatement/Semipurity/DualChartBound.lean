import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Lattices for the dual on a chart

On a chart isomorphic to affine space let `N` be the left module of the dual of `M`: its right
module over the Weyl algebra is resolved by the dual of a resolution of `M`. If `M` has lattices
stable under operators of order one, so has `N`, as the transpose of such an operator is its
negative plus a function: the hypothesis under which `ChartBound` gives the bound for `N` that
hyperbolic vanishing asks.

## Main results

* `Semipurity.transpose_op_add_mem_range`: transposes of operators of order one.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Monodromic

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

section

variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] {e n : ℕ}

/-- An antiautomorphism fixing the functions and negating the lifts of a frame sends an operator of
order one to its negative plus a function. -/
theorem transpose_op_add_mem_range (Φ : DifferentialFrame R A n) (τ : Aᵐᵒᵖ →+* A)
    (hψ : ∀ f, τ (MulOpposite.op (Φ.coeff f)) = Φ.coeff f)
        (hop : ∀ i, τ (MulOpposite.op (Φ.op i)) = -Φ.op i)
    {V : A} (hV : V ∈ Φ.orderLT 2) : τ (MulOpposite.op V) + V ∈ Φ.coeff.range := by
  obtain ⟨s, hs, rfl⟩ := hV
  refine DifferentialFrame.polyLT_induction
    (P := fun s => τ (MulOpposite.op (Φ.nf s)) + Φ.nf s ∈ Φ.coeff.range)
    (by simp) (fun p q hp hq => ?_) (fun α r hα => ?_) hs
  · simp only [map_add, MulOpposite.op_add] at hp hq ⊢
    rw [add_add_add_comm]
    exact add_mem hp hq
  rw [Φ.nf_monomial]
  rcases eq_or_ne α 0 with rfl | h
  · rw [Φ.opMonomial_zero, mul_one, hψ, ← map_add]
    exact ⟨_, rfl⟩
  obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single h
  rw [map_add, Finsupp.degree_single] at hα
  obtain rfl : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
  rw [zero_add, Φ.opMonomial_single, MulOpposite.op_mul, map_mul, hop, hψ, neg_mul, Φ.op_coeff]
  exact ⟨-Φ.der i r, by rw [map_neg]; abel⟩

/-- The antiautomorphism of the Weyl algebra fixes the polynomials in the coordinates. -/
theorem principalAntiautomorphism_xPoly {k : Type u} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) :
    WeylAlgebra.principalAntiautomorphism k (Fin n) (MulOpposite.op (Weyl.xPoly p)) =
      Weyl.xPoly p := by
  change (WeylAlgebra.transposeHom k (Fin n) (Weyl.xPoly p)).unop = _
  induction p using MvPolynomial.induction_on with
  | C a => simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op]
  | add p q hp hq => simp only [map_add, MulOpposite.unop_add, hp, hq]
  | mul_X p i hp =>
    have hi : (WeylAlgebra.transposeHom k (Fin n) (Weyl.xPoly (MvPolynomial.X i))).unop =
        Weyl.xPoly (MvPolynomial.X i) := by
      rw [show (Weyl.xPoly (MvPolynomial.X i) : WeylAlgebra k (Fin n)) = WeylAlgebra.X i from
        WeylAction.commutingEval_X _ _ _]
      simp [WeylAlgebra.transposeHom, WeylAlgebra.X]
    rw [map_mul, map_mul, MulOpposite.unop_mul, hp, hi, ← map_mul, ← map_mul, mul_comm]

end

end SatakePackage.Semipurity

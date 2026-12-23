/-
The adjoint action of a polynomial family of points.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily

/-!
# The adjoint action of a polynomial family of points

## Main results

* `StatementNotions.isPolynomialMap_adjoint`: a polynomial family of points of a group takes a
  polynomial map to the Lie algebra to a polynomial map.
-/

open HopfAlgebra Module TensorProduct WithConv

namespace StatementNotions

open FurtherTheory.KostantSection

variable {k V H : Type*} [Field k] [AddCommGroup V] [Module k V] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- A polynomial map to the Lie algebra, moved by a polynomial family of points, is polynomial. -/
theorem isPolynomialMap_adjoint {g : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g)
    {x : V → PointDerivation k H} (hx : IsPolynomialMap k x) :
    IsPolynomialMap k fun v ↦ lieAdjointRepresentation k H (g v) (x v) := fun l ↦ by
  obtain ⟨Φ, hΦ, -⟩ := PointDerivation.exists_adjointCoaction (k := k) (H := H)
  let b := finBasis k (PointDerivation k H)
  have h (i) : (fun v ↦ l (lieAdjointRepresentation k H (g v) (b i))) ∈
      polynomialFunctions k V := by
    convert hg (TensorProduct.lid k H (l.rTensor H (Φ (b i)))) using 2 with v
    rw [lieAdjointRepresentation_apply, ← hΦ]
    induction Φ (b i) using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul ξ f => simp [mul_comm]
  convert sum_mem (t := Finset.univ) fun i _ ↦ mul_mem (hx (b.coord i)) (h i) using 1
  ext v
  beta_reduce
  conv_lhs => rw [← b.sum_repr (x v), map_sum, map_sum]
  simp

end StatementNotions

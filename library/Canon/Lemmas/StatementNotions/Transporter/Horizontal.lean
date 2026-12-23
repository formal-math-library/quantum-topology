/-
The gradients of invariant functions along a horizontal map.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Invariant
import Canon.Lemmas.StatementNotions.Transporter.ChainRule

/-!
# Gradients along horizontal maps

Let `m` be a polynomial map to the Lie algebra of a group whose derivative in time is `⁅a, m⁆`.  The
gradients of the invariant functions at the values of `m` have the same property.

## Main results

* `StatementNotions.differential_gradient_lie`: the differential of a gradient along an orbit.
* `StatementNotions.exists_derive_gradient`: gradients at the values of a horizontal map.
-/

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type*} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsKilling k (PointDerivation k H)] {P : PointDerivation k H → k}
  (hP : P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)

include hP

/-- The differential of the gradient of an invariant function along an orbit. -/
theorem differential_gradient_lie (l : Dual k (PointDerivation k H)) (x v : PointDerivation k H) :
    differential (fun v ↦ l (gradient P v)) v ⁅x, v⁆ = l ⁅x, gradient P v⁆ := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := k) (H := H)
  obtain ⟨a, ha⟩ := exists_chainRule (isPolynomialMap_gradient hP.1 l) (Φ v)
  obtain ⟨b, hb⟩ := exists_chainRule (isPolynomialMap_id l) (Φ (gradient P v))
  obtain rfl : a = b := by
    refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g ↦ ?_)
    rw [map_sub, (ha g).1, hΦ, (hb g).1, hΦ, sub_eq_zero]
    exact congrArg l (gradient_adjoint hP (toConv g) v)
  have h := ha (1 : WithConv (H →ₐ[k] k)).ofConv
  have h' := (hb (1 : WithConv (H →ₐ[k] k)).ofConv).2 _ (PointDerivation.toForm_mul x)
  rw [differential_eq (isDifferential_linear l), hΦ'] at h'
  rw [hΦ, PointDerivation.adjoint_one] at h
  rw [← h', h.2 _ (PointDerivation.toForm_mul x), hΦ']

/-- **Gradients along a horizontal map are horizontal.** -/
theorem exists_derive_gradient {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m a : FunctionRing k (k × V) ⊗[k] PointDerivation k H}
    (hm : derive _ (timeDerivation k V) m = ⁅a, m⁆) :
    ∃ m' : FunctionRing k (k × V) ⊗[k] PointDerivation k H,
      derive _ (timeDerivation k V) m' = ⁅a, m'⁆ ∧
        ∀ p, valueAt p m' = gradient P (valueAt p m) := by
  obtain ⟨m', hm'⟩ := exists_valueAt_eq
    ((isPolynomialMap_gradient hP.1).comp (isPolynomialMap_valueAt m))
  refine ⟨m', ext_valueAt fun p ↦ (finBasis k _).ext_elem fun i ↦ ?_, hm'⟩
  let l := (finBasis k (PointDerivation k H)).coord i
  let c : FunctionRing k (k × V) := ⟨_, isPolynomialMap_valueAt m' l⟩
  have h := evalAt_derivation (isPolynomialMap_id l) (c := c) (fun _ ↦ rfl) (timeDerivation k V) p
  rw [differential_eq (isDifferential_linear l), evalAt_derivation (isPolynomialMap_gradient hP.1 l)
    (fun v ↦ congrArg l (hm' v)), hm, valueAt_lie, differential_gradient_lie hP, ← hm',
    ← valueAt_lie] at h
  exact h.symm

end StatementNotions

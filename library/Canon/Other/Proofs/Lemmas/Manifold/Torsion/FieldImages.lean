import Canon.Other.Proofs.Manifold.Torsion.Turaev
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Field values determine an element of `Q(ℤ[H])`

For every commutative group `H` the group ring `ℤ[H]` is reduced, as the coefficient at `1` of
`x * x̄` is the sum of the squares of the coefficients of `x`; so is its ring of fractions, and
its homomorphisms to fields separate its elements, whether or not `H` has torsion.
-/

noncomputable section

namespace Canon

open MonoidAlgebra

variable {H : Type} [CommGroup H]

theorem coeff_one_mul_domCongr_inv (y z : MonoidAlgebra ℤ H) :
    (y * domCongr ℤ ℤ (MulEquiv.inv H) z).coeff 1 =
      y.coeff.sum fun m r => r * z.coeff m := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul, coeff_add, Finsupp.add_apply, ha, hb, coeff_add,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single m r =>
    have h := coeff_single_mul_mul (domCongr ℤ ℤ (MulEquiv.inv H) z) r m m⁻¹
    rw [mul_inv_cancel, coeff_domCongr] at h
    rw [h, coeff_single, Finsupp.sum_single_index (zero_mul _)]
    simp

theorem eq_zero_of_mul_domCongr_inv_eq_zero {x : MonoidAlgebra ℤ H}
    (hx : x * domCongr ℤ ℤ (MulEquiv.inv H) x = 0) : x = 0 := by
  have h := coeff_one_mul_domCongr_inv x x
  rw [hx, coeff_zero, Finsupp.zero_apply, Finsupp.sum, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg _] at h
  ext m
  by_contra hm
  exact hm (mul_self_eq_zero.mp (h m (Finsupp.mem_support_iff.mpr hm)))

theorem isReduced_monoidAlgebra_int : IsReduced (MonoidAlgebra ℤ H) := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx => ?_
  set s := domCongr ℤ ℤ (MulEquiv.inv H)
  have hs : s (s x) = x := by
    ext m
    simp [s]
  refine eq_zero_of_mul_domCongr_inv_eq_zero (eq_zero_of_mul_domCongr_inv_eq_zero ?_)
  change x * s x * s (x * s x) = 0
  rw [map_mul, hs, show x * s x * (s x * x) = x ^ 2 * (s x) ^ 2 by ring, hx, zero_mul]

/-- Two elements of `Q(ℤ[H])` with equal images in every field are equal. -/
theorem eq_of_forall_field {a b : FractionRing (MonoidAlgebra ℤ H)}
    (h : ∀ (F : Type) [Field F] (ψ : FractionRing (MonoidAlgebra ℤ H) →+* F), ψ a = ψ b) :
    a = b := by
  have := isReduced_monoidAlgebra_int (H := H)
  have : IsReduced (FractionRing (MonoidAlgebra ℤ H)) :=
    inferInstanceAs (IsReduced (Localization _))
  rw [← sub_eq_zero]
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.mpr fun J hJ => ?_)
  have hF := h (FractionRing (FractionRing (MonoidAlgebra ℤ H) ⧸ J))
    ((algebraMap (FractionRing (MonoidAlgebra ℤ H) ⧸ J) _).comp (Ideal.Quotient.mk J))
  exact Ideal.Quotient.eq.mp (IsFractionRing.injective _ _ hF)

end Canon

end

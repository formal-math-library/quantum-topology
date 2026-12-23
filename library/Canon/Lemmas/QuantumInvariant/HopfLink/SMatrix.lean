/-
The invariant of the Hopf link as an entry of the S-matrix.
-/
import Canon.Lemmas.QuantumInvariant.HopfLink.Value
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Published.QuantumGroup.HopfLink

/-!
# The Hopf link and the S-matrix

At a parameter that is not a root of unity, the invariant of the positive Hopf link with framing
zero and the colours `x` and `y` is the quotient of two alternating sums over the Weyl group that
gives the entries of the `S`-matrix.

## Main results

* `QuantumGroup.isLinkValue_hopfLinkValue`: the invariant is `Published.QuantumGroup.hopfLinkValue`.
-/

open scoped Manifold

namespace QuantumGroup

open Published.QuantumGroup QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ}

/-- The numerator of an entry of the `S`-matrix is a value of an alternant. -/
theorem sMatrixNumerator_eq_expEval_weylAlternant (hC : C.IsFiniteType) (x y : I → ℤ) :
    sMatrixNumerator C s x y = expEval s (C.scaledWeightHom (2 • x)) (C.weylAlternant y) := by
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  rw [expEval_weylAlternant, sMatrixNumerator, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [C.scaledWeightHom_apply, two_nsmul, C.scaledWeightForm_add_left, two_mul]

/-- The numerator is symmetric. -/
theorem sMatrixNumerator_symm (x y : I → ℤ) :
    sMatrixNumerator C s x y = sMatrixNumerator C s y x := by
  rw [sMatrixNumerator, ← finsum_comp_equiv (Equiv.inv C.weylGroup)]
  refine finsum_congr fun w => ?_
  have hdet : LinearEquiv.det ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) =
      LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) := by
    rw [Subgroup.coe_inv, map_inv, Int.units_inv_eq_self]
  have hform := C.scaledWeightForm_apply_apply w.2 x
    (((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)
  rw [Subgroup.coe_inv, ← LinearEquiv.mul_apply, mul_inv_cancel] at hform
  rw [Equiv.inv_apply, hdet, Subgroup.coe_inv, ← hform, C.scaledWeightForm_comm]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The value at the inverse parameter. -/
theorem expEval_inv (φ : (I → ℤ) →+ ℤ) (a : AddMonoidAlgebra ℤ (I → ℤ)) :
    (expEval s⁻¹ φ a : K) = expEval s (-φ) a := by
  rw [expEval_apply, expEval_apply]
  exact finsum_congr fun μ => by rw [inv_zpow', AddMonoidHom.neg_apply]

/-- **The invariant of the Hopf link is the entry of the `S`-matrix.** -/
theorem weylQuantumDim_mul_expEval_eq_hopfLinkValue (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    (x y : I → ℤ) :
    weylQuantumDim C s x *
        expEval s (C.scaledWeightHom (2 • (x + C.rho))) (C.weylCharacter y) =
      hopfLinkValue C s x y := by
  obtain ⟨w₀, hw₀⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC
  have hφ : -C.scaledPairing (⇑(-C.twoRho)) = C.scaledWeightHom (2 • C.rho) :=
    AddMonoidHom.ext fun ν => by
      rw [AddMonoidHom.neg_apply, C.scaledPairing_apply, C.scaledWeightHom_apply,
        ← hC.toWeight_twoRho, C.scaledWeightForm_toWeight_left, Finsupp.coe_neg,
        C.form_neg_left, mul_neg, neg_neg]
  have h0 : sMatrixNumerator C s C.rho C.rho ≠ 0 := by
    rw [sMatrixNumerator_eq_expEval_weylAlternant hC, ← hφ, ← expEval_inv]
    exact expEval_weylAlternant_rho_ne_zero C s⁻¹ hC (by rwa [isOfFinOrder_inv_iff])
  have h1 : weylQuantumDim C s x * sMatrixNumerator C s C.rho C.rho =
      sMatrixNumerator C s (x + C.rho) C.rho := by
    rw [weylQuantumDim_eq_expEval_weylCharacter hC hs,
      expEval_weylCharacter_of_weightWord (ψ := C.scaledWeightHom (2 • C.rho)) (w := w₀) x
        fun ν => ?_, sMatrixNumerator_symm (x + C.rho),
      sMatrixNumerator_eq_expEval_weylAlternant hC, sMatrixNumerator_eq_expEval_weylAlternant hC,
      ← map_mul, mul_comm, hC.weylAlternant_rho_mul_weylCharacter]
    rw [← neg_neg (C.scaledPairing (⇑(-C.twoRho))), hφ, AddMonoidHom.neg_apply,
      C.scaledWeightHom_apply, C.scaledWeightHom_apply, hw₀.scaledWeightForm_rho_weightWord,
      neg_neg]
  rw [hopfLinkValue, eq_div_iff h0, mul_right_comm, h1,
    sMatrixNumerator_eq_expEval_weylAlternant hC, sMatrixNumerator_eq_expEval_weylAlternant hC,
    ← map_mul, hC.weylAlternant_rho_mul_weylCharacter]

/-- **The quantum invariant of the Hopf link.** -/
theorem isLinkValue_hopfLinkValue (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hL : L.IsotopicB Kirby.complexHopf) :
    IsLinkValue C s ⟨L, fun _ => 0⟩ ![x, y] (hopfLinkValue C s x y) :=
  weylQuantumDim_mul_expEval_eq_hopfLinkValue hC hs x y ▸ isLinkValue_complexHopf hC hs hx hy hL

end QuantumGroup

import Canon.Lemmas.Soergel.SumTensor
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.TwistedCoordinates
import Canon.Lemmas.Soergel.MellitExtGroups

/-!
# The Koszul resolution of the polynomial ring over its tensor square over the sum of the variables

The term of the regular bimodule is the polynomial ring `R` as a graded module over the tensor
product of `R` with itself over `k[x_1 + … + x_n]`. The Koszul complex of the differences
`x_i ⊗ 1 - 1 ⊗ x_i`, for all the variables but the last one, resolves it.

## Main results

* `Soergel.isKoszulResolved_mellitUnit`.
-/

open MvPolynomial TensorProduct GradedModuleCatB

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

variable (k) in
/-- The difference `x_i ⊗ 1 - 1 ⊗ x_i` of the two copies of a variable that is not the last one. -/
def mellitDifference (i : Fin (n - 1)) : MellitRing k n :=
  SumTensor.difference k i

variable (k n) in
/-- The unit of the polynomial ring, in the term of the regular bimodule. -/
def mellitUnit : (regular k n).mellitTerm 0 :=
  ⟨ofPoly 1, Submodule.mem_iSup_of_mem 0
    ⟨ofPoly_one_mem_piece, fun f _ => LinearMap.congr_fun (lact_eq_ract_regular k n f) _⟩⟩

/-- A tensor acts on the unit by the product of its factors. -/
theorem coe_smul_mellitUnit (t : MellitRing k n) :
    (t • mellitUnit k n).1 = ofPoly (SumTensor.multiplication k n t) := by
  induction t using MellitRing.induction_on with
  | tmul f g =>
    change lact (regular k n) f (ract (regular k n) g (ofPoly 1)) = ofPoly (f * g)
    rw [← lact_eq_ract_regular, lact_regular, lact_regular, mul_one]
  | add s t hs ht =>
    exact (congrArg Subtype.val (add_smul s t (mellitUnit k n))).trans
      ((congrArg₂ (· + ·) hs ht).trans
        (map_add (ofPoly.toLinearMap.toAddMonoidHom.comp
          (SumTensor.multiplication k n).toAddMonoidHom) s t).symm)

/-- An element kills the unit if and only if its product is zero. -/
theorem smul_mellitUnit_eq_zero_iff {t : MellitRing k n} :
    t • mellitUnit k n = 0 ↔ SumTensor.multiplication k n t = 0 := by
  rw [← (ofPoly (k := k) (n := n)).map_eq_zero_iff, ← coe_smul_mellitUnit]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable (k n) in
/-- The Koszul complex of the differences of the two copies of the variables, for all the variables
but the last one, resolves the polynomial ring. -/
theorem isKoszulResolved_mellitUnit :
    IsKoszulResolved (𝒜 := mellitRingPiece k n) (mellitDifference k) 2 (mellitUnit k n) := by
  refine .of_algEquiv (SumTensor.polynomialEquiv k n : MellitRing k n ≃ₐ[k] _) Sum.inr_injective
    SumTensor.polynomialEquiv_difference SumTensor.difference_mem
    ⟨ofPoly_one_mem_piece, fun f _ => LinearMap.congr_fun (lact_eq_ract_regular k n f) _⟩
    (fun i => smul_mellitUnit_eq_zero_iff.2 ?_)
    (fun x => ⟨(ofPoly.symm x.1 ⊗ₜ 1 : SumTensor k n),
      Subtype.ext ((coe_smul_mellitUnit _).trans ?_)⟩)
    fun t ht => SumTensor.polynomialEquiv_mem (smul_mellitUnit_eq_zero_iff.1 ht)
  · change SumTensor.multiplication k n (X _ ⊗ₜ 1 - 1 ⊗ₜ X _) = 0
    rw [map_sub, SumTensor.multiplication_tmul, SumTensor.multiplication_tmul, one_mul, mul_one,
      sub_self]
  · rw [SumTensor.multiplication_tmul, mul_one, LinearEquiv.apply_symm_apply]

end Soergel

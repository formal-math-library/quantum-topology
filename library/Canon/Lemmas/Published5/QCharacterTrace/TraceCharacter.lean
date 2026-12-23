/-
The q-character by transfer matrices as a sum over the ℓ-weight spaces.
-/
import Canon.Lemmas.Published5.QCharacterTrace.Monomials
import Canon.FurtherNotions.TransferMatrixCharacter

/-!
# The q-character by transfer matrices as a sum over the ℓ-weight spaces

## Main definitions

* `Published5.QCharacterTrace.yMonomial`: the monomials in the series `Y_{i,a}` over `H`.

## Main results

* `Published5.QCharacterTrace.yMonomial_single`: the variables.
* `Published5.QCharacterTrace.symmetrizedQuantumCartanMatrix_eq`: `B(v) = D(v) C(v)`.
* `Published5.QCharacterTrace.traceCharacter_eq_finsum`: the q-character of a module.
* `Published5.QCharacterTrace.traceCharacter_eq_lift`: it is the image of the q-character that
  counts ℓ-weights.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct _root_.QuantumAffine
open FurtherNotions.TransferMatrixCharacter StatementNotions.MeromorphicTensor

namespace Published5.QCharacterTrace

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The character `λ ↦ q^{(2ρ,λ)} k̃_{-λ}` of the weight lattice. -/
noncomputable def weightHom : Multiplicative (I → ℤ) →* CartanHalf I where
  toFun y := ((q ^ C.form C.twoRho y.toAdd : ℂˣ) : ℂ) • kTilde (-y.toAdd)
  map_one' := by
    have h0 : C.form C.twoRho 0 = 0 := by simp [CartanDatum.form]
    rw [toAdd_one, h0, neg_zero, zpow_zero, Units.val_one, one_smul]
    rfl
  map_mul' y z := by
    have h0 : C.form C.twoRho (y.toAdd + z.toAdd) =
        C.form C.twoRho y.toAdd + C.form C.twoRho z.toAdd := by
      simp [CartanDatum.form, mul_add, Finset.sum_add_distrib]
    rw [toAdd_mul, h0, neg_add, zpow_add, Units.val_mul, smul_mul_smul_comm]
    exact congrArg _ (by simp [kTilde, AddMonoidAlgebra.single_mul_single])

/-- The monomials in the series `Y_{i,a}` over `H`. -/
noncomputable def yMonomial : Multiplicative (I × ℂˣ →₀ ℤ) →* PowerSeries (CartanHalf I) :=
  monomialHom C q (weightHom C q) fun j n => hNeg j n.toPNat'

/-- The monomial of one variable is the series `Y_{i,a}`. -/
theorem yMonomial_single (i : I) (a : ℂˣ) :
    yMonomial C q (.ofAdd (Finsupp.single (i, a) 1)) = yVariable C q i a := by
  change PowerSeries.C (weightHom C q (.ofAdd (monomialWeight (Finsupp.single (i, a) 1)))) *
    PowerSeries.mk (expCoeff (monomialExponent C q (fun j n => hNeg j n.toPNat')
      (Finsupp.single (i, a) 1))) = _
  rw [monomialWeight_single, yVariable]
  refine congrArg _ (congrArg _ (funext fun n =>
    ComparisonTheorems.QuantumAffine.expCoeff_congr (fun m hm => ?_) n))
  rw [monomialExponent, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero hm)]

variable {C} in
/-- **`B(v) = D(v) C(v)`** for a simple Cartan datum, with the diagonal matrix `D(v)` of the
`[d_i]_v`. -/
theorem symmetrizedQuantumCartanMatrix_eq (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (v : ℂˣ) : symmetrizedQuantumCartanMatrix C v =
      Matrix.diagonal (fun i => qInt v (C.d i)) * quantumCartanMatrix C v := by
  ext i j
  rw [Matrix.diagonal_mul, symmetrizedQuantumCartanMatrix, Matrix.of_apply, CartanDatum.pairing,
    quantumCartanMatrix]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, C.cartan_diag, mul_two, qInt_add, qInt_two]
    simp [zpow_neg]
    ring
  · rw [if_neg hij]
    have hn := C.cartan_nonpos i j hij
    by_cases h1 : C.cartan i j < -1
    · simp [GarsideBaxter.Transfer.d_eq_one_of_cartan_lt_neg_one hC hind hgcd h1]
    · rcases (by omega : C.cartan i j = 0 ∨ C.cartan i j = -1) with h | h <;> simp [h, qInt_neg]

variable {C q} in
/-- **The q-character by transfer matrices** of a module is the sum of the monomials of its ℓ-weight
spaces, counted with their dimensions. -/
theorem traceCharacter_eq_finsum (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) :
    traceCharacter C q V =
      ∑ᶠ mon, finrank ℂ (lWeightSpace C q V mon) • yMonomial C q (.ofAdd mon) := by
  refine Eq.trans ?_ (mk_partialTrace_eq_finsum hC hind hgcd hq V.typeOne
    (fun j n => hNeg j n.toPNat')
    (f := fun y => ((q ^ C.form C.twoRho y : ℂˣ) : ℂ) • 1) (g := fun y => kTilde (-y))
    fun y => by rw [smul_mul_assoc, one_mul]; rfl)
  refine congrArg PowerSeries.mk (funext fun n => ?_)
  refine congrArg (fun E => FurtherNotions.TransferMatrixCharacter.partialTrace C q V
    (weightOperator C q V _ * E * weightOperator C q V _))
    (ComparisonTheorems.QuantumAffine.expCoeff_congr (fun m hm => ?_) n)
  have hm' : (m.toPNat' : ℕ) = m := by rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero hm)]
  rw [exponent, hm']
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have h1 : hAction C q V i m.toPNat' =
      qInt q (C.d i) • Algebra.lsmul ℂ ℂ V (hMode C q 1 i m) := by
    rw [hMode, dif_neg hm]
    exact congrArg (fun r => qInt q (C.d i) • Algebra.lsmul ℂ ℂ V (h C q i r))
      (Subtype.ext (by simp [hm']))
  rw [h1, symmetrizedQuantumCartanMatrix_eq hC hind hgcd]

variable {C q} in
/-- The q-character by transfer matrices is the image of the q-character that counts ℓ-weights. -/
theorem traceCharacter_eq_lift (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) :
    traceCharacter C q V = AddMonoidAlgebra.lift ℤ _ _ (yMonomial C q) (qCharacter C q V) := by
  have hspace : {m | lWeightSpace C q V m ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep
    (Checks.QuantumAffine.isInternal_lWeightSpace hq V.typeOne hC).submodule_iSupIndep
  rw [traceCharacter_eq_finsum hC hind hgcd hq V, qCharacter]
  refine Eq.trans (finsum_congr fun m => ?_) (AddMonoidHom.map_finsum
    (AddMonoidAlgebra.lift ℤ _ _ (yMonomial C q)).toRingHom.toAddMonoidHom
    (hspace.subset fun m hm h0 => hm ?_)).symm
  · exact ((AddMonoidAlgebra.lift_single ..).trans (natCast_zsmul ..)).symm
  · rw [h0, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]

end Published5.QCharacterTrace

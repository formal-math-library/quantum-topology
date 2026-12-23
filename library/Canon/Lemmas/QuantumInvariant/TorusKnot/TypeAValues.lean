/-
The twist and the quantum dimension of type A in terms of partitions.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.QuantumDimension
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# Quantum dimensions and twists of type `A` at the specialisation `v = s ^ (-N)`

* `QuantumGroup.weylQuantumDim_eq_expEval_weylCharacter`: Weyl's quotient is the value of the
  character.
* `QuantumGroup.weylQuantumDim_typeAWeight`: for type `A_n` it is the Jacobi–Trudi determinant
  in the complete functions of `u ^ (-n), u ^ (2 - n), …, u ^ n`, `u = s ^ (n + 1)`.
* `QuantumGroup.zpow_contentSum_typeAWeight`: `u ^ (κ + (n + 1) S) = θ * s ^ (S ^ 2)`, for the
  twist scalar `θ`, the size `S` and the content sum `κ`; `QuantumGroup.sum_two_mul_content`
  gives `κ` row by row.
-/

namespace QuantumGroup

open JacobiTrudi Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ}

/-- Weyl's quotient is the value of the Weyl character at `e^μ ↦ v ^ (-2ρ, μ)`. -/
theorem weylQuantumDim_eq_expEval_weylCharacter (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    (μ : I → ℤ) :
    weylQuantumDim C s μ =
      expEval s (C.scaledPairing (⇑(-C.twoRho))) (C.weylCharacter μ) := by
  rw [weylQuantumDim, ← hC.weylAlternant_rho_mul_weylCharacter μ, map_mul,
    inv_mul_cancel_left₀ (expEval_weylAlternant_rho_ne_zero C s hC hs)]

variable {n : ℕ}

/-- The value of `e^(ε_j)`. -/
theorem expEval_typeAExp (s : Kˣ) (j : Fin (n + 1)) :
    expEval s ((CartanDatum.typeA n).scaledPairing (⇑(-(CartanDatum.typeA n).twoRho)))
        (CartanDatum.typeAExp n j) =
      (((s ^ ((n : ℤ) + 1)) ^ (2 * (j : ℤ) - n) : Kˣ) : K) := by
  rw [CartanDatum.typeAExp, expEval_single, Int.cast_one, one_mul,
    CartanDatum.scaledPairing_apply, Finsupp.coe_neg, CartanDatum.form_neg_left,
    CartanDatum.form_twoRho_typeAWeight_single, CartanDatum.index_typeA, ← zpow_mul]
  congr 2
  ring

/-- **The quantum dimension of type `A` is the principal specialisation of a Schur function.** -/
theorem weylQuantumDim_typeAWeight (hs : ¬ IsOfFinOrder s) {a : Fin (n + 1) → ℕ}
    (ha : Antitone a) :
    weylQuantumDim (CartanDatum.typeA n) s
        (CartanDatum.typeAWeight n fun i => (a i : ℤ)) =
      jtDet (completeHom fun j : Fin (n + 1) =>
        (((s ^ ((n : ℤ) + 1)) ^ (2 * (j : ℤ) + 1 - (n + 1 : ℕ)) : Kˣ) : K)) a := by
  rw [weylQuantumDim_eq_expEval_weylCharacter (CartanDatum.isFiniteType_typeA n) hs,
    CartanDatum.weylCharacter_typeAWeight_eq_jtDet ha]
  refine (map_jtDet (expEval s _).toRingHom _ a).trans ?_
  congr 1
  funext k
  rw [map_completeHom]
  congr 1
  funext j
  refine (expEval_typeAExp s j).trans ?_
  congr 2
  push_cast
  ring

/-- The twice content of one row. -/
theorem sum_two_mul_content (i b : ℕ) :
    ∑ j ∈ range b, 2 * ((j : ℤ) - i) = (b : ℤ) * ((b : ℤ) - 1 - 2 * i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- **The framing twist and the ribbon twist.**  With `S` the size and `κ` twice the content sum
of the rows `a`, and `u = s ^ (n + 1)`, the skein's twist `u ^ ((n + 1) S + κ)` is the scalar
`s ^ (μ, μ + 2ρ)` in the scaled form times `s ^ (S ^ 2)`. -/
theorem zpow_contentSum_typeAWeight (s : Kˣ) (a : Fin (n + 1) → ℤ) :
    (s ^ ((n : ℤ) + 1)) ^
        (((n : ℤ) + 1) * ∑ i, a i + ∑ i, a i * (a i - 1 - 2 * (i : ℕ))) =
      s ^ (CartanDatum.typeA n).scaledWeightForm (CartanDatum.typeAWeight n a)
          (CartanDatum.typeAWeight n a + 2 • (CartanDatum.typeA n).rho) *
        s ^ (∑ i, a i) ^ 2 := by
  rw [CartanDatum.scaledWeightForm_typeAWeight_casimir, ← zpow_mul, ← zpow_add]
  congr 1
  ring

end QuantumGroup

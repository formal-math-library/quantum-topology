/-
The lower half of Lusztig's integral form at the fourth power of the variable.
-/
import Canon.Lemmas.SharedLemmasB.LusztigHalves

/-!
# The lower half of Lusztig's form of type `A₁` at `q²`

The substitution of `X⁴` for `X` carries the integral form `U_A⁻` of the negative part into
Lusztig's form at `X⁴`. Its image spans, over the Laurent polynomials in `X`, exactly the
polynomials in `F` that lie in the form: their coefficients are seen on the Weyl modules.

* `SharedLemmasB.mem_span_lusztigFormNeg_iff`
-/

open QuantumGroup QuantumGroup.Uq

namespace SharedLemmasB

/-- The coefficients, with respect to the divided powers, of a polynomial in `F` that lies in the
form at `q²` are Laurent polynomials. -/
theorem coeff_mul_factorial_mem {p : Polynomial (RatFunc ℚ)}
    (hp : Polynomial.aeval lusztigFormSlTwo.F p ∈ lusztigFormSlTwo) (m : ℕ) :
    p.coeff m * lusztigFormSlTwo.factorial m ∈ laurentSubalgebra ℤ ℚ := by
  have hle : lusztigFormSlTwo ≤ lusztigFormOver (laurentSubalgebra ℤ ℚ) (genericParameter ℚ ^ 4)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) := by
    have h : ∀ n : ℕ, qFactorial ((genericParameter ℚ ^ 4) ^ (CartanDatum.typeA 1).d default) n =
        lusztigFormSlTwo.factorial n := fun n => by
      rw [Sl2Weyl.typeA_one_d, pow_one, qFactorial_genericParameter_pow_four,
        lusztigFormSlTwo.factorial]
    rw [← adjoin_rankOne_eq_lusztigFormOver]
    simp only [h]
    exact le_rfl
  have h := Sl2Weyl.slTwoSqRep_apply_mem m (hle hp) (Fin.last m) 0
  have hF := Sl2Weyl.slTwoSqRep_F m
  rw [← Polynomial.aeval_algHom_apply, hF, Polynomial.aeval_eq_sum_range, Matrix.sum_apply,
    Finset.sum_eq_single m] at h
  · rwa [Matrix.smul_apply, Sl2Weyl.F_pow, Matrix.smul_apply, Sl2Weyl.FDiv_apply, Fin.val_last,
      Fin.val_zero, zero_add, if_pos rfl, qBinomial_self, smul_eq_mul, smul_eq_mul, mul_one,
      qFactorial_genericParameter_pow_four] at h
  · intro r _ hr
    rw [Matrix.smul_apply, Sl2Weyl.F_pow, Matrix.smul_apply, Sl2Weyl.FDiv_apply, Fin.val_last,
      Fin.val_zero, zero_add, if_neg hr.symm, smul_zero, smul_zero]
  · intro hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hm), zero_smul, Matrix.zero_apply]

variable {σ : RatFunc ℚ →+* RatFunc ℚ}
  (hσ : Units.map (σ : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) = genericParameter ℚ ^ 4)

/-- **The image of `U_A⁻` spans the part of the form at `q²` in the negative half.** -/
theorem mem_span_lusztigFormNeg_iff (x : lusztigFormSlTwo.Carrier) :
    x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
        (fieldChange σ _ _ (RootDatum.rootLattice (CartanDatum.typeA 1)) hσ ''
          lusztigFormNeg ℤ ℚ (RootDatum.rootLattice (CartanDatum.typeA 1))) ↔
      x ∈ lusztigFormSlTwo ∧ x ∈ Algebra.adjoin (RatFunc ℚ) {lusztigFormSlTwo.F} := by
  have hF : lusztigFormSlTwo.F ∈ Algebra.adjoin (RatFunc ℚ) {lusztigFormSlTwo.F} :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · rw [lusztigFormSlTwo_eq_adjoin hσ]
        exact Algebra.subset_adjoin (Or.inr ⟨y, Or.inl hy, rfl⟩)
      · induction hy using Algebra.adjoin_induction with
        | mem y hy =>
          obtain ⟨i, n, rfl⟩ := hy
          rw [fieldChange_dividedPower_F hσ]
          exact Subalgebra.smul_mem _ (pow_mem hF n) _
        | algebraMap a =>
          have h : fieldChange σ _ _ (RootDatum.rootLattice (CartanDatum.typeA 1)) hσ
              ((a : RatFunc ℚ) • 1) = σ a • 1 := by
            rw [fieldChange_smul, map_one]
          rw [Algebra.algebraMap_eq_smul_one]
          exact h ▸ Subalgebra.smul_mem _ (one_mem _) _
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      exact ⟨Subalgebra.smul_mem _ hx.1 a, Subalgebra.smul_mem _ hx.2 (a : RatFunc ℚ)⟩
  · rintro ⟨hx, hp⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hp
    obtain ⟨p, rfl⟩ := hp
    have hc := coeff_mul_factorial_mem hx
    change Polynomial.aeval lusztigFormSlTwo.F p ∈ _
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun m _ => ?_
    have h0 : lusztigFormSlTwo.factorial m ≠ 0 := by
      rw [lusztigFormSlTwo.factorial, ← qFactorial_genericParameter_pow_four]
      exact qFactorial_ne_zero _ genericParameter_pow_four_zpow_eq_one m
    have h : p.coeff m • lusztigFormSlTwo.F ^ m = (⟨_, hc m⟩ : laurentSubalgebra ℤ ℚ) •
        fieldChange σ _ _ (RootDatum.rootLattice (CartanDatum.typeA 1)) hσ
          (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d 0) (Uq.F _ _ _ 0) m) := by
      rw [fieldChange_dividedPower_F hσ]
      refine Eq.trans ?_ (smul_smul (p.coeff m * lusztigFormSlTwo.factorial m)
        (lusztigFormSlTwo.factorial m)⁻¹ (lusztigFormSlTwo.F ^ m)).symm
      rw [mul_inv_cancel_right₀ h0]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Algebra.subset_adjoin ⟨0, m, rfl⟩, rfl⟩)

end SharedLemmasB

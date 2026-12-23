import Canon.Lemmas.MainEquivalence.ProjectiveLine.LineSymbol

/-!
# Modules over operators on the product with a line
-/

noncomputable section

open MvPolynomial

namespace Module.End

variable {D M : Type*} [Ring D] [AddCommGroup M] [Module D M] {t d : Module.End D M}
  (h : ∀ x, d (t x) = t (d x) + x)

include h

theorem apply_pow_of_apply_eq_zero {x : M} (hx : d x = 0) (i : ℕ) :
    d ((t ^ (i + 1)) x) = (i + 1) • (t ^ i) x := by
  induction i with
  | zero => simp [h, hx]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, h, ih, map_nsmul, ← Module.End.mul_apply, ← pow_succ',
      succ_nsmul _ (i + 1)]

theorem eq_zero_of_pow_apply_eq_zero (hD : ∀ m : ℕ, ∃ c : D, (m + 1) • c = 1) {x : M}
    (hx : d x = 0) {i : ℕ} (hi : (t ^ i) x = 0) : x = 0 := by
  induction i with
  | zero => exact hi
  | succ i ih =>
    have h1 := congrArg d hi
    rw [apply_pow_of_apply_eq_zero h hx, map_zero] at h1
    obtain ⟨c, hc⟩ := hD i
    exact ih (by rw [← one_smul D ((t ^ i) x), ← hc, smul_assoc, smul_comm, h1, smul_zero])

/-- Powers of a variable are independent over the elements that the derivation annihilates. -/
theorem eq_zero_of_sum_pow_eq_zero (hD : ∀ m : ℕ, ∃ c : D, (m + 1) • c = 1) (m : ℕ) :
    ∀ y : ℕ → M, (∀ i, d (y i) = 0) → ∑ i ∈ Finset.range m, (t ^ i) (y i) = 0 →
      ∀ i < m, y i = 0 := by
  induction m with
  | zero => exact fun y _ _ i hi => absurd hi i.not_lt_zero
  | succ m ih =>
    intro y hy hsum
    have h1 := congrArg d hsum
    rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, Module.End.one_apply, hy, add_zero,
      map_zero, Finset.sum_congr rfl fun i _ => apply_pow_of_apply_eq_zero h (hy (i + 1)) i] at h1
    have h2 := ih (fun i => (i + 1) • y (i + 1)) (fun i => by rw [map_nsmul, hy, smul_zero])
      (by simpa only [map_nsmul] using h1)
    have h3 : ∀ i < m, y (i + 1) = 0 := fun i hi => by
      obtain ⟨c, hc⟩ := hD i
      rw [← one_smul D (y (i + 1)), ← hc, smul_assoc, smul_comm, h2 i hi, smul_zero]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi => by
      rw [h3 i (Finset.mem_range.1 hi), map_zero], zero_add, pow_zero, Module.End.one_apply] at hsum
    rintro (_ | i) hi
    · exact hsum
    · exact h3 i (by omega)

end Module.End

namespace DifferentialFrame

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- Operators over a ring that contains the rational numbers can be divided by integers. -/
theorem exists_nsmul_eq_one [Algebra ℚ R] (Φ : DifferentialFrame R D n) (m : ℕ) :
    ∃ c : D, (m + 1) • c = 1 := by
  refine ⟨Φ.coeff (algebraMap ℚ R (m + 1 : ℚ)⁻¹), ?_⟩
  rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, Nat.cast_succ, mul_inv_cancel₀ (by positivity),
    map_one, map_one]

/-- A module over the operators on the product with the line with coordinate `t`, as a module over
the operators on the base with multiplication by `t` and derivation by `t`. -/
structure IsLineChart (Φ : DifferentialFrame R D n)
    (Ψ : DifferentialFrame (Polynomial R) E (n + 1)) {M : Type*} [AddCommGroup M] [Module D M]
    [Module E M] (t d : Module.End D M) : Prop where
  der_last_C : ∀ r, Ψ.der (Fin.last n) (Polynomial.C r) = 0
  der_last_X : Ψ.der (Fin.last n) Polynomial.X = 1
  coeff_C_smul : ∀ r (x : M), Ψ.coeff (Polynomial.C r) • x = Φ.coeff r • x
  coeff_X_smul : ∀ x : M, Ψ.coeff Polynomial.X • x = t x
  op_smul : ∀ (i : Fin n) (x : M), Ψ.op i.castSucc • x = Φ.op i • x
  op_last_smul : ∀ x : M, Ψ.op (Fin.last n) • x = d x

namespace IsLineChart

variable {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {M : Type*} [AddCommGroup M] [Module D M] [Module E M] {t d : Module.End D M}
  (h : IsLineChart Φ Ψ t d)

include h

theorem d_t (x : M) : d (t x) = t (d x) + x := by
  rw [← h.coeff_X_smul, ← h.op_last_smul, ← mul_smul, Ψ.op_coeff, h.der_last_X, map_one, add_smul,
    one_smul, mul_smul, h.coeff_X_smul, h.op_last_smul]

theorem nf_lineSymbol_smul (s : MvPolynomial (Fin n) R) (x : M) :
    Ψ.nf (lineSymbol R n s) • x = Φ.nf s • x := by
  induction s using MvPolynomial.induction_on generalizing x with
  | C r =>
    rw [nf_C, ← h.coeff_C_smul, ← nf_C]
    simp [lineSymbol]
  | add p q hp hq => rw [map_add, map_add, map_add, add_smul, add_smul, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, show lineSymbol R n (X i) = X i.castSucc by simp [lineSymbol], nf_mul_X, nf_mul_X,
      mul_smul, mul_smul, hp, h.op_smul]

theorem coeff_X_pow_smul (i : ℕ) (x : M) : Ψ.coeff (Polynomial.X ^ i) • x = (t ^ i) x := by
  induction i generalizing x with
  | zero => rw [pow_zero, map_one, one_smul, pow_zero, Module.End.one_apply]
  | succ i ih =>
    rw [pow_succ, map_mul, mul_smul, ih, h.coeff_X_smul, pow_succ, Module.End.mul_apply]

theorem nf_lineExtend_smul (p : Polynomial (MvPolynomial (Fin n) R)) (x : M) :
    Ψ.nf (lineExtend R n p) • x = p.sum fun i s => (t ^ i) (Φ.nf s • x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_smul, hp, hq, Polynomial.sum_add_index]
    · simp
    · simp [add_smul]
  | monomial i s =>
    rw [Polynomial.sum_monomial_index _ _ (by simp), ← h.nf_lineSymbol_smul, ← h.coeff_X_pow_smul,
      ← mul_smul, ← nf_C_mul]
    simp [lineExtend, mul_comm]

/-- Operators on elements that are constant along the line. -/
theorem nf_smul_of_d_eq_zero (s : MvPolynomial (Fin (n + 1)) (Polynomial R)) {x : M}
    (hx : d x = 0) :
    Ψ.nf s • x = (lineRestrict R n s).sum fun i s => (t ^ i) (Φ.nf s • x) := by
  obtain ⟨u, hu⟩ := exists_eq_lineExtend s
  conv_lhs => rw [hu]
  rw [map_add, add_smul, nf_mul_X, mul_smul, h.op_last_smul, hx, smul_zero, add_zero,
    h.nf_lineExtend_smul]

end IsLineChart

end DifferentialFrame

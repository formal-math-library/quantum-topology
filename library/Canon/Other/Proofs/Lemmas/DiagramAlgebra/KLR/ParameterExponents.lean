import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic

/-!
# Exponents of the polynomials of KLR parameters

For distinct colours `i`, `j` the exponent of the first variable in `Q i j` is at most `-a i j`,
with equality only for the monomial whose coefficient is the unit `t i j`.
-/

noncomputable section

namespace Canon

namespace KLRParameters

variable {I k : Type*} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) {i j : I}
  {e : Fin 2 →₀ ℕ}

/-- Only the top exponent of the first colour has the largest weight. -/
lemma exponent_le (hij : i ≠ j) {p q : ℕ}
    (h : (D.d i : ℤ) * p + D.d j * q = -(D.d i * D.a i j)) :
    p ≤ (-D.a i j).toNat ∧ (p = (-D.a i j).toNat → q = 0) := by
  have ha := D.a_nonpos hij
  have hi : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  have hj : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have hh : ((-D.a i j).toNat : ℤ) = -D.a i j := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, fun hp => ?_⟩
  · by_contra hlt
    have h' : ((-D.a i j).toNat : ℤ) + 1 ≤ p := by omega
    nlinarith
  · subst hp
    rw [hh] at h
    have : (D.d j : ℤ) * q = 0 := by linarith
    simpa [(D.d_pos j).ne'] using this

/-- The exponents of the polynomial of two colours. -/
lemma exponent_fst_le (hij : i ≠ j) (he : e ∈ (P.Q i j).support) :
    e 0 ≤ (-D.a i j).toNat ∧
      (e ≠ Finsupp.single 0 (-D.a i j).toNat → e 0 < (-D.a i j).toNat) := by
  have hw := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 he)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, CartanDatum.dot,
    D.a_self] at hw
  obtain ⟨h₁, h₂⟩ := exponent_le (p := e 0) (q := e 1) hij (by linarith)
  refine ⟨h₁, fun hne => lt_of_le_of_ne h₁ fun h => hne ?_⟩
  ext x
  fin_cases x <;> simp [h, h₂ h]

/-- The exponents of the polynomial with the colours exchanged. -/
lemma exponent_snd_le (hij : i ≠ j) (he : e ∈ (P.Q j i).support) :
    e 1 ≤ (-D.a i j).toNat ∧
      (e ≠ Finsupp.single 1 (-D.a i j).toNat → e 1 < (-D.a i j).toNat) := by
  have hw := P.isWeightedHomogeneous hij.symm (MvPolynomial.mem_support_iff.1 he)
  have hs := D.symmetrizable i j
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, CartanDatum.dot,
    D.a_self] at hw
  obtain ⟨h₁, h₂⟩ := exponent_le (p := e 1) (q := e 0) hij (by linarith)
  refine ⟨h₁, fun hne => lt_of_le_of_ne h₁ fun h => hne ?_⟩
  ext x
  fin_cases x <;> simp [h, h₂ h]

/-- The scalar `t i j` is the coefficient of the top monomial of `Q i j`. -/
lemma coeff_top_eq_t (hij : i ≠ j) :
    MvPolynomial.coeff (Finsupp.single 0 (-D.a i j).toNat) (P.Q i j) = P.t i j := by
  rw [t, dif_pos hij, IsUnit.unit_spec]

/-- The scalar `t i j` is the coefficient of the top monomial of `Q j i`. -/
lemma coeff_top_swap_eq_t (hij : i ≠ j) :
    MvPolynomial.coeff (Finsupp.single 1 (-D.a i j).toNat) (P.Q j i) = P.t i j := by
  have h := P.coeff_top_eq_t hij
  rw [← MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _),
    P.Q_swap, Finsupp.mapDomain_single, Equiv.swap_apply_left] at h
  exact h

end KLRParameters

end Canon

end

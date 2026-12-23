import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal

/-!
# The antipode on the binomial elements

`S [K; c; t] = (-1)^t [K; t - 1 - c; t]`, so that a functional supported in the weight `μ`
has weight `-μ` in the dual module.
-/

noncomputable section

namespace Canon

/-- The reflection of the upper entry: `(-1)^t [m + t - 1, t] = [-m, t]`. -/
lemma neg_one_pow_mul_qChoose {R : Type*} [CommRing R] (q : Rˣ) (m : ℤ) (t : ℕ) :
    (-1) ^ t * qChoose q (m + (t : ℤ) - 1) t = qChoose q (-m) t := by
  unfold qChoose
  split_ifs with h₁ h₂ h₂
  · rcases t with _ | t
    · simp
    · rw [qBinom_eq_zero_of_lt q (by omega), qBinom_eq_zero_of_lt q (by omega), mul_zero]
  · rw [show ((t : ℤ) - -m - 1).toNat = (m + (t : ℤ) - 1).toNat by omega]
  · rw [show ((t : ℤ) - (m + (t : ℤ) - 1) - 1).toNat = (-m).toNat by omega, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · rcases t with _ | t
    · simp
    · omega

namespace QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X} (i : I)

lemma antipode_kFactor (a : ℤ) :
    HopfAlgebra.antipode (RatFunc ℚ) (kFactor i a : QuantumGroup R qVar) = -kFactor i (-a) := by
  simp [kFactor, Ki_eq]

lemma antipode_kBinom (c : ℤ) : ∀ t : ℕ,
    HopfAlgebra.antipode (RatFunc ℚ) (kBinom i c t : QuantumGroup R qVar) =
      (-1 : RatFunc ℚ) ^ t • kBinom i ((t : ℤ) - 1 - c) t
  | 0 => by simp [kBinom, HopfAlgebra.antipode_one]
  | t + 1 => by
    rw [kBinom_succ', HopfAlgebra.antipode_mul_antidistrib, map_smul, antipode_kBinom c t,
      antipode_kFactor, kBinom_succ_top]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul, smul_neg, Nat.cast_succ,
      add_sub_cancel_right, pow_succ, neg_smul]
    rw [show (t : ℤ) - c - 1 = (t : ℤ) - 1 - c by ring, neg_sub]
    ring_nf

end QuantumGroup

namespace LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

lemma antipode_ofForm_kBinom (i : I) (c : ℤ) (t : ℕ) :
    HopfAlgebra.antipode k (ofForm D ζ (lusztigForm.kBinom D i c t)) =
      (-1 : k) ^ t • ofForm D ζ (lusztigForm.kBinom D i ((t : ℤ) - 1 - c) t) := by
  rw [antipode_ofForm, show (-1 : k) ^ t = evalLaurent ζ ((-1 : LaurentPolynomial ℚ) ^ t) by simp,
    ← ofForm_smul]
  congr 1
  refine Subtype.ext ((lusztigForm.coe_antipode _ _).trans
    ((QuantumGroup.antipode_kBinom i c t).trans ?_))
  simp [QuantumGroup.laurent_smul_def, lusztigForm.kBinom]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] {μ : I → ℤ} {x : M}

/-- The antipode of `[K_i; 0; t]` acts on the weight `μ` as `[K_i; 0; t]` on the weight `-μ`. -/
lemma antipode_kBinom_smul_of_mem (hx : x ∈ weightSpace D ζ M μ) (i : I) (t : ℕ) :
    HopfAlgebra.antipode k (ofForm D ζ (lusztigForm.kBinom D i 0 t)) • x =
      qChoose (ζ ^ D.d i) (-μ i) t • x := by
  rw [antipode_ofForm_kBinom, smul_assoc, kBinom_smul_of_mem hx, smul_smul,
    show μ i + ((t : ℤ) - 1 - 0) = μ i + (t : ℤ) - 1 by ring, neg_one_pow_mul_qChoose]

/-- The antipode of `K_i` acts on the weight `μ` as `K_i` on the weight `-μ`. -/
lemma antipode_K_smul_of_mem (hx : x ∈ weightSpace D ζ M μ) (i : I) :
    HopfAlgebra.antipode k (ofForm D ζ (lusztigForm.K D (Finsupp.single i 1))) • x =
      (((ζ ^ D.d i) ^ (-μ i) : kˣ) : k) • x := by
  rw [antipode_ofForm, show HopfAlgebra.antipode (LaurentPolynomial ℚ)
      (lusztigForm.K D (Finsupp.single i 1)) = lusztigForm.K D (Finsupp.single i (-1)) from
    Subtype.ext ((lusztigForm.coe_antipode _ _).trans (by simp [lusztigForm.K])),
    K_single_smul_of_mem hx, neg_one_mul]

end LusztigSpecialisation

end Canon

end

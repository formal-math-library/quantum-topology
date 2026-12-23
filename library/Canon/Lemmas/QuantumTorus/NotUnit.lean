import Canon.Lemmas.QuantumTorus.FractionField

/-!
# Binomials of a quantum torus are not invertible

In a quantum torus over a domain the binomial `1 + c • e a`, with `c ≠ 0` and `a` outside the
kernel of some additive functional to the integers, has no right inverse: a product
`(1 + c • e a) * P` has at least two coefficients different from zero, at the two ends of the
support of `P` for the functional.

* `Skein.QuantumTorus.regOp_apply`, `coeff_e_mul`: the coefficients of a product `e a * x`;
* `Skein.QuantumTorus.one_add_smul_e_mul_ne_one`, `one_add_smul_e_mul_ne_of_isUnit`: a product
  `(1 + c • e a) * P` is not `1`, and not invertible;
* `Skein.QuantumTorus.FractionField.inv_toFractionField_mul_notMem_range`: in the skew field of
  fractions, `((1 + c • e a) * W)⁻¹ * U` does not lie in the quantum torus when `W ≠ 0` and `U`
  is an invertible element of the quantum torus.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The operator `regOp a` translates the coefficients by `a` and multiplies them by powers of
`q`. -/
theorem regOp_apply (a : Λ) (f : Λ →₀ R) (k : Λ) :
    regOp q ω a f k = ((q ^ ω a (k - a) : Rˣ) : R) * f (k - a) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single b r =>
    rw [regOp_single]
    by_cases h : a + b = k
    · subst h
      simp
    · have h' : b ≠ k - a := fun h' => h (by rw [h']; abel)
      simp [h, h']

/-- The coefficients of a product with a generator on the left. -/
theorem coeff_e_mul (a : Λ) (x : QuantumTorus R q ω) (k : Λ) :
    coeff q ω (e q ω a * x) k = ((q ^ ω a (k - a) : Rˣ) : R) * coeff q ω x (k - a) := by
  have h : coeff q ω (e q ω a * x) = regOp q ω a (coeff q ω x) := by
    simp [coeff, regRep, lift_e]
  rw [h, regOp_apply]

/-- In a quantum torus over a domain, the binomial `1 + c • e a` has no right inverse when
`c ≠ 0` and an additive functional does not vanish at `a`. -/
theorem one_add_smul_e_mul_ne_one [IsDomain R] {c : R} (hc : c ≠ 0) {a : Λ} (ℓ : Λ →+ ℤ)
    (ha : ℓ a ≠ 0) (P : QuantumTorus R q ω) : (1 + c • e q ω a) * P ≠ 1 := by
  intro h
  have hcoeff : ∀ k, coeff q ω ((1 + c • e q ω a) * P) k =
      coeff q ω P k + c * (((q ^ ω a (k - a) : Rˣ) : R) * coeff q ω P (k - a)) := by
    intro k
    rw [add_mul, one_mul, smul_mul_assoc, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, coeff_e_mul, smul_eq_mul]
  have h1 : ∀ k, k ≠ 0 →
      coeff q ω P k + c * (((q ^ ω a (k - a) : Rˣ) : R) * coeff q ω P (k - a)) = 0 := by
    intro k hk
    rw [← hcoeff, h, ← e_zero, coeff_e, Finsupp.single_eq_of_ne hk]
  have hF : (coeff q ω P).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have h2 := hcoeff 0
    rw [h, ← e_zero, coeff_e, h0] at h2
    simp at h2
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ ℓ hF
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ ℓ hF
  have huv := hmin u hu
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · -- the two ends are `a + v` and `u`
    have e1 : a + v = 0 := by
      by_contra hk
      have h3 := h1 (a + v) hk
      have hz : coeff q ω P (a + v) = 0 := by
        by_contra hne
        have h4 := hmin (a + v) (Finsupp.mem_support_iff.2 hne)
        rw [map_add] at h4
        omega
      rw [hz, zero_add, add_sub_cancel_left] at h3
      exact Finsupp.mem_support_iff.1 hv (by simpa [hc] using h3)
    have e2 : u = 0 := by
      by_contra hk
      have h3 := h1 u hk
      have hz : coeff q ω P (u - a) = 0 := by
        by_contra hne
        have h4 := hmax (u - a) (Finsupp.mem_support_iff.2 hne)
        rw [map_sub] at h4
        omega
      rw [hz, mul_zero, mul_zero, add_zero] at h3
      exact Finsupp.mem_support_iff.1 hu h3
    have h5 : ℓ (a + v) = 0 := by rw [e1, map_zero]
    rw [map_add] at h5
    rw [e2, map_zero] at huv
    omega
  · -- the two ends are `a + u` and `v`
    have e1 : a + u = 0 := by
      by_contra hk
      have h3 := h1 (a + u) hk
      have hz : coeff q ω P (a + u) = 0 := by
        by_contra hne
        have h4 := hmax (a + u) (Finsupp.mem_support_iff.2 hne)
        rw [map_add] at h4
        omega
      rw [hz, zero_add, add_sub_cancel_left] at h3
      exact Finsupp.mem_support_iff.1 hu (by simpa [hc] using h3)
    have e2 : v = 0 := by
      by_contra hk
      have h3 := h1 v hk
      have hz : coeff q ω P (v - a) = 0 := by
        by_contra hne
        have h4 := hmin (v - a) (Finsupp.mem_support_iff.2 hne)
        rw [map_sub] at h4
        omega
      rw [hz, mul_zero, mul_zero, add_zero] at h3
      exact Finsupp.mem_support_iff.1 hv h3
    have h5 : ℓ (a + u) = 0 := by rw [e1, map_zero]
    rw [map_add] at h5
    rw [e2, map_zero] at huv
    omega

/-- In a quantum torus over a domain, a product `(1 + c • e a) * P` is not invertible when
`c ≠ 0` and an additive functional does not vanish at `a`. -/
theorem one_add_smul_e_mul_ne_of_isUnit [IsDomain R] {c : R} (hc : c ≠ 0) {a : Λ} (ℓ : Λ →+ ℤ)
    (ha : ℓ a ≠ 0) (P : QuantumTorus R q ω) {U : QuantumTorus R q ω} (hU : IsUnit U) :
    (1 + c • e q ω a) * P ≠ U := by
  obtain ⟨u, rfl⟩ := hU
  intro h
  refine one_add_smul_e_mul_ne_one hc ℓ ha (P * ((u⁻¹ : (QuantumTorus R q ω)ˣ) :
    QuantumTorus R q ω)) ?_
  rw [← mul_assoc, h, Units.mul_inv]

namespace FractionField

variable [IsDomain R] [UniqueSums Λ]

/-- In the skew field of fractions of a quantum torus, a fraction `((1 + c • e a) * W)⁻¹ * U`
with `W ≠ 0` and `U` an invertible element of the quantum torus is not an element of the quantum
torus, when `c ≠ 0` and an additive functional does not vanish at `a`. -/
theorem inv_toFractionField_mul_notMem_range {c : R} (hc : c ≠ 0) {a : Λ} (ℓ : Λ →+ ℤ)
    (ha : ℓ a ≠ 0) {W U : QuantumTorus R q ω} (hW : W ≠ 0) (hU : IsUnit U) :
    (toFractionField q ω ((1 + c • e q ω a) * W))⁻¹ * toFractionField q ω U ∉
      (toFractionField q ω).range := by
  rintro ⟨P, hP⟩
  change toFractionField q ω P = _ at hP
  have ha0 : a ≠ 0 := fun h => ha (by rw [h, map_zero])
  have hD0 : toFractionField q ω ((1 + c • e q ω a) * W) ≠ 0 :=
    toFractionField_ne_zero (mul_ne_zero (one_add_smul_e_ne_zero c ha0) hW)
  have h := congrArg (fun z => toFractionField q ω ((1 + c • e q ω a) * W) * z) hP
  simp only [mul_inv_cancel_left₀ hD0] at h
  rw [← map_mul, mul_assoc] at h
  exact one_add_smul_e_mul_ne_of_isUnit hc ℓ ha (W * P) hU (toFractionField_injective h)

end FractionField

end QuantumTorus

end Skein

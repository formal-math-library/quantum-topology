/-
The antiinvolution of the polarization: values, and Lusztig's integral form.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.UqAntiInvolution
import Canon.Published3.QuantumGroup.PolarAdjoint
import Canon.QuantumGroup.IntegralForm

/-!
# The antiinvolution of the polarization

The values of the antiinvolution `φ` on the generators and on the divided powers of a quantum group.
It maps Lusztig's integral form to itself.
-/

noncomputable section

namespace Published3.PolarAdjoint

open _root_.QuantumGroup QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section Generic

variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

/-- The antiinvolution `ρ` is the map `Uq.rhoLinear`. -/
theorem antiInvolution_eq : Uq.antiInvolution k q R = Uq.rhoLinear R :=
  ((Uq.existsUnique_rho R).choose_spec.2 _ ⟨Uq.rhoLinear_one R, Uq.rhoLinear_mul R,
    Uq.rhoLinear_rhoLinear R, Uq.rhoLinear_E R, Uq.rhoLinear_F R, Uq.rhoLinear_K R⟩).symm

theorem polarAdjoint_apply (x : Uq k q R) :
    polarAdjoint k q R x = Uq.sigma k q R (Uq.rhoLinear R (Uq.sigma k q R x)) := by
  rw [polarAdjoint, antiInvolution_eq]
  rfl

theorem polarAdjoint_one : polarAdjoint k q R 1 = 1 := by
  rw [polarAdjoint_apply, Uq.sigma_one, Uq.rhoLinear_one, Uq.sigma_one]

theorem polarAdjoint_mul (x y : Uq k q R) :
    polarAdjoint k q R (x * y) = polarAdjoint k q R y * polarAdjoint k q R x := by
  simp only [polarAdjoint_apply, Uq.sigma_mul, Uq.rhoLinear_mul]

theorem polarAdjoint_polarAdjoint (x : Uq k q R) :
    polarAdjoint k q R (polarAdjoint k q R x) = x := by
  simp only [polarAdjoint_apply, Uq.sigma_sigma, Uq.rhoLinear_rhoLinear]

theorem polarAdjoint_E (i : I) : polarAdjoint k q R (Uq.E k q R i) =
    ((q ^ C.d i : kˣ) : k) • (Uq.F k q R i * Uq.K k q R (-R.root i)) := by
  rw [polarAdjoint_apply, Uq.sigma_E, Uq.rhoLinear_E, map_smul, Uq.sigma_mul, Uq.sigma_F,
    Uq.sigma_K]

theorem polarAdjoint_F (i : I) : polarAdjoint k q R (Uq.F k q R i) =
    ((q ^ C.d i : kˣ) : k) • (Uq.E k q R i * Uq.K k q R (R.root i)) := by
  rw [polarAdjoint_apply, Uq.sigma_F, Uq.rhoLinear_F, map_smul, Uq.sigma_mul, Uq.sigma_E,
    Uq.sigma_K, neg_neg]

theorem polarAdjoint_K (μ : Λ) : polarAdjoint k q R (Uq.K k q R μ) = Uq.K k q R μ := by
  rw [polarAdjoint_apply, Uq.sigma_K, Uq.rhoLinear_K, Uq.sigma_K, neg_neg]

theorem inv_mul_root (q : kˣ) (C : CartanDatum I) (i : I) :
    (((q ^ C.d i)⁻¹ : kˣ) : k) * ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) = ((q ^ C.d i : kˣ) : k) := by
  rw [← Units.val_mul]
  congr 1
  rw [two_mul, zpow_add, zpow_natCast, inv_mul_cancel_left]

/-- The value on `E_i`, with the factor of the torus in front. -/
theorem polarAdjoint_E' (i : I) : polarAdjoint k q R (Uq.E k q R i) =
    (((q ^ C.d i)⁻¹ : kˣ) : k) • (Uq.K k q R (-R.root i) * Uq.F k q R i) := by
  rw [polarAdjoint_E, Uq.K_mul_F, map_neg, neg_neg, Uq.pairing_root_self, smul_smul, inv_mul_root]

/-- The value on `F_i`, with the factor of the torus in front. -/
theorem polarAdjoint_F' (i : I) : polarAdjoint k q R (Uq.F k q R i) =
    (((q ^ C.d i)⁻¹ : kˣ) : k) • (Uq.K k q R (R.root i) * Uq.E k q R i) := by
  rw [polarAdjoint_F, Uq.K_mul_E, Uq.pairing_root_self, smul_smul, inv_mul_root]

theorem polarAdjoint_dividedPower (v : kˣ) (x : Uq k q R) (n : ℕ) :
    polarAdjoint k q R (dividedPowerB v x n) = dividedPowerB v (polarAdjoint k q R x) n := by
  have hpow : ∀ m : ℕ, polarAdjoint k q R (x ^ m) = polarAdjoint k q R x ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, polarAdjoint_one]
    | succ m ih => rw [pow_succ, pow_succ', polarAdjoint_mul, ih]
  rw [dividedPowerB, dividedPowerB, map_smul, hpow]

/-- The divided powers of a multiple `v • (x * y)` when `y x = v² x y`. -/
theorem dividedPower_smul_mul {A : Type*} [Ring A] [Algebra k A] (v : kˣ) {x y : A}
    (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    dividedPowerB v ((v : k) • (x * y)) n = (v : k) ^ (n ^ 2) • (dividedPowerB v x n * y ^ n) := by
  have e : (v : k) ^ n * (v : k) ^ (n * (n - 1)) = (v : k) ^ (n ^ 2) := by
    rw [← pow_add]
    congr 1
    rcases n with _ | n
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring
  rw [dividedPowerB, dividedPowerB, smul_pow, mul_pow_of_qcomm v h, smul_mul_assoc, smul_smul,
    smul_smul, smul_smul, mul_assoc, e, mul_comm]

theorem root_mul (q : kˣ) (C : CartanDatum I) (i : I) :
    ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) = ((q ^ C.d i : kˣ) : k) ^ 2 := by
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, zpow_mul, zpow_natCast, zpow_ofNat, pow_mul]

/-- The value on the divided powers of `E_i`. -/
theorem polarAdjoint_dividedPower_E (i : I) (n : ℕ) :
    polarAdjoint k q R (dividedPowerB (q ^ C.d i) (Uq.E k q R i) n) =
      ((q ^ C.d i : kˣ) : k) ^ (n ^ 2) •
        (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n * Uq.K k q R (-R.root i) ^ n) := by
  rw [polarAdjoint_dividedPower, polarAdjoint_E, dividedPower_smul_mul]
  rw [Uq.K_mul_F, map_neg, neg_neg, Uq.pairing_root_self, root_mul]

/-- The value on the divided powers of `F_i`. -/
theorem polarAdjoint_dividedPower_F (i : I) (n : ℕ) :
    polarAdjoint k q R (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n) =
      ((q ^ C.d i : kˣ) : k) ^ (n ^ 2) •
        (dividedPowerB (q ^ C.d i) (Uq.E k q R i) n * Uq.K k q R (R.root i) ^ n) := by
  rw [polarAdjoint_dividedPower, polarAdjoint_F, dividedPower_smul_mul]
  rw [Uq.K_mul_E, Uq.pairing_root_self, root_mul]

end Generic

section Integral

variable (R : LatticeDatum C Λ)

/-- The antiinvolution maps Lusztig's integral form to itself. -/
theorem polarAdjoint_mem {x : Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hx : x ∈ Uq.lusztigForm ℤ ℚ R) :
    polarAdjoint (RatFunc ℚ) (genericParameter ℚ) R x ∈ Uq.lusztigForm ℤ ℚ R := by
  have hq (d n : ℕ) {y : Uq (RatFunc ℚ) (genericParameter ℚ) R} (hy : y ∈ Uq.lusztigForm ℤ ℚ R) :
      ((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n • y ∈ Uq.lusztigForm ℤ ℚ R := by
    have h : ((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n ∈ laurentSubalgebra ℤ ℚ := by
      rw [Units.val_pow_eq_pow_val]
      exact (laurentSubalgebra ℤ ℚ).pow_mem ((laurentSubalgebra ℤ ℚ).pow_mem
        (Algebra.subset_adjoin (Or.inl rfl)) _) _
    exact (Uq.lusztigForm ℤ ℚ R).smul_mem hy (⟨_, h⟩ : laurentSubalgebra ℤ ℚ)
  refine Algebra.adjoin_induction (p := fun x _ =>
    polarAdjoint (RatFunc ℚ) (genericParameter ℚ) R x ∈ Uq.lusztigForm ℤ ℚ R) ?_ ?_ ?_ ?_ hx
  · rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · rw [polarAdjoint_dividedPower_E]
      exact hq _ _ (mul_mem (Uq.dividedPower_F_mem_lusztigForm i n)
        ((Uq.lusztigForm ℤ ℚ R).pow_mem (Uq.K_mem_lusztigForm _) n))
    · rw [polarAdjoint_dividedPower_F]
      exact hq _ _ (mul_mem (Uq.dividedPower_E_mem_lusztigForm i n)
        ((Uq.lusztigForm ℤ ℚ R).pow_mem (Uq.K_mem_lusztigForm _) n))
    · rw [polarAdjoint_K]
      exact Uq.K_mem_lusztigForm μ
  · intro a
    change polarAdjoint _ _ R
      (algebraMap (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) R) (a : RatFunc ℚ)) ∈ _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, polarAdjoint_one]
    exact (Uq.lusztigForm ℤ ℚ R).smul_mem (one_mem _) a
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [polarAdjoint_mul]
    exact mul_mem hy hx

end Integral

end Published3.PolarAdjoint

end

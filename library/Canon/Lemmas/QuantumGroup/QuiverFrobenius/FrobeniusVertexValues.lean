/-
Powers of the coefficients of the vector representation of GL_n at divided powers.
-/
import Canon.Lemmas.QuantumGroup.MatrixUnitRelations
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusSteps
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVector

/-!
# The `ℓ`-th powers of the coefficients of the vector representation

At `q` with `q ^ ℓ = 1` and `ℓ` odd, the entrywise `ℓ`-th powers of the coefficients of the vector
representation and of its dual take, at `K_ν E_p^(d)` and at `F_p^(d) K_ν`, the value `1` in
degree `0` and plus or minus an elementary matrix in degree `ℓ`.

* `QuantumGroup.QuiverFrobenius.isDividedPowerFamily_E`, `isDividedPowerFamily_F`: the families.
* `QuantumGroup.QuiverFrobenius.hasStepValues_vector_E`, `hasStepValues_dual_E`,
  `hasStepValues_vector_F`, `hasStepValues_dual_F`: the values.
-/

noncomputable section

open Matrix WithConv Coalgebra
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

section Powers

variable {k : Type*} [Field k] {H : Type*} [Ring H] [Bialgebra k H] {A : Type*} [Ring A]
  [Algebra k A] {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*} {ℓ : ℕ} {h : ι → ℕ → H}
  {u : ℕ → ℕ → k} {l r : ι → ℕ → ℕ → ι}

/-- The coproduct of a product with a grouplike element on the left. -/
theorem comul_grouplike_mul {κ : Type*} {g x : H} (hg : comul (R := k) g = g ⊗ₜ g) (S : Finset κ)
    (c : κ → k) (a b : κ → H) (hx : comul (R := k) x = ∑ s ∈ S, c s • (a s ⊗ₜ b s)) :
    comul (R := k) (g * x) = ∑ s ∈ S, (c s • (g * a s)) ⊗ₜ (g * b s) := by
  simp [Bialgebra.comul_mul, hg, hx, Finset.mul_sum, TensorProduct.smul_tmul']

/-- The coproduct of a product with a grouplike element on the right. -/
theorem comul_mul_grouplike {κ : Type*} {g x : H} (hg : comul (R := k) g = g ⊗ₜ g) (S : Finset κ)
    (c : κ → k) (a b : κ → H) (hx : comul (R := k) x = ∑ s ∈ S, c s • (a s ⊗ₜ b s)) :
    comul (R := k) (x * g) = ∑ s ∈ S, (c s • (a s * g)) ⊗ₜ (b s * g) := by
  simp [Bialgebra.comul_mul, hg, hx, Finset.sum_mul, TensorProduct.smul_tmul']

omit [Fintype m] in
/-- The identity matrix has the step values of the zero step. -/
theorem hasStepValues_one (hh : IsDividedPowerFamily ℓ h u l r) :
    HasStepValues ℓ h (0 : Matrix m m k) (1 : Matrix m m (WithConv (H →ₗ[k] A))) := by
  intro ν d i j
  rcases eq_or_ne i j with rfl | hij
  · by_cases hd : d = 0 <;> simp [hd, hh.counit_eq]
  · by_cases hd : d = 0 <;> simp [hd, hij]

/-- The powers of the entries of a representation that is diagonal in degree `0`, elementary in
degree `1` and `0` above. -/
theorem formHom_entry_pow_apply (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0)
    (ρ : H →ₐ[k] Matrix m m k) {a b : m} (hab : a ≠ b) (χ : ι → m → k) (c : ι → k) (z : k)
    (hρ : ∀ ν d, ρ (h ν d) =
      if d = 0 then diagonal (χ ν) else if d = 1 then single a b (c ν) else 0)
    (hχ : ∀ ν i, χ ν i ^ ℓ = 1)
    (hc : ∀ ν e, u 1 e * (c (l ν 1 e) * c (r ν 1 e) ^ e) = c ν ^ (e + 1))
    (hz : ∀ ν, c ν ^ ℓ = z) (x y : m) (ν : ι) (d : ℕ) :
    ((formHom ((entryLinearMap k k x y).comp ρ.toLinearMap) :
        WithConv (H →ₗ[k] A)) ^ ℓ).ofConv (h ν d) =
      ((if d = 0 then (1 : Matrix m m k) else 0) + if d = ℓ then single a b z else 0) x y •
        (1 : A) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [hh.formHom_pow_apply _ (fun ν => χ ν x) 0 (fun ν d => ?_)
      (fun ν e => by simp [hh.coeff_eq_one 0 0 (.inl (dvd_zero ℓ)), hh.left_zero, hh.right_zero,
        pow_succ'])]
    · have hs : single a b z x x = 0 := by
        rw [single_apply, if_neg fun e => hab (e.1.trans e.2.symm)]
      rcases eq_or_ne d 0 with rfl | hd
      · simp [hχ, Ne.symm hℓ]
      · by_cases hd' : d = ℓ <;> simp [hd, hd', hs, hℓ]
    · have hs : single a b (c ν) x x = 0 := by
        rw [single_apply, if_neg fun e => hab (e.1.trans e.2.symm)]
      by_cases hd : d = 0
      · simp [hρ, hd]
      · by_cases hd1 : d = 1 <;> simp [hρ, hd, hd1, hs]
  · rw [hh.formHom_pow_apply _ (fun ν => single a b (c ν) x y) 1 (fun ν d => ?_) (fun ν e => ?_)]
    · rw [mul_one]
      by_cases hxy' : a = x ∧ b = y
      · by_cases hd : d = ℓ <;> by_cases hd0 : d = 0 <;> simp_all
      · by_cases hd : d = ℓ <;> by_cases hd0 : d = 0 <;> simp_all
    · by_cases hd : d = 0
      · simp [hρ, hd, hxy]
      · by_cases hd1 : d = 1 <;> simp [hρ, hd, hd1]
    · by_cases hxy' : a = x ∧ b = y
      · simp [hxy', hc]
      · simp [hxy']

/-- The powers of the row coefficients. -/
theorem hasStepValues_rowCoeff_pow (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0)
    (ρ : H →ₐ[k] Matrix m m k) {a b : m} (hab : a ≠ b) (χ : ι → m → k) (c : ι → k) (z : k)
    (hρ : ∀ ν d, ρ (h ν d) =
      if d = 0 then diagonal (χ ν) else if d = 1 then single a b (c ν) else 0)
    (hχ : ∀ ν i, χ ν i ^ ℓ = 1)
    (hc : ∀ ν e, u 1 e * (c (l ν 1 e) * c (r ν 1 e) ^ e) = c ν ^ (e + 1))
    (hz : ∀ ν, c ν ^ ℓ = z) :
    HasStepValues ℓ h (single b a z) ((rowCoeff A ρ).map (· ^ ℓ)) := by
  intro ν d i j
  rw [Matrix.map_apply, rowCoeff_apply,
    formHom_entry_pow_apply hh hℓ ρ hab χ c z hρ hχ hc hz j i ν d]
  congr 1
  split_ifs <;> simp [single_apply, Matrix.one_apply, eq_comm, and_comm]

omit [Fintype m] in
theorem single_neg_one (a b : m) : single a b (-1 : k) = -single a b 1 := by
  ext i j
  simp only [single_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- The powers of the column coefficients. -/
theorem hasStepValues_colCoeff_pow (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0)
    (ρ : H →ₐ[k] Matrix m m k) {a b : m} (hab : a ≠ b) (χ : ι → m → k) (c : ι → k) (z : k)
    (hρ : ∀ ν d, ρ (h ν d) =
      if d = 0 then diagonal (χ ν) else if d = 1 then single a b (c ν) else 0)
    (hχ : ∀ ν i, χ ν i ^ ℓ = 1)
    (hc : ∀ ν e, u 1 e * (c (l ν 1 e) * c (r ν 1 e) ^ e) = c ν ^ (e + 1))
    (hz : ∀ ν, c ν ^ ℓ = z) :
    HasStepValues ℓ h (single a b z) ((colCoeff A ρ).map (· ^ ℓ)) := by
  intro ν d i j
  rw [Matrix.map_apply, colCoeff_apply]
  exact formHom_entry_pow_apply hh hℓ ρ hab χ c z hρ hχ hc hz i j ν d

end Powers

section Families

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {B : Type*} [CommRing B] {ζ : Bˣ}

theorem K_pow (μ : Λ) (s : ℕ) :
    RestrictedUq.K R B ζ μ ^ s = RestrictedUq.K R B ζ (s • μ) := by
  induction s with
  | zero => rw [pow_zero, zero_smul, RestrictedUq.K_zero]
  | succ s ih => rw [pow_succ, ih, RestrictedUq.K_mul_K, succ_nsmul]

variable {n : ℕ} {q : ℂˣ} {ℓ : ℕ}



/-- `K_ν E_p^(d)` is a divided power family. -/
theorem isDividedPowerFamily_E (hq : q ^ ℓ = 1) (p : Fin (n - 1)) :
    IsDividedPowerFamily ℓ (fun ν d => RestrictedUq.K (ReductiveDatum.gl n).latticeDatum ℂ q ν *
      RestrictedUq.E (ReductiveDatum.gl n).latticeDatum ℂ q p d)
      (fun s t => ((q⁻¹ : ℂˣ) : ℂ) ^ (s * t)) (fun ν _ _ => ν)
      (fun ν s _ => ν + s • (ReductiveDatum.gl n).latticeDatum.root p) where
  comul_eq ν d := by
    rw [comul_grouplike_mul (RestrictedUq.comul_K _ ℂ q ν) _ _ _ _
        (RestrictedUq.comul_E _ ℂ q p d),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, K_pow, RestrictedUq.K_mul_K]
    simp [cartan_d_gl]
  counit_eq ν d := by simp [Bialgebra.counit_mul, RestrictedUq.counit_E]
  coeff_eq_one s t hst := by
    have h : ((q⁻¹ : ℂˣ) : ℂ) ^ ℓ = 1 := by rw [← Units.val_pow_eq_pow_val, inv_pow, hq]; simp
    obtain ⟨e, he⟩ : ℓ ∣ s * t := hst.elim (fun h => h.mul_right t) (fun h => h.mul_left s)
    rw [he, pow_mul, h, one_pow]
  left_zero _ _ := rfl
  right_zero ν _ := by simp

/-- `F_p^(d) K_ν` is a divided power family. -/
theorem isDividedPowerFamily_F (hq : q ^ ℓ = 1) (p : Fin (n - 1)) :
    IsDividedPowerFamily ℓ (fun ν d => RestrictedUq.F (ReductiveDatum.gl n).latticeDatum ℂ q p d *
      RestrictedUq.K (ReductiveDatum.gl n).latticeDatum ℂ q ν)
      (fun s t => (q : ℂ) ^ (s * t))
      (fun ν _ t => t • -(ReductiveDatum.gl n).latticeDatum.root p + ν) (fun ν _ _ => ν) where
  comul_eq ν d := by
    rw [comul_mul_grouplike (RestrictedUq.comul_K _ ℂ q ν) _ _ _ _
        (RestrictedUq.comul_F _ ℂ q p d),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, K_pow, RestrictedUq.K_mul_K]
    simp [cartan_d_gl]
  counit_eq ν d := by simp [Bialgebra.counit_mul, RestrictedUq.counit_F]
  coeff_eq_one s t hst := by
    have h : (q : ℂ) ^ ℓ = 1 := by rw [← Units.val_pow_eq_pow_val, hq]; rfl
    obtain ⟨e, he⟩ : ℓ ∣ s * t := hst.elim (fun h => h.mul_right t) (fun h => h.mul_left s)
    rw [he, pow_mul, h, one_pow]
  left_zero ν _ := by simp
  right_zero _ _ := rfl

theorem zpow_pow_eq_one (hq : q ^ ℓ = 1) (e : ℤ) : ((q ^ e : ℂˣ) : ℂ) ^ ℓ = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    hq, one_zpow, Units.val_one]

theorem unit_mul_zpow_E (e : ℤ) (z : ℂ) (j : ℕ) :
    ((q⁻¹ : ℂˣ) : ℂ) ^ j * (z * ((q ^ e : ℂˣ) : ℂ) * (z * ((q ^ (e + 1) : ℂˣ) : ℂ)) ^ j) =
      (z * ((q ^ e : ℂˣ) : ℂ)) ^ (j + 1) := by
  rw [zpow_add_one, Units.val_mul, ← mul_assoc z, mul_pow (z * _) (q : ℂ), pow_succ',
    Units.val_inv_eq_inv_val, inv_pow]
  field_simp [Units.ne_zero]

theorem unit_mul_zpow_F (e : ℤ) (z : ℂ) (j : ℕ) :
    (q : ℂ) ^ j * (z * ((q ^ (e - j) : ℂˣ) : ℂ) * (z * ((q ^ e : ℂˣ) : ℂ)) ^ j) =
      (z * ((q ^ e : ℂˣ) : ℂ)) ^ (j + 1) := by
  rw [zpow_sub, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    pow_succ']
  field_simp [Units.ne_zero]

variable {A : Type*} [Ring A] [Algebra ℂ A] (p : Fin (n - 1))

theorem root_gl_low : (ReductiveDatum.gl n).latticeDatum.root p (Pi.single (lowIdx p) 1) = 1 := by
  rw [latticeDatum_gl_root, coroot_single]
  simp

theorem root_gl_high :
    (ReductiveDatum.gl n).latticeDatum.root p (Pi.single (highIdx p) 1) = -1 := by
  rw [latticeDatum_gl_root, coroot_single]
  simp

/-- The powers of the row coefficients of the vector representation at `K_ν E_p^(d)`. -/
theorem hasStepValues_vector_E (hℓ : ℓ ≠ 0) (hq : q ^ ℓ = 1) :
    HasStepValues ℓ (fun ν d => RestrictedUq.K (ReductiveDatum.gl n).latticeDatum ℂ q ν *
      RestrictedUq.E (ReductiveDatum.gl n).latticeDatum ℂ q p d)
      (single (highIdx p) (lowIdx p) (1 : ℂ)) ((rowCoeff A (vectorRep n q)).map (· ^ ℓ)) := by
  refine hasStepValues_rowCoeff_pow (isDividedPowerFamily_E hq p) hℓ _ (lowIdx_ne_highIdx p)
    (fun ν i => ((q ^ ν (Pi.single i 1) : ℂˣ) : ℂ))
    (fun ν => ((q ^ ν (Pi.single (lowIdx p) 1) : ℂˣ) : ℂ)) 1 (fun ν d => ?_)
    (fun ν i => zpow_pow_eq_one hq _) (fun ν j => ?_) (fun ν => zpow_pow_eq_one hq _)
  · rw [map_mul, vectorRep_K, vectorRep_E]
    match d with
    | 0 => simp [eMat, kMat]
    | 1 => simp [eMat, kMat, diagonal_mul_single_eq]
    | d + 2 => simp [eMat]
  · simp only [AddMonoidHom.add_apply, one_smul, root_gl_low, one_mul]
    simpa only [one_mul] using unit_mul_zpow_E (q := q) (ν (Pi.single (lowIdx p) 1)) 1 j

/-- The powers of the column coefficients of the dual at `K_ν E_p^(d)`. -/
theorem hasStepValues_dual_E (hℓ : Odd ℓ) (hq : q ^ ℓ = 1) :
    HasStepValues ℓ (fun ν d => RestrictedUq.K (ReductiveDatum.gl n).latticeDatum ℂ q ν *
      RestrictedUq.E (ReductiveDatum.gl n).latticeDatum ℂ q p d)
      (-single (highIdx p) (lowIdx p) (1 : ℂ)) ((colCoeff A (dualVectorRep n q)).map (· ^ ℓ)) := by
  rw [← single_neg_one]
  refine hasStepValues_colCoeff_pow (isDividedPowerFamily_E hq p) hℓ.pos.ne' _
    (highIdx_ne_lowIdx p) (fun ν i => ((q ^ (-ν (Pi.single i 1)) : ℂˣ) : ℂ))
    (fun ν => -((q⁻¹ : ℂˣ) : ℂ) * ((q ^ (-ν (Pi.single (highIdx p) 1)) : ℂˣ) : ℂ)) (-1)
    (fun ν d => ?_) (fun ν i => zpow_pow_eq_one hq _) (fun ν j => ?_) (fun ν => ?_)
  · rw [map_mul, dualVectorRep_K, dualVectorRep_E]
    match d with
    | 0 => simp [kMat]
    | 1 => simp [kMat, diagonal_mul_single_eq, mul_comm]
    | d + 2 => simp
  · simp only [AddMonoidHom.add_apply, one_smul, root_gl_high, one_mul, neg_add, neg_neg]
    exact unit_mul_zpow_E (q := q) (-ν (Pi.single (highIdx p) 1)) (-((q⁻¹ : ℂˣ) : ℂ)) j
  · rw [mul_pow, hℓ.neg_pow, zpow_pow_eq_one hq, mul_one, ← zpow_neg_one, zpow_pow_eq_one hq]

/-- The powers of the row coefficients of the vector representation at `F_p^(d) K_ν`. -/
theorem hasStepValues_vector_F (hℓ : ℓ ≠ 0) (hq : q ^ ℓ = 1) :
    HasStepValues ℓ (fun ν d => RestrictedUq.F (ReductiveDatum.gl n).latticeDatum ℂ q p d *
      RestrictedUq.K (ReductiveDatum.gl n).latticeDatum ℂ q ν)
      (single (lowIdx p) (highIdx p) (1 : ℂ)) ((rowCoeff A (vectorRep n q)).map (· ^ ℓ)) := by
  refine hasStepValues_rowCoeff_pow (isDividedPowerFamily_F hq p) hℓ _ (highIdx_ne_lowIdx p)
    (fun ν i => ((q ^ ν (Pi.single i 1) : ℂˣ) : ℂ))
    (fun ν => ((q ^ ν (Pi.single (lowIdx p) 1) : ℂˣ) : ℂ)) 1 (fun ν d => ?_)
    (fun ν i => zpow_pow_eq_one hq _) (fun ν j => ?_) (fun ν => zpow_pow_eq_one hq _)
  · rw [map_mul, vectorRep_K, vectorRep_F]
    match d with
    | 0 => simp [fMat, kMat]
    | 1 => simp [fMat, kMat, single_mul_diagonal_eq]
    | d + 2 => simp [fMat]
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.neg_apply,
      root_gl_low, one_mul, nsmul_eq_mul, mul_neg, mul_one, ← sub_eq_neg_add]
    simpa only [one_mul] using unit_mul_zpow_F (q := q) (ν (Pi.single (lowIdx p) 1)) 1 j

/-- The powers of the column coefficients of the dual at `F_p^(d) K_ν`. -/
theorem hasStepValues_dual_F (hℓ : Odd ℓ) (hq : q ^ ℓ = 1) :
    HasStepValues ℓ (fun ν d => RestrictedUq.F (ReductiveDatum.gl n).latticeDatum ℂ q p d *
      RestrictedUq.K (ReductiveDatum.gl n).latticeDatum ℂ q ν)
      (-single (lowIdx p) (highIdx p) (1 : ℂ)) ((colCoeff A (dualVectorRep n q)).map (· ^ ℓ)) := by
  rw [← single_neg_one]
  refine hasStepValues_colCoeff_pow (isDividedPowerFamily_F hq p) hℓ.pos.ne' _
    (lowIdx_ne_highIdx p) (fun ν i => ((q ^ (-ν (Pi.single i 1)) : ℂˣ) : ℂ))
    (fun ν => -(q : ℂ) * ((q ^ (-ν (Pi.single (highIdx p) 1)) : ℂˣ) : ℂ)) (-1)
    (fun ν d => ?_) (fun ν i => zpow_pow_eq_one hq _) (fun ν j => ?_) (fun ν => ?_)
  · rw [map_mul, dualVectorRep_K, dualVectorRep_F]
    match d with
    | 0 => simp [kMat]
    | 1 => simp [kMat, single_mul_diagonal_eq]
    | d + 2 => simp
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.neg_apply,
      root_gl_high, one_mul, nsmul_eq_mul, neg_neg, mul_one, neg_add_rev, ← sub_eq_add_neg]
    exact unit_mul_zpow_F (q := q) (-ν (Pi.single (highIdx p) 1)) (-(q : ℂ)) j
  · rw [mul_pow, hℓ.neg_pow, zpow_pow_eq_one hq, mul_one, ← Units.val_pow_eq_pow_val, hq,
      Units.val_one]

end Families

end QuantumGroup.QuiverFrobenius

end

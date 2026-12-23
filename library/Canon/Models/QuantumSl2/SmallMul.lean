import Canon.Models.QuantumSl2.SmallPBW

noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- `E (K^n x) = q^{-2n} K^n (E x)` in `U q`. -/
theorem E_mul_K_pow_assoc (n : ℕ) (x : U q) :
    gen .E * (gen .K ^ n * x) = qm q ^ n • (gen .K ^ n * (gen .E * x)) := by
  rw [← mul_assoc, E_mul_K_pow, smul_mul_assoc, mul_assoc]

/-- `K^n (F x) = q^{-2n} F (K^n x)` in `U q`. -/
theorem K_pow_mul_F_assoc (n : ℕ) (x : U q) :
    gen .K ^ n * (gen .F * x) = qm q ^ n • (gen .F * (gen .K ^ n * x)) := by
  rw [← mul_assoc, ← pow_one (gen .F : U q), K_pow_mul_F_pow, mul_one, smul_mul_assoc, mul_assoc]

/-- `K^n K⁻¹ = K⁻¹ K^n` in `U q`. -/
theorem K_pow_mul_Kinv (n : ℕ) : (gen .K ^ n * gen .Kinv : U q) = gen .Kinv * gen .K ^ n :=
  (commute_Kinv ((Commute.refl _).pow_left n)).eq

/-- `E (K^n E^c) = q^{-2n} K^n E^c E` in `U q`. -/
theorem E_mul_mono_zero (n c : ℕ) :
    (gen .E * (gen .K ^ n * gen .E ^ c) : U q) = qm q ^ n • (gen .K ^ n * gen .E ^ c * gen .E) := by
  rw [E_mul_K_pow_assoc, ← pow_succ', pow_succ, mul_assoc]

/-- `E F^{a+1} K^n E^c` in the PBW form, by the commutator `[E, F^{a+1}]`. -/
theorem E_mul_mono_succ (hq : (q : k) ^ 2 ≠ 1) (a n c : ℕ) :
    (gen .E * (gen .F ^ (a + 1) * gen .K ^ n * gen .E ^ c) : U q) =
      qm q ^ n • (gen .F ^ (a + 1) * gen .K ^ n * gen .E ^ c * gen .E) +
      qc q • ((∑ i ∈ Finset.range (a + 1), qm q ^ i) •
          (gen .F ^ a * gen .K ^ (n + 1) * gen .E ^ c) -
        (∑ i ∈ Finset.range (a + 1), qp q ^ i) •
          (gen .F ^ a * (gen .Kinv * gen .K ^ n) * gen .E ^ c)) := by
  rw [pow_succ' (gen .K) n, ← mul_assoc, ← mul_assoc, E_mul_F_pow_succ hq]
  simp only [add_mul, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_assoc]
  rw [E_mul_K_pow_assoc, ← pow_mul_comm' (gen .E) c]
  simp only [mul_smul_comm]

/-- `(F^a K^n) F = q^{-2n} F (F^a K^n)` in `U q`. -/
theorem mono_mul_F_zero (a n : ℕ) :
    (gen .F ^ a * gen .K ^ n * gen .F : U q) = qm q ^ n • (gen .F * (gen .F ^ a * gen .K ^ n)) := by
  rw [mul_assoc, ← mul_one (gen .F : U q), K_pow_mul_F_assoc, mul_one, mul_smul_comm, ← mul_assoc,
    ← mul_assoc, pow_mul_comm']
  simp only [mul_one, mul_assoc]

/-- `F^a K^n E^{c+1} F` in the PBW form, by the commutator `[E^{c+1}, F]`. -/
theorem mono_succ_mul_F (hq : (q : k) ^ 2 ≠ 1) (a n c : ℕ) :
    (gen .F ^ a * gen .K ^ n * gen .E ^ (c + 1) * gen .F : U q) =
      qm q ^ n • (gen .F * (gen .F ^ a * gen .K ^ n * gen .E ^ (c + 1))) +
      qc q • ((∑ i ∈ Finset.range (c + 1), qm q ^ i) •
          (gen .F ^ a * gen .K ^ (n + 1) * gen .E ^ c) -
        (∑ i ∈ Finset.range (c + 1), qp q ^ i) •
          (gen .F ^ a * (gen .Kinv * gen .K ^ n) * gen .E ^ c)) := by
  rw [mul_assoc _ (gen .E ^ (c + 1)), E_pow_succ_mul_F hq, pow_succ (gen .K) n,
    ← K_pow_mul_Kinv]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_assoc]
  rw [K_pow_mul_F_assoc, mul_smul_comm, ← mul_assoc (gen .F ^ a) (gen .F), pow_mul_comm']
  simp only [mul_assoc]

/-- In `u_q`, `K⁻¹ K^n = K^{n - 1}`, exponent in `ℤ/ℓ`. -/
theorem toSmall_Kinv_mul_K_pow [IsSmallRoot q ℓ] (n : ℕ) :
    toSmall q ℓ (gen .Kinv * gen .K ^ n : U q) =
      toSmall q ℓ (gen .K ^ ((n : ZMod ℓ) - 1).val) := by
  have h := SmallBasis.toSmall_Kunit_zpow (q := q) (ℓ := ℓ) (-1 + n)
  rw [zpow_add, zpow_neg_one, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    SmallBasis.Kunit_val] at h
  rw [show (gen .Kinv : U q) = ((Kunit⁻¹ : (U q)ˣ) : U q) from rfl, h,
    show (((-1 + n : ℤ)) : ZMod ℓ) = (n : ZMod ℓ) - 1 by push_cast; ring]

/-- In `u_q(sl₂)`, `F^a K⁻¹ K^b E^c` is `F^a K^{b-1} E^c`. -/
theorem toSmall_mono_Kinv [IsSmallRoot q ℓ] (a c : ℕ) (b : ZMod ℓ) :
    toSmall q ℓ (gen .F ^ a * (gen .Kinv * gen .K ^ b.val) * gen .E ^ c : U q) =
      toSmall q ℓ (gen .F ^ a * gen .K ^ (b - 1).val * gen .E ^ c) := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rw [map_mul, map_mul, toSmall_Kinv_mul_K_pow, ZMod.natCast_zmod_val, ← map_mul, ← map_mul]

/-- In `u_q(sl₂)`, `F^a K^{b+1} E^c` has its `K`-exponent read mod `ℓ`. -/
theorem toSmall_mono_K_succ [IsSmallRoot q ℓ] (a c : ℕ) (b : ZMod ℓ) :
    toSmall q ℓ (gen .F ^ a * gen .K ^ (b.val + 1) * gen .E ^ c : U q) =
      toSmall q ℓ (gen .F ^ a * gen .K ^ (b + 1).val * gen .E ^ c) := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  exact toSmall_mono_natCast _ _ _ _ (by simp)

/-- `E · K^b E^c = q^{-2b} K^b E^c · E` in `u_q`. -/
theorem E_mul_smallPbw_zero [IsSmallRoot q ℓ] (b : ZMod ℓ) (c : Fin ℓ) :
    toSmall q ℓ (gen .E) * smallPbw q ℓ (⟨0, IsSmallRoot.pos q⟩, b, c) =
      qm q ^ b.val • (smallPbw q ℓ (⟨0, IsSmallRoot.pos q⟩, b, c) * toSmall q ℓ (gen .E)) := by
  dsimp only [smallPbw]
  rw [← map_mul, ← map_mul, ← map_smul, pow_zero, one_mul, E_mul_mono_zero]

/-- `E · F^{a+1} K^b E^c = q^{-2b} F^{a+1} K^b E^c · E +
(q - q⁻¹)⁻¹ ([a+1]_+ F^a K^{b+1} E^c - [a+1]_- F^a K^{b-1} E^c)` in `u_q`. -/
theorem E_mul_smallPbw_succ [IsSmallRoot q ℓ] (hq : (q : k) ^ 2 ≠ 1) (a : ℕ) (ha : a + 1 < ℓ)
    (b : ZMod ℓ) (c : Fin ℓ) :
    toSmall q ℓ (gen .E) * smallPbw q ℓ (⟨a + 1, ha⟩, b, c) =
      qm q ^ b.val • (smallPbw q ℓ (⟨a + 1, ha⟩, b, c) * toSmall q ℓ (gen .E)) +
      qc q • ((∑ i ∈ Finset.range (a + 1), qm q ^ i) • smallPbw q ℓ (⟨a, by omega⟩, b + 1, c) -
        (∑ i ∈ Finset.range (a + 1), qp q ^ i) • smallPbw q ℓ (⟨a, by omega⟩, b - 1, c)) := by
  dsimp only [smallPbw]
  rw [← map_mul, ← map_mul, E_mul_mono_succ hq, map_add, map_smul, map_smul, map_sub, map_smul,
    map_smul, toSmall_mono_K_succ, toSmall_mono_Kinv]

/-- `F^a K^b · F = q^{-2b} F · F^a K^b` in `u_q`. -/
theorem smallPbw_mul_F_zero [IsSmallRoot q ℓ] (a : Fin ℓ) (b : ZMod ℓ) :
    smallPbw q ℓ (a, b, ⟨0, IsSmallRoot.pos q⟩) * toSmall q ℓ (gen .F) =
      qm q ^ b.val • (toSmall q ℓ (gen .F) * smallPbw q ℓ (a, b, ⟨0, IsSmallRoot.pos q⟩)) := by
  dsimp only [smallPbw]
  rw [← map_mul, ← map_mul, ← map_smul, pow_zero, mul_one, mono_mul_F_zero]

/-- `F^a K^b E^{c+1} · F = q^{-2b} F · F^a K^b E^{c+1} +
(q - q⁻¹)⁻¹ ([c+1]_+ F^a K^{b+1} E^c - [c+1]_- F^a K^{b-1} E^c)` in `u_q`. -/
theorem smallPbw_mul_F_succ [IsSmallRoot q ℓ] (hq : (q : k) ^ 2 ≠ 1) (a : Fin ℓ) (b : ZMod ℓ)
    (c : ℕ) (hc : c + 1 < ℓ) :
    smallPbw q ℓ (a, b, ⟨c + 1, hc⟩) * toSmall q ℓ (gen .F) =
      qm q ^ b.val • (toSmall q ℓ (gen .F) * smallPbw q ℓ (a, b, ⟨c + 1, hc⟩)) +
      qc q • ((∑ i ∈ Finset.range (c + 1), qm q ^ i) • smallPbw q ℓ (a, b + 1, ⟨c, by omega⟩) -
        (∑ i ∈ Finset.range (c + 1), qp q ^ i) • smallPbw q ℓ (a, b - 1, ⟨c, by omega⟩)) := by
  dsimp only [smallPbw]
  rw [← map_mul, ← map_mul, mono_succ_mul_F hq, map_add, map_smul, map_smul, map_sub, map_smul,
    map_smul, toSmall_mono_K_succ, toSmall_mono_Kinv]

end UqSl2

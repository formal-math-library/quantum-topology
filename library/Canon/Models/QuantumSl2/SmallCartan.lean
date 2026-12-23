import Canon.Models.QuantumSl2.SmallMul

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

variable (q ℓ) in
/-- The idempotent `P_j = (1/ℓ) ∑_{i<ℓ} q^{-2ij} K^i` of `u_q(sl₂)`: the projection onto the
eigenvalue `q^{2j}` of `K`. -/
def kProj (j : ℕ) : SmallU q ℓ :=
  (ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, qm q ^ (i * j) • toSmall q ℓ (gen .K) ^ i

variable (q ℓ) in
/-- The Cartan factor `R_K = ∑_{j<ℓ} P_j ⊗ K^j = (1/ℓ) ∑_{i,j<ℓ} q^{-2ij} K^i ⊗ K^j` of the
R-matrix of `u_q(sl₂)`. -/
def cartanR : SmallU q ℓ ⊗[k] SmallU q ℓ :=
  ∑ j ∈ Finset.range ℓ, kProj q ℓ j ⊗ₜ (toSmall q ℓ (gen .K) ^ j)

variable (q ℓ) in
/-- The inverse `∑_{j<ℓ} P_j ⊗ K^{-j}` of the Cartan factor `R_K`. -/
def cartanRInv : SmallU q ℓ ⊗[k] SmallU q ℓ :=
  ∑ j ∈ Finset.range ℓ, kProj q ℓ j ⊗ₜ (toSmall q ℓ (gen .Kinv) ^ j)

namespace SmallR

/-- A sum over `range ℓ` is invariant under the shift `i ↦ i + 1` when `f ℓ = f 0`. -/
theorem sum_range_succ_of_periodic {M : Type*} [AddCommGroup M] (f : ℕ → M) (h : f ℓ = f 0) :
    ∑ i ∈ Finset.range ℓ, f (i + 1) = ∑ i ∈ Finset.range ℓ, f i := by
  have h1 := Finset.sum_range_succ f ℓ
  rw [Finset.sum_range_succ', h] at h1
  exact add_right_cancel h1

/-- `q² q⁻² = 1`. -/
theorem qp_mul_qm : qp q * qm q = 1 := q2_mul_qm2

/-- `q⁻² q² = 1`. -/
theorem qm_mul_qp : qm q * qp q = 1 := qm2_mul_q2

/-- `K K⁻¹ = 1` in `u_q(sl₂)`. -/
theorem K_mul_Kinv' : (toSmall q ℓ (gen .K) * toSmall q ℓ (gen .Kinv) : SmallU q ℓ) = 1 := by
  rw [← map_mul, K_mul_Kinv, map_one]

/-- `K⁻¹ K = 1` in `u_q(sl₂)`. -/
theorem Kinv_mul_K' : (toSmall q ℓ (gen .Kinv) * toSmall q ℓ (gen .K) : SmallU q ℓ) = 1 := by
  rw [← map_mul, Kinv_mul_K, map_one]

/-- `K` commutes with every polynomial in `K`. -/
theorem commute_K_sum (f : ℕ → k) (s : Finset ℕ) : Commute (toSmall q ℓ (gen .K))
    (∑ i ∈ s, f i • toSmall q ℓ (gen .K) ^ i) :=
  Commute.sum_right _ _ _ fun i _ => ((Commute.refl _).pow_right i).smul_right _

/-- `K⁻¹` commutes with every polynomial in `K`. -/
theorem commute_Kinv_sum (f : ℕ → k) (s : Finset ℕ) : Commute (toSmall q ℓ (gen .Kinv))
    (∑ i ∈ s, f i • toSmall q ℓ (gen .K) ^ i) := by
  have hc : Commute (toSmall q ℓ (gen .Kinv)) (toSmall q ℓ (gen .K) : SmallU q ℓ) := by
    show _ = _; rw [Kinv_mul_K', K_mul_Kinv']
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

/-- `K^ℓ = 1` in `u_q(sl₂)`. -/
theorem K_pow_ell : (toSmall q ℓ (gen .K) : SmallU q ℓ) ^ ℓ = 1 := by
  rw [← map_pow, Small.toSmall_K_pow]

variable [IsSmallRoot q ℓ]

/-- `q²` is a primitive `ℓ`-th root of unity. -/
theorem qp_isPrimitiveRoot : IsPrimitiveRoot (qp q) ℓ := by
  simp only [qp, q_sq_val]; exact SmallBasis.isPrimitiveRoot_sq q ℓ

/-- `q⁻²` is a primitive `ℓ`-th root of unity. -/
theorem qm_isPrimitiveRoot : IsPrimitiveRoot (qm q) ℓ := by
  rw [SmallBasis.qm_eq_inv]; exact qp_isPrimitiveRoot.inv

/-- `ℓ` is invertible in `k`, since `k` has a primitive `ℓ`-th root of unity. -/
theorem ell_ne_zero (q : kˣ) (ℓ : ℕ) [IsSmallRoot q ℓ] : (ℓ : k) ≠ 0 := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  exact (qp_isPrimitiveRoot (q := q) (ℓ := ℓ)).neZero'.out

/-- `K ∑_i q^{-2ij} K^i = q^{2j} ∑_i q^{-2ij} K^i`. -/
theorem K_mul_sum (j : ℕ) : toSmall q ℓ (gen .K) *
    ∑ i ∈ Finset.range ℓ, qm q ^ (i * j) • toSmall q ℓ (gen .K) ^ i =
      qp q ^ j • ∑ i ∈ Finset.range ℓ, qm q ^ (i * j) • toSmall q ℓ (gen .K) ^ i := by
  rw [Finset.mul_sum, Finset.smul_sum]
  have key := sum_range_succ_of_periodic (ℓ := ℓ)
    (fun i => (qp q ^ j * qm q ^ (i * j)) • toSmall q ℓ (gen .K) ^ i) (by
      simp only [K_pow_ell, pow_zero, zero_mul, pow_mul, SmallBasis.qm_pow_ell, one_pow])
  have h : qp q ^ j * qm q ^ j = 1 := by rw [← mul_pow, qp_mul_qm, one_pow]
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_succ']
    congr 1
    rw [add_mul, one_mul, pow_add]
    linear_combination (-(qm q ^ (i * j))) * h
  · exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm

/-- `K P_j = q^{2j} P_j`. -/
theorem K_mul_kProj (j : ℕ) :
    toSmall q ℓ (gen .K) * kProj q ℓ j = qp q ^ j • kProj q ℓ j := by
  rw [kProj, mul_smul_comm, K_mul_sum, smul_comm]

/-- `K⁻¹ P_j = q^{-2j} P_j`. -/
theorem Kinv_mul_kProj (j : ℕ) :
    toSmall q ℓ (gen .Kinv) * kProj q ℓ j = qm q ^ j • kProj q ℓ j := by
  have h : qp q ^ j • (toSmall q ℓ (gen .Kinv) * kProj q ℓ j) = kProj q ℓ j := by
    rw [← mul_smul_comm, ← K_mul_kProj, ← mul_assoc, Kinv_mul_K', one_mul]
  calc toSmall q ℓ (gen .Kinv) * kProj q ℓ j
      = (qm q ^ j * qp q ^ j) • (toSmall q ℓ (gen .Kinv) * kProj q ℓ j) := by
        rw [← mul_pow, qm_mul_qp, one_pow, one_smul]
    _ = qm q ^ j • kProj q ℓ j := by rw [← smul_smul, h]

omit [IsSmallRoot q ℓ] in
/-- `K` commutes with `P_j`. -/
theorem commute_K_kProj (j : ℕ) : Commute (toSmall q ℓ (gen .K)) (kProj q ℓ j) :=
  (commute_K_sum _ _).smul_right _

omit [IsSmallRoot q ℓ] in
/-- `K⁻¹` commutes with `P_j`. -/
theorem commute_Kinv_kProj (j : ℕ) : Commute (toSmall q ℓ (gen .Kinv)) (kProj q ℓ j) :=
  (commute_Kinv_sum _ _).smul_right _

/-- `K^i P_j = q^{2ij} P_j`. -/
theorem K_pow_mul_kProj (i j : ℕ) :
    toSmall q ℓ (gen .K) ^ i * kProj q ℓ j = (qp q ^ j) ^ i • kProj q ℓ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' (toSmall q ℓ (gen .K)), mul_assoc, ih, mul_smul_comm, K_mul_kProj, smul_smul,
      pow_succ (qp q ^ j)]

/-- `∑_{i<ℓ} (q^{2j} q^{-2j'})^i` is `ℓ` if `j = j'` and `0` otherwise, for `j, j' < ℓ`. -/
theorem sum_geom (j j' : ℕ) (hj : j < ℓ) (hj' : j' < ℓ) :
    ∑ i ∈ Finset.range ℓ, (qp q ^ j * qm q ^ j') ^ i = if j = j' then (ℓ : k) else 0 := by
  have hx : (qp q ^ j * qm q ^ j') = qp q ^ ((j : ℤ) - j') := by
    rw [zpow_sub₀ (by simp), SmallBasis.qm_eq_inv, inv_pow, zpow_natCast, zpow_natCast,
      div_eq_mul_inv]
  split_ifs with h
  · subst h; rw [← mul_pow, qp_mul_qm]; simp
  · have hne : qp q ^ j * qm q ^ j' ≠ 1 := by
      rw [hx, ne_eq, (qp_isPrimitiveRoot (q := q) (ℓ := ℓ)).zpow_eq_one_iff_dvd]
      intro hd
      obtain ⟨c, hc⟩ := hd
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · have : (ℓ : ℤ) * c ≤ -ℓ := by nlinarith
        omega
      · subst hc0; omega
      · have : (ℓ : ℤ) ≤ ℓ * c := by nlinarith
        omega
    have hpow : (qp q ^ j * qm q ^ j') ^ ℓ = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm j', pow_mul, pow_mul,
        SmallBasis.qp_pow_ell, SmallBasis.qm_pow_ell, one_pow, one_pow, one_mul]
    have := geom_sum_mul (qp q ^ j * qm q ^ j') ℓ
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)

/-- The `P_j` (`j < ℓ`) are orthogonal idempotents. -/
theorem kProj_mul_kProj (j j' : ℕ) (hj : j < ℓ) (hj' : j' < ℓ) :
    kProj q ℓ j' * kProj q ℓ j = if j = j' then kProj q ℓ j else 0 := by
  conv_lhs => rw [kProj]
  simp only [smul_mul_assoc, Finset.sum_mul, K_pow_mul_kProj, smul_smul, ← Finset.sum_smul]
  have : ∀ i, qm q ^ (i * j') * (qp q ^ j) ^ i = (qp q ^ j * qm q ^ j') ^ i := by
    intro i; rw [mul_pow, mul_comm i j', pow_mul, mul_comm]
  simp only [this, sum_geom j j' hj hj']
  split_ifs
  · rw [inv_mul_cancel₀ (ell_ne_zero q ℓ), one_smul]
  · rw [mul_zero, zero_smul]

/-- `∑_{j<ℓ} P_j = 1`. -/
theorem sum_kProj : ∑ j ∈ Finset.range ℓ, kProj q ℓ j = 1 := by
  simp only [kProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ, qm q ^ (i * j) =
      if 0 = i then (ℓ : k) else 0 := by
    intro i hi
    rw [← sum_geom (q := q) 0 i (IsSmallRoot.pos q (ℓ := ℓ)) (Finset.mem_range.mp hi)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_zero, one_mul, pow_mul]
  rw [Finset.sum_congr rfl fun i hi => by rw [this i hi]]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_range,
    if_pos (IsSmallRoot.pos q (ℓ := ℓ)), pow_zero, smul_smul, inv_mul_cancel₀ (ell_ne_zero q ℓ),
    one_smul]

omit [IsSmallRoot q ℓ] in
/-- `K^j K^{-j} = 1` in `u_q(sl₂)`. -/
theorem K_pow_mul_Kinv_pow (j : ℕ) :
    (toSmall q ℓ (gen .K) ^ j * toSmall q ℓ (gen .Kinv) ^ j : SmallU q ℓ) = 1 := by
  have hc : Commute (toSmall q ℓ (gen .K)) (toSmall q ℓ (gen .Kinv) : SmallU q ℓ) := by
    show _ = _; rw [K_mul_Kinv', Kinv_mul_K']
  rw [← hc.mul_pow, K_mul_Kinv', one_pow]

omit [IsSmallRoot q ℓ] in
/-- `K^{-j} K^j = 1` in `u_q(sl₂)`. -/
theorem Kinv_pow_mul_K_pow (j : ℕ) :
    (toSmall q ℓ (gen .Kinv) ^ j * toSmall q ℓ (gen .K) ^ j : SmallU q ℓ) = 1 := by
  have hc : Commute (toSmall q ℓ (gen .Kinv)) (toSmall q ℓ (gen .K) : SmallU q ℓ) := by
    show _ = _; rw [K_mul_Kinv', Kinv_mul_K']
  rw [← hc.mul_pow, Kinv_mul_K', one_pow]

/-- `∑_{j<ℓ} P_j ⊗ 1 = 1`. -/
theorem sum_kProj_tmul_one :
    ∑ j ∈ Finset.range ℓ, kProj q ℓ j ⊗ₜ[k] (1 : SmallU q ℓ) = 1 := by
  rw [← sum_tmul, sum_kProj, Algebra.TensorProduct.one_def]

/-- `R_K R_K⁻ = 1`, where `R_K⁻ = ∑_j P_j ⊗ K^{-j}`. -/
theorem cartanR_mul_cartanRInv : cartanR q ℓ * cartanRInv q ℓ = 1 := by
  rw [cartanR, cartanRInv, Finset.sum_mul_sum, ← sum_kProj_tmul_one]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [Finset.sum_eq_single j (fun j' hj' hne => by
      rw [kProj_mul_kProj j' j (Finset.mem_range.mp hj') (Finset.mem_range.mp hj), if_neg hne,
        zero_tmul]) (fun h => absurd hj h),
    kProj_mul_kProj j j (Finset.mem_range.mp hj) (Finset.mem_range.mp hj), if_pos rfl,
    K_pow_mul_Kinv_pow]

/-- `R_K⁻ R_K = 1`. -/
theorem cartanRInv_mul_cartanR : cartanRInv q ℓ * cartanR q ℓ = 1 := by
  rw [cartanR, cartanRInv, Finset.sum_mul_sum, ← sum_kProj_tmul_one]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [Finset.sum_eq_single j (fun j' hj' hne => by
      rw [kProj_mul_kProj j' j (Finset.mem_range.mp hj') (Finset.mem_range.mp hj), if_neg hne,
        zero_tmul]) (fun h => absurd hj h),
    kProj_mul_kProj j j (Finset.mem_range.mp hj) (Finset.mem_range.mp hj), if_pos rfl,
    Kinv_pow_mul_K_pow]

/-- `R_K` is a unit. -/
theorem isUnit_cartanR : IsUnit (cartanR q ℓ) :=
  ⟨⟨_, _, cartanR_mul_cartanRInv, cartanRInv_mul_cartanR⟩, rfl⟩

omit [IsSmallRoot q ℓ] in
/-- `R_K = (1/ℓ) ∑_{i,j<ℓ} q^{-2ij} K^i ⊗ K^j`. -/
theorem cartanR_eq_sum : cartanR q ℓ = ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
    ((ℓ : k)⁻¹ * qm q ^ (i * j)) •
      ((toSmall q ℓ (gen .K) ^ i) ⊗ₜ[k] (toSmall q ℓ (gen .K) ^ j)) := by
  rw [cartanR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kProj, ← smul_tmul', sum_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_tmul', smul_smul]

omit [IsSmallRoot q ℓ] in
/-- `R_K` is symmetric under the flip. -/
theorem comm_cartanR : Algebra.TensorProduct.comm k _ _ (cartanR q ℓ) = cartanR q ℓ := by
  rw [cartanR_eq_sum]
  simp only [map_sum, map_smul, Algebra.TensorProduct.comm_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm j i]

omit [IsSmallRoot q ℓ] in
/-- `E K^n = q^{-2n} K^n E` in `u_q(sl₂)`. -/
theorem E_mul_K_pow' (n : ℕ) : (toSmall q ℓ (gen .E) * toSmall q ℓ (gen .K) ^ n : SmallU q ℓ) =
    qm q ^ n • (toSmall q ℓ (gen .K) ^ n * toSmall q ℓ (gen .E)) := by
  simpa only [map_mul, map_pow, map_smul] using congrArg (toSmall q ℓ) (E_mul_K_pow (q := q) n)

omit [IsSmallRoot q ℓ] in
/-- `F K^n = q^{2n} K^n F` in `u_q(sl₂)`. -/
theorem F_mul_K_pow' (n : ℕ) : (toSmall q ℓ (gen .F) * toSmall q ℓ (gen .K) ^ n : SmallU q ℓ) =
    qp q ^ n • (toSmall q ℓ (gen .K) ^ n * toSmall q ℓ (gen .F)) := by
  simpa only [map_mul, map_pow, map_smul] using congrArg (toSmall q ℓ) (F_mul_K_pow (q := q) n)

/-- `(1 ⊗ E) R_K = R_K (K⁻¹ ⊗ E)`. -/
theorem one_tmul_E_mul_cartanR :
    ((1 : SmallU q ℓ) ⊗ₜ[k] toSmall q ℓ (gen .E)) * cartanR q ℓ =
      cartanR q ℓ * (toSmall q ℓ (gen .Kinv) ⊗ₜ toSmall q ℓ (gen .E)) := by
  rw [cartanR, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    E_mul_K_pow', ← (commute_Kinv_kProj j).eq, Kinv_mul_kProj, tmul_smul, smul_tmul']

/-- `(1 ⊗ F) R_K = R_K (K ⊗ F)`. -/
theorem one_tmul_F_mul_cartanR :
    ((1 : SmallU q ℓ) ⊗ₜ[k] toSmall q ℓ (gen .F)) * cartanR q ℓ =
      cartanR q ℓ * (toSmall q ℓ (gen .K) ⊗ₜ toSmall q ℓ (gen .F)) := by
  rw [cartanR, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    F_mul_K_pow', ← (commute_K_kProj j).eq, K_mul_kProj, tmul_smul, smul_tmul']

/-- `(E ⊗ 1) R_K = R_K (E ⊗ K⁻¹)`. -/
theorem E_tmul_one_mul_cartanR :
    (toSmall q ℓ (gen .E) ⊗ₜ[k] (1 : SmallU q ℓ)) * cartanR q ℓ =
      cartanR q ℓ * (toSmall q ℓ (gen .E) ⊗ₜ toSmall q ℓ (gen .Kinv)) := by
  simpa only [map_mul, Algebra.TensorProduct.comm_tmul, comm_cartanR] using
    congrArg (Algebra.TensorProduct.comm k _ _) (one_tmul_E_mul_cartanR (q := q) (ℓ := ℓ))

/-- `(F ⊗ 1) R_K = R_K (F ⊗ K)`. -/
theorem F_tmul_one_mul_cartanR :
    (toSmall q ℓ (gen .F) ⊗ₜ[k] (1 : SmallU q ℓ)) * cartanR q ℓ =
      cartanR q ℓ * (toSmall q ℓ (gen .F) ⊗ₜ toSmall q ℓ (gen .K)) := by
  simpa only [map_mul, Algebra.TensorProduct.comm_tmul, comm_cartanR] using
    congrArg (Algebra.TensorProduct.comm k _ _) (one_tmul_F_mul_cartanR (q := q) (ℓ := ℓ))

omit [IsSmallRoot q ℓ] in
/-- `x ⊗ y` commutes with `R_K` when `x` and `y` commute with `K`. -/
theorem commute_tmul_cartanR {x y : SmallU q ℓ} (hx : Commute (toSmall q ℓ (gen .K)) x)
    (hy : Commute (toSmall q ℓ (gen .K)) y) : Commute (x ⊗ₜ[k] y) (cartanR q ℓ) := by
  refine Commute.sum_right _ _ _ fun j _ => ?_
  have hP : Commute x (kProj q ℓ j) :=
    (Commute.sum_right _ _ _ fun i _ => (hx.symm.pow_right i).smul_right _).smul_right _
  show _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hP.eq,
    (hy.symm.pow_right j).eq]

end SmallR

end UqSl2

import Canon.Models.QuantumSl2.SmallRMatrix

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- `E` in `u_q(sl₂)`. -/
local notation "𝐞" => toSmall q ℓ (gen Gen.E)
/-- `F` in `u_q(sl₂)`. -/
local notation "𝐟" => toSmall q ℓ (gen Gen.F)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)
/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)

namespace SmallDrinfeld

section Semiring

variable {A : Type*} [Semiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  {p : k}

/-- If `y x = p x y`, then `y x^i = p^i x^i y`; the semiring form of `Gaussian.mul_pow_comm`. -/
theorem mul_pow_comm {x y : A} (h : y * x = p • (x * y)) (i : ℕ) :
    y * x ^ i = p ^ i • (x ^ i * y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- The `p`-binomial theorem for `y x = p x y`, in a semiring. -/
theorem add_pow_eq_sum {x y : A} (h : y * x = p • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ i ∈ Finset.range (n + 1), Gaussian.qBinom p n i • (x ^ i * y ^ (n - i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [Gaussian.qBinom_succ_succ, add_smul, Finset.sum_add_distrib, add_mul,
      mul_smul_comm, ← mul_assoc, mul_pow_comm h, ← pow_succ', smul_mul_assoc]
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Nat.succ_sub_succ, mul_assoc,
      ← pow_succ']
    rw [add_assoc]
    congr 1
    rw [Finset.sum_range_succ' (fun i => (Gaussian.qBinom p n i * p ^ i) • _),
      Finset.sum_range_succ (fun i => (p ^ (i + 1) * Gaussian.qBinom p n (i + 1)) • _),
      Gaussian.qBinom_eq_zero_of_lt p (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
    simp only [Gaussian.qBinom_zero_right, pow_zero, mul_one, one_smul, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [mul_comm, show n - (i + 1) + 1 = n - i by omega]

/-- `a^n b = c^n b a^n` when `a b = c b a`. -/
theorem pow_mul_of_mul {a b : A} {c : k} (h : a * b = c • (b * a)) (n : ℕ) :
    a ^ n * b = c ^ n • (b * a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_succ']

end Semiring

/-- Reindexing a triangular double sum by `(i, N - i) ↦ (i, m)`. -/
theorem sum_triangle {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (L : ℕ) :
    ∑ N ∈ Finset.range L, ∑ i ∈ Finset.range (N + 1), g i (N - i) =
      ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range (L - n), g n m := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h : ∀ n ∈ Finset.range L, ∑ m ∈ Finset.range (L + 1 - n), g n m =
        ∑ m ∈ Finset.range (L - n), g n m + g n (L - n) := fun n hn => by
      rw [show L + 1 - n = L - n + 1 by have := Finset.mem_range.mp hn; omega,
        Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun n => ∑ m ∈ Finset.range (L + 1 - n), g n m),
      Finset.sum_congr rfl h, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => g i (L - i)), Nat.sub_self,
      show L + 1 - L = 1 by omega, Finset.sum_range_one, add_assoc]

/-- Extending the inner range of a double sum when the extra terms vanish. -/
theorem sum_range_sub {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (L n : ℕ)
    (h : ∀ m, L ≤ n + m → g n m = 0) :
    ∑ m ∈ Finset.range (L - n), g n m = ∑ m ∈ Finset.range L, g n m :=
  Finset.sum_subset (Finset.range_subset_range.mpr (Nat.sub_le _ _)) fun m hm hm' => h m (by
    simp only [Finset.mem_range] at hm hm'; omega)

variable [IsSmallRoot q ℓ]

/-- `c_N [N choose i]_{q⁻²} = c_i c_{N-i}` for `i ≤ N < ℓ`. -/
theorem rCoeff_mul_qBinom {N i : ℕ} (hN : N < ℓ) (hi : i ≤ N) :
    rCoeff q N * Gaussian.qBinom (qm q) N i = rCoeff q i * rCoeff q (N - i) := by
  have hp := SmallR.qm_isPrimitiveRoot (q := q) (ℓ := ℓ)
  have h := Gaussian.qBinom_mul_qFact (qm q) hi
  have h1 := Gaussian.qFact_ne_zero hp (show i < ℓ by omega)
  have h2 := Gaussian.qFact_ne_zero hp (show N - i < ℓ by omega)
  have h3 := Gaussian.qFact_ne_zero hp hN
  have hB : Gaussian.qBinom (qm q) N i ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at h; exact h3 h.symm
  rw [rCoeff, rCoeff, rCoeff, ← h, show ((q : k) - (q : k)⁻¹) ^ N =
    ((q : k) - (q : k)⁻¹) ^ i * ((q : k) - (q : k)⁻¹) ^ (N - i) by
      rw [← pow_add, Nat.add_sub_cancel' hi]]
  field_simp

/-- The expansion behind both hexagons: for `Z` commuting with `Y`, with `Z^ℓ = 0` and
`Y X = q⁻² X Y`, `∑_N c_N (X + Y)^N Z^N = (∑_n c_n X^n Z^n)(∑_m c_m Y^m Z^m)`. -/
theorem theta_expand {C : Type*} [Semiring C] [Module k C] [IsScalarTower k C C]
    [SMulCommClass k C C] {X Y Z : C}
    (hZY : Commute Z Y) (hZ : Z ^ ℓ = 0) (hYX : Y * X = qm q • (X * Y)) :
    ∑ N ∈ Finset.range ℓ, rCoeff q N • ((X + Y) ^ N * Z ^ N) =
      (∑ n ∈ Finset.range ℓ, rCoeff q n • (X ^ n * Z ^ n)) *
        ∑ m ∈ Finset.range ℓ, rCoeff q m • (Y ^ m * Z ^ m) := by
  set g : ℕ → ℕ → C := fun n m =>
    (rCoeff q n * rCoeff q m) • (X ^ n * Y ^ m * Z ^ (n + m)) with hg
  have hg0 : ∀ n m, ℓ ≤ n + m → g n m = 0 := fun n m h => by
    simp only [hg]
    rw [show n + m = ℓ + (n + m - ℓ) by omega, pow_add, hZ, zero_mul, mul_zero, smul_zero]
  have lhs : ∑ N ∈ Finset.range ℓ, rCoeff q N • ((X + Y) ^ N * Z ^ N) =
      ∑ N ∈ Finset.range ℓ, ∑ i ∈ Finset.range (N + 1), g i (N - i) := by
    refine Finset.sum_congr rfl fun N hN => ?_
    rw [add_pow_eq_sum hYX, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hg]
    rw [smul_mul_assoc, smul_smul, rCoeff_mul_qBinom (Finset.mem_range.mp hN) hi',
      Nat.add_sub_cancel' hi']
  have rhs : (∑ n ∈ Finset.range ℓ, rCoeff q n • (X ^ n * Z ^ n)) *
      ∑ m ∈ Finset.range ℓ, rCoeff q m • (Y ^ m * Z ^ m) =
      ∑ n ∈ Finset.range ℓ, ∑ m ∈ Finset.range ℓ, g n m := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [hg]
    rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (Z ^ n), (hZY.pow_pow n m).eq, mul_assoc,
      ← pow_add, ← mul_assoc]
  rw [lhs, rhs, sum_triangle]
  exact Finset.sum_congr rfl fun n _ => sum_range_sub g ℓ n (hg0 n)

omit [IsSmallRoot q ℓ] in
/-- `R_K = ∑_j K^j ⊗ P_j`, the flipped form. -/
theorem cartanR_eq_sum_K :
    cartanR q ℓ = ∑ j ∈ Finset.range ℓ, (𝐤 ^ j) ⊗ₜ[k] kProj q ℓ j := by
  calc cartanR q ℓ = Algebra.TensorProduct.comm k _ _ (cartanR q ℓ) := SmallR.comm_cartanR.symm
    _ = _ := by rw [cartanR, map_sum]; simp only [Algebra.TensorProduct.comm_tmul]

omit [IsSmallRoot q ℓ] in
/-- `F^n K^j = q^{2jn} K^j F^n` in `u_q(sl₂)`. -/
theorem F_pow_mul_K_pow (n j : ℕ) : 𝐟 ^ n * 𝐤 ^ j = (qp q ^ j) ^ n • (𝐤 ^ j * 𝐟 ^ n) :=
  pow_mul_of_mul (SmallR.F_mul_K_pow' j) n

omit [IsSmallRoot q ℓ] in
/-- `E^n K^j = q^{-2jn} K^j E^n` in `u_q(sl₂)`. -/
theorem E_pow_mul_K_pow (n j : ℕ) : 𝐞 ^ n * 𝐤 ^ j = (qm q ^ j) ^ n • (𝐤 ^ j * 𝐞 ^ n) :=
  pow_mul_of_mul (SmallR.E_mul_K_pow' j) n

/-- `P_j K^n = q^{2jn} P_j`. -/
theorem kProj_mul_K_pow (j n : ℕ) : kProj q ℓ j * 𝐤 ^ n = (qp q ^ j) ^ n • kProj q ℓ j := by
  rw [← ((SmallR.commute_K_kProj j).pow_left n).eq, SmallR.K_pow_mul_kProj]

/-- `K^{-n} P_j = q^{-2jn} P_j`. -/
theorem Kinv_pow_mul_kProj (n j : ℕ) : 𝐤ᵢ ^ n * kProj q ℓ j = (qm q ^ j) ^ n • kProj q ℓ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, SmallR.Kinv_mul_kProj, smul_smul, pow_succ]

/-- `P_j K^{-n} = q^{-2jn} P_j`. -/
theorem kProj_mul_Kinv_pow (j n : ℕ) :
    kProj q ℓ j * 𝐤ᵢ ^ n = (qm q ^ j) ^ n • kProj q ℓ j := by
  rw [← ((SmallR.commute_Kinv_kProj j).pow_left n).eq, Kinv_pow_mul_kProj]

/-- `Δ(K^j) = K^j ⊗ K^j` in `u_q(sl₂)`. -/
theorem comul_small_K_pow (j : ℕ) : Coalgebra.comul (R := k) (𝐤 ^ j) = (𝐤 ^ j) ⊗ₜ[k] (𝐤 ^ j) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, SmallR.comul_K,
    Algebra.TensorProduct.tmul_pow]

end SmallDrinfeld

section

variable [IsSmallRoot q ℓ]

open SmallDrinfeld

/-- `(Δ ⊗ id) R = R₁₃ R₂₃`: the field `IsQuasitriangular.comul_left` of the library. -/
theorem rMatrix_comul_left :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (SmallU q ℓ))
      (AlgHom.id k (SmallU q ℓ)) (rMatrix q ℓ) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
        (AlgHom.id k (SmallU q ℓ)) (rMatrix q ℓ) *
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (AlgHom.id k (SmallU q ℓ)) (rMatrix q ℓ) := by
  set M := Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (SmallU q ℓ))
    (AlgHom.id k (SmallU q ℓ))
  set L13 := Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)
    (A := SmallU q ℓ) (B := SmallU q ℓ) (R := k)) (AlgHom.id k (SmallU q ℓ))
  set L23 := Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight
    (A := SmallU q ℓ) (B := SmallU q ℓ) (R := k)) (AlgHom.id k (SmallU q ℓ))
  set X : (SmallU q ℓ ⊗[k] SmallU q ℓ) ⊗[k] SmallU q ℓ := (𝐞 ⊗ₜ[k] 𝐤) ⊗ₜ[k] 1 with hX
  set Y : (SmallU q ℓ ⊗[k] SmallU q ℓ) ⊗[k] SmallU q ℓ := (1 ⊗ₜ[k] 𝐞) ⊗ₜ[k] 1 with hY
  set Z : (SmallU q ℓ ⊗[k] SmallU q ℓ) ⊗[k] SmallU q ℓ := 1 ⊗ₜ[k] 𝐟 with hZ
  set T := ∑ n ∈ Finset.range ℓ, rCoeff q n • (X ^ n * Z ^ n) with hT
  have hA : M (cartanR q ℓ) = L13 (cartanR q ℓ) * L23 (cartanR q ℓ) := by
    rw [cartanR_eq_sum_K]
    simp only [map_sum, M, L13, L23, Algebra.TensorProduct.map_tmul, map_pow,
      Bialgebra.comulAlgHom_apply, SmallR.comul_K, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_pow, one_pow]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Finset.sum_eq_single j (fun j' hj' hne => by
        rw [SmallR.kProj_mul_kProj j' j (Finset.mem_range.mp hj') (Finset.mem_range.mp hj),
          if_neg hne, tmul_zero]) (fun h => absurd hj h),
      SmallR.kProj_mul_kProj j j (Finset.mem_range.mp hj) (Finset.mem_range.mp hj), if_pos rfl]
  have hB : L13 (thetaR q ℓ) * L23 (cartanR q ℓ) = L23 (cartanR q ℓ) * T := by
    rw [thetaR, cartanR, hT]
    simp only [map_sum, map_smul, L13, L23, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, hX,
      hZ, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, F_pow_mul_K_pow, kProj_mul_K_pow, tmul_smul, ← smul_tmul', smul_smul]
  have hZY : Commute Z Y := by
    show Z * Y = Y * Z
    simp only [hZ, hY, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hZl : Z ^ ℓ = 0 := by
    rw [hZ, Algebra.TensorProduct.tmul_pow, SmallR.F_pow_ell, tmul_zero]
  have hYX : Y * X = qm q • (X * Y) := by
    have h1 : 𝐞 * 𝐤 = qm q • (𝐤 * 𝐞) := by
      simpa only [pow_one] using SmallR.E_mul_K_pow' (q := q) (ℓ := ℓ) 1
    simp only [hX, hY, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, h1, tmul_smul,
      ← smul_tmul']
  have hM : ∀ N, M ((𝐞 ^ N) ⊗ₜ[k] (𝐟 ^ N)) = (X + Y) ^ N * Z ^ N := fun N => by
    rw [Algebra.TensorProduct.map_tmul, map_pow, Bialgebra.comulAlgHom_apply, SmallR.comul_E,
      AlgHom.id_apply, hX, hY, hZ, ← add_tmul, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  have hC : M (thetaR q ℓ) = T * L23 (thetaR q ℓ) := by
    rw [thetaR, map_sum]
    simp only [map_smul, hM]
    rw [theta_expand hZY hZl hYX, hT, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hY, hZ]
    simp only [L23, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply,
      AlgHom.id_apply, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [rMatrix, map_mul, map_mul, map_mul, hA, hC]
  calc L13 (cartanR q ℓ) * L23 (cartanR q ℓ) * (T * L23 (thetaR q ℓ))
      = L13 (cartanR q ℓ) * (L23 (cartanR q ℓ) * T) * L23 (thetaR q ℓ) := by
        simp only [mul_assoc]
    _ = _ := by rw [← hB]; simp only [mul_assoc]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` in `(H ⊗ H) ⊗ H`: the field `IsQuasitriangular.comul_right` of the
library. -/
theorem rMatrix_comul_right :
    (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := SmallU q ℓ) (C := SmallU q ℓ)
      (D := SmallU q ℓ)).symm (Algebra.TensorProduct.map (AlgHom.id k (SmallU q ℓ))
        (Bialgebra.comulAlgHom k (SmallU q ℓ)) (rMatrix q ℓ)) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
        (AlgHom.id k (SmallU q ℓ)) (rMatrix q ℓ) *
      Algebra.TensorProduct.includeLeft (S := k) (rMatrix q ℓ) := by
  set Φ :=
    (Algebra.TensorProduct.assoc k k k (SmallU q ℓ) (SmallU q ℓ) (SmallU q ℓ)).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (SmallU q ℓ))
        (Bialgebra.comulAlgHom k (SmallU q ℓ))) with hΦ
  have hΦt : ∀ a b : SmallU q ℓ, Φ (a ⊗ₜ[k] b) =
      (Algebra.TensorProduct.assoc k k k (SmallU q ℓ) (SmallU q ℓ) (SmallU q ℓ)).symm
        (a ⊗ₜ[k] Coalgebra.comul (R := k) b) := fun _ _ => rfl
  show Φ (rMatrix q ℓ) = _
  set L13 := Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)
    (A := SmallU q ℓ) (B := SmallU q ℓ) (R := k)) (AlgHom.id k (SmallU q ℓ))
  set L12 := Algebra.TensorProduct.includeLeft (S := k) (R := k)
    (A := SmallU q ℓ ⊗[k] SmallU q ℓ) (B := SmallU q ℓ)
  set X : (SmallU q ℓ ⊗[k] SmallU q ℓ) ⊗[k] SmallU q ℓ := (1 ⊗ₜ[k] 𝐤ᵢ) ⊗ₜ[k] 𝐟 with hX
  set Y : (SmallU q ℓ ⊗[k] SmallU q ℓ) ⊗[k] SmallU q ℓ := (1 ⊗ₜ[k] 𝐟) ⊗ₜ[k] 1 with hY
  set Z : (SmallU q ℓ ⊗[k] SmallU q ℓ) ⊗[k] SmallU q ℓ := (𝐞 ⊗ₜ[k] 1) ⊗ₜ[k] 1 with hZ
  set T := ∑ n ∈ Finset.range ℓ, rCoeff q n • (X ^ n * Z ^ n) with hT
  have hA : Φ (cartanR q ℓ) = L13 (cartanR q ℓ) * L12 (cartanR q ℓ) := by
    rw [cartanR]
    simp only [map_sum, hΦt, comul_small_K_pow, Algebra.TensorProduct.assoc_symm_tmul, L13, L12,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Finset.sum_eq_single j (fun j' hj' hne => by
        rw [SmallR.kProj_mul_kProj j' j (Finset.mem_range.mp hj') (Finset.mem_range.mp hj),
          if_neg hne, zero_tmul, zero_tmul]) (fun h => absurd hj h),
      SmallR.kProj_mul_kProj j j (Finset.mem_range.mp hj) (Finset.mem_range.mp hj), if_pos rfl]
  have hB : L13 (thetaR q ℓ) * L12 (cartanR q ℓ) = L12 (cartanR q ℓ) * T := by
    rw [thetaR, cartanR_eq_sum_K, hT]
    simp only [map_sum, map_smul, L13, L12, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, hX, hZ, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, E_pow_mul_K_pow, kProj_mul_Kinv_pow, tmul_smul, ← smul_tmul', smul_smul]
  have hZX : Commute Z X := by
    show Z * X = X * Z
    simp only [hZ, hX, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hZY : Commute Z Y := by
    show Z * Y = Y * Z
    simp only [hZ, hY, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hZl : Z ^ ℓ = 0 := by
    rw [hZ, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, SmallR.E_pow_ell,
      zero_tmul, zero_tmul]
  have hYX : Y * X = qm q • (X * Y) := by
    have h0 : 𝐤ᵢ * 𝐟 = qp q • (𝐟 * 𝐤ᵢ) := by
      simpa only [pow_one] using SmallR.Kinv_mul_F_pow' (q := q) (ℓ := ℓ) 1
    have h1 : 𝐟 * 𝐤ᵢ = qm q • (𝐤ᵢ * 𝐟) := by
      rw [h0, smul_smul, SmallR.qm_mul_qp, one_smul]
    simp only [hX, hY, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, h1, tmul_smul,
      ← smul_tmul']
  have hM : ∀ N, Φ ((𝐞 ^ N) ⊗ₜ[k] (𝐟 ^ N)) = (X + Y) ^ N * Z ^ N := fun N => by
    have h1 : (𝐞 ^ N) ⊗ₜ[k] (𝐟 ^ N) = (𝐞 ⊗ₜ[k] (1 : SmallU q ℓ)) ^ N *
        ((1 : SmallU q ℓ) ⊗ₜ[k] 𝐟) ^ N := by
      simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    have hE : Φ (𝐞 ⊗ₜ[k] (1 : SmallU q ℓ)) = Z := by
      rw [hΦt, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        Algebra.TensorProduct.assoc_symm_tmul]
    have hF : Φ ((1 : SmallU q ℓ) ⊗ₜ[k] 𝐟) = X + Y := by
      rw [hΦt, SmallR.comul_F, tmul_add, map_add, Algebra.TensorProduct.assoc_symm_tmul,
        Algebra.TensorProduct.assoc_symm_tmul, add_comm]
    rw [h1, map_mul, map_pow, map_pow, hE, hF, ((hZX.add_right hZY).pow_pow N N).eq]
  have hC : Φ (thetaR q ℓ) = T * L12 (thetaR q ℓ) := by
    rw [thetaR, map_sum]
    simp only [map_smul, hM]
    rw [theta_expand hZY hZl hYX, hT, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hY, hZ]
    simp only [L12, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_pow,
      one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [rMatrix, map_mul, map_mul, map_mul, hA, hC]
  calc L13 (cartanR q ℓ) * L12 (cartanR q ℓ) * (T * L12 (thetaR q ℓ))
      = L13 (cartanR q ℓ) * (L12 (cartanR q ℓ) * T) * L12 (thetaR q ℓ) := by
        simp only [mul_assoc]
    _ = _ := by rw [← hB]; simp only [mul_assoc]

end

end UqSl2

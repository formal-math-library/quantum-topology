import Canon.Models.QuantumSl2H.RMatrixOne

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UhSl2.CMul

namespace UhSl2.CMul

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "hX" => (PowerSeries.X : ℚ⟦X⟧)

variable {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A]

/-- The coefficients `sʲ / j!` of `exp(s z)`. -/
def expCoeff (s : ℚ) (j : ℕ) : ℚ⟦X⟧ := C (s ^ j / j.factorial)

/-- A double sum over `[0, N]²` agrees modulo `h^{N+1}` with its part over `a + b ≤ N` when the
terms with `a + b > N` lie in `h^{N+1}`. -/
theorem sum_sq_sub_mem (N : ℕ) (g : ℕ × ℕ → A)
    (hg : ∀ p : ℕ × ℕ, N < p.1 + p.2 → g p ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A)) :
    ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), g p -
      ∑ m ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p ∈
        (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  set S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have h2 : ∑ m ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p =
      ∑ p ∈ S with p.1 + p.2 ≤ N, g p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
      (t := Finset.range (N + 1)) (fun p hp => by
        simp only [Finset.mem_filter] at hp; exact Finset.mem_range.2 (by omega))]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hS : ({p ∈ {p ∈ S | p.1 + p.2 ≤ N} | p.1 + p.2 = m} : Finset (ℕ × ℕ)) =
        Finset.HasAntidiagonal.antidiagonal m := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [hS]
  rw [h2, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 ≤ N),
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun p hp => ?_
  simp only [Finset.mem_filter, not_le] at hp
  exact hg p hp.2

theorem expCoeff_mul (s : ℚ) (a b : ℕ) :
    expCoeff s a * expCoeff s b = expCoeff s (a + b) * ((a + b).choose a : ℚ⟦X⟧) := by
  rw [expCoeff, expCoeff, expCoeff, ← map_mul, ← map_natCast (C (R := ℚ)), ← map_mul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have h1 : (a.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((a + b).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  rw [← h, pow_add]
  push_cast
  field_simp

/-- `exp(s h w) exp(s h y) ≡ exp(s h (w + y))` mod `h^{N+1}` for commuting `w, y`. -/
theorem ser_exp_mul (s : ℚ) {w y : A} (hwy : Commute w y) (N : ℕ) :
    ser (expCoeff s) w N * ser (expCoeff s) y N - ser (expCoeff s) (w + y) N ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  set g : ℕ × ℕ → A := fun p =>
    ((hX ^ p.1 * expCoeff s p.1) * (hX ^ p.2 * expCoeff s p.2)) • (w ^ p.1 * y ^ p.2)
  have h1 : ser (expCoeff s) w N * ser (expCoeff s) y N =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), g p := by
    rw [ser, ser, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm]
  have h2 : ser (expCoeff s) (w + y) N =
      ∑ m ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p := by
    rw [ser]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hwy.add_pow', Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [g]
    rw [← Nat.cast_smul_eq_nsmul ℚ⟦X⟧, smul_smul]
    congr 1
    rw [mul_mul_mul_comm, ← pow_add, expCoeff_mul, hp]
    ring
  rw [h1, h2]
  refine sum_sq_sub_mem N g fun p hp => pow_smul_mem ?_ _
  refine (pow_dvd_pow hX hp).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem ser_expCoeff_smul (s c : ℚ) (w : A) (N : ℕ) :
    ser (expCoeff s) ((C c : ℚ⟦X⟧) • w) N = ser (expCoeff (c * s)) w N := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, smul_smul, expCoeff, expCoeff, mul_assoc, ← map_pow, ← map_mul, mul_pow]
  congr 3
  ring

theorem ser_mul_comm {c : ℕ → ℚ⟦X⟧} {y b t : A} (h : y * b = b * t) (N : ℕ) :
    ser c y N * b = b * ser c t N := by
  rw [ser, ser, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (SemiconjBy.pow_right (a := b) (x := t) (y := y)
    h.symm j).eq]

end UhSl2.CMul

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "hX" => (PowerSeries.X : ℚ⟦X⟧)

namespace RMat

/-- A series with vanishing coefficients below `N + 1` lies in `h^{N+1} 𝕌`. -/
theorem mem_of_coeff_eq_zero {p : UU} {N : ℕ} (hp : ∀ n ≤ N, coeff n p = 0) :
    p ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  have e : p = (hX ^ (N + 1)) • mk fun n => coeff (n + (N + 1)) p := by
    ext n
    change _ = coeff n (PowerSeries.map _ (hX ^ (N + 1)) * _)
    rw [map_pow, map_X, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_mk, Nat.sub_add_cancel h]
    · exact hp n (by omega)
  rw [e]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

theorem coeff_smul_C (r : ℚ⟦X⟧) (u : U) (n : ℕ) : coeff n (r • (C u : UU)) = coeff n r • u := by
  change coeff n (PowerSeries.map _ r * C u) = _
  rw [coeff_mul_C, coeff_map, Algebra.smul_def]

/-- `exp(s h H) ≡ Σ_{j ≤ N} sʲ hʲ Hʲ / j!` mod `h^{N+1}`. -/
theorem expH_sub_ser (s : ℚ) (N : ℕ) :
    expH s - ser (expCoeff s) H N ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  refine mem_of_coeff_eq_zero fun n hn => ?_
  rw [map_sub, sub_eq_zero, ser, map_sum]
  simp only [H, gen, ← map_pow, coeff_smul_C]
  rw [Finset.sum_eq_single n]
  · rw [expH, coeff_mk, expCoeff, mul_comm, coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [expCoeff, mul_comm, coeff_C_mul_X_pow, if_neg (Ne.symm hj), zero_smul]
  · intro hn'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) hn'

theorem ser_tmul_one (c : ℕ → ℚ⟦X⟧) (u : UU) (N : ℕ) :
    ser c (u ⊗ₜ[ℚ⟦X⟧] (1 : UU)) N = ser c u N ⊗ₜ 1 := by
  simp only [ser, sum_tmul, Algebra.TensorProduct.tmul_pow, one_pow, smul_tmul']

theorem ser_one_tmul (c : ℕ → ℚ⟦X⟧) (u : UU) (N : ℕ) :
    ser c ((1 : UU) ⊗ₜ[ℚ⟦X⟧] u) N = 1 ⊗ₜ ser c u N := by
  simp only [ser, tmul_sum, Algebra.TensorProduct.tmul_pow, one_pow, tmul_smul]

theorem ser_H_tmul_one_sub (s : ℚ) (N : ℕ) :
    ser (expCoeff s) (H ⊗ₜ[ℚ⟦X⟧] (1 : UU)) N - expH s ⊗ₜ 1 ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  rw [ser_tmul_one, ← sub_tmul, ← neg_sub, neg_tmul]
  exact neg_mem (map_pow_smul_top_le ((TensorProduct.mk ℚ⟦X⟧ UU UU).flip 1) _
    (expH_sub_ser s N))

theorem ser_one_tmul_H_sub (s : ℚ) (N : ℕ) :
    ser (expCoeff s) ((1 : UU) ⊗ₜ[ℚ⟦X⟧] H) N - 1 ⊗ₜ expH s ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  rw [ser_one_tmul, ← tmul_sub, ← neg_sub, tmul_neg]
  exact neg_mem (map_pow_smul_top_le (TensorProduct.mk ℚ⟦X⟧ UU UU 1) _ (expH_sub_ser s N))

theorem cartanRed_eq : cartanRed = expCoeff (1 / 16) := rfl

/-- From `y g = g (c w + y)` and `exp(c h w/16) ≡ t`: `D_N g ≡ g t D_N`. -/
theorem cartan_step {y w t g e : UU ⊗[ℚ⟦X⟧] UU} {c : ℚ} (hwy : Commute w y)
    (hy : y * g = g * ((C c : ℚ⟦X⟧) • w + y)) (N : ℕ)
    (hw : ser (expCoeff (c * (1 / 16))) w N - t ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU))) (he : g * t = e) :
    ser cartanRed y N * g - e * ser cartanRed y N ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  rw [ser_mul_comm hy, ← he, cartanRed_eq]
  have h1 := ser_exp_mul (1 / 16) ((hwy.smul_left (C c : ℚ⟦X⟧))) N
  rw [ser_expCoeff_smul] at h1
  have e2 : g * ser (expCoeff (1 / 16)) ((C c : ℚ⟦X⟧) • w + y) N -
      g * t * ser (expCoeff (1 / 16)) y N =
      -(g * (ser (expCoeff (c * (1 / 16))) w N * ser (expCoeff (1 / 16)) y N -
        ser (expCoeff (1 / 16)) ((C c : ℚ⟦X⟧) • w + y) N)) +
      g * ((ser (expCoeff (c * (1 / 16))) w N - t) * ser (expCoeff (1 / 16)) y N) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [e2]
  exact add_mem (neg_mem (mul_mem_left g h1)) (mul_mem_left g (mul_mem_right _ hw))

theorem commute_one_tmul_H : Commute ((1 : UU) ⊗ₜ[ℚ⟦X⟧] H) (H ⊗ₜ[ℚ⟦X⟧] H) := by
  simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem commute_H_tmul_one : Commute (H ⊗ₜ[ℚ⟦X⟧] (1 : UU)) (H ⊗ₜ[ℚ⟦X⟧] H) := by
  simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `D_N (a ⊗ x) ≡ (a ⊗ x exp(c h H/16)) D_N` if `H a = a H + c a` and `H x = x H`. -/
theorem cartan_tmul_left {a x : UU} {c : ℚ} (ha : H * a = a * H + (C c : ℚ⟦X⟧) • a)
    (hx : H * x = x * H) (N : ℕ) :
    ser cartanRed (H ⊗ₜ[ℚ⟦X⟧] H) N * (a ⊗ₜ x) -
      (a ⊗ₜ (x * expH (c * (1 / 16)))) * ser cartanRed (H ⊗ₜ[ℚ⟦X⟧] H) N ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  refine cartan_step (c := c) (t := 1 ⊗ₜ expH (c * (1 / 16))) commute_one_tmul_H ?_ N
    (ser_one_tmul_H_sub _ N) ?_
  · rw [Algebra.TensorProduct.tmul_mul_tmul, ha, hx, mul_add, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      add_tmul, add_comm, smul_tmul']
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- `D_N (x ⊗ b) ≡ (x exp(d h H/16) ⊗ b) D_N` if `H b = b H + d b` and `H x = x H`. -/
theorem cartan_tmul_right {x b : UU} {d : ℚ} (hb : H * b = b * H + (C d : ℚ⟦X⟧) • b)
    (hx : H * x = x * H) (N : ℕ) :
    ser cartanRed (H ⊗ₜ[ℚ⟦X⟧] H) N * (x ⊗ₜ b) -
      ((x * expH (d * (1 / 16))) ⊗ₜ b) * ser cartanRed (H ⊗ₜ[ℚ⟦X⟧] H) N ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  refine cartan_step (c := d) (t := expH (d * (1 / 16)) ⊗ₜ 1) commute_H_tmul_one ?_ N
    (ser_H_tmul_one_sub _ N) ?_
  · rw [Algebra.TensorProduct.tmul_mul_tmul, hb, hx, mul_add, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      tmul_add, add_comm, tmul_smul]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end RMat

end UhSl2

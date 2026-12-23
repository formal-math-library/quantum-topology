import Canon.Models.QuantumSl2H.CMul

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2.CMul

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥
local notation "hX" => (PowerSeries.X : ℚ⟦X⟧)

variable {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A]

/-- The truncation `Σ_{m ≤ N} hᵐ cₘ xᵐ`. -/
def ser (c : ℕ → ℚ⟦X⟧) (x : A) (N : ℕ) : A :=
  ∑ m ∈ Finset.range (N + 1), (hX ^ m * c m) • x ^ m

/-- The coefficients of `(Σ cₘ zᵐ)⁻¹` when `c₀ = 1`. -/
def invCoeff (c : ℕ → ℚ⟦X⟧) (m : ℕ) : ℚ⟦X⟧ := coeff m (invOfUnit (mk c) 1)

theorem pow_smul_mem {a : ℕ} {r : ℚ⟦X⟧} (hr : hX ^ a ∣ r) (y : A) :
    r • y ∈ (𝔥 ^ a • ⊤ : Submodule ℚ⟦X⟧ A) := by
  obtain ⟨d, rfl⟩ := hr
  rw [mul_smul]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

theorem mem_of_le {a b : ℕ} (hab : a ≤ b) {y : A} (hy : y ∈ (𝔥 ^ b • ⊤ : Submodule ℚ⟦X⟧ A)) :
    y ∈ (𝔥 ^ a • ⊤ : Submodule ℚ⟦X⟧ A) :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right hab) hy

theorem mul_mem_left (z : A) {n : ℕ} {y : A} (hy : y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) :
    z * y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) :=
  map_pow_smul_top_le (LinearMap.mulLeft ℚ⟦X⟧ z) n hy

theorem mul_mem_right (z : A) {n : ℕ} {y : A} (hy : y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) :
    y * z ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) :=
  map_pow_smul_top_le (LinearMap.mulRight ℚ⟦X⟧ z) n hy

theorem ser_succ_sub (c : ℕ → ℚ⟦X⟧) (x : A) (N : ℕ) :
    ser c x (N + 1) - ser c x N ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  rw [ser, ser, Finset.sum_range_succ, add_sub_cancel_left]
  exact pow_smul_mem (dvd_mul_right _ _) _

theorem ser_sub_mem (c : ℕ → ℚ⟦X⟧) (x : A) {N N' : ℕ} (h : N ≤ N') :
    ser c x N' - ser c x N ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  induction N', h using Nat.le_induction with
  | base => simp
  | succ N' hN ih =>
    rw [← sub_add_sub_cancel _ (ser c x N')]
    exact add_mem (mem_of_le (by omega) (ser_succ_sub c x N')) ih

theorem ser_isAdicCauchy (c : ℕ → ℚ⟦X⟧) (x : A) :
    AdicCompletion.IsAdicCauchy 𝔥 A (ser c x) := by
  intro a b hab
  rw [SModEq.sub_mem]
  rw [← neg_sub]
  exact neg_mem (mem_of_le (Nat.le_succ a) (ser_sub_mem c x hab))

/-- The series `Σₘ hᵐ cₘ xᵐ` in the completion of `A`. -/
def serC (c : ℕ → ℚ⟦X⟧) (x : A) : AdicCompletion 𝔥 A :=
  AdicCompletion.mk 𝔥 A ⟨ser c x, ser_isAdicCauchy c x⟩

theorem eval_serC (c : ℕ → ℚ⟦X⟧) (x : A) (n : ℕ) :
    AdicCompletion.eval 𝔥 A n (serC c x) = AdicCompletion.eval 𝔥 A n (ιc A (ser c x n)) :=
  eval_mk n _

theorem ser_mul_sub (c d : ℕ → ℚ⟦X⟧) (x : A) (N : ℕ) :
    ser c x N * ser d x N - ser (fun m => coeff m (mk c * mk d)) x N ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  set f : ℕ × ℕ → A := fun p => ((hX ^ p.1 * c p.1) * (hX ^ p.2 * d p.2)) • x ^ (p.1 + p.2)
  set S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have h1 : ser c x N * ser d x N = ∑ p ∈ S, f p := by
    rw [ser, ser, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
  have h2 : ser (fun m => coeff m (mk c * mk d)) x N = ∑ p ∈ S with p.1 + p.2 ≤ N, f p := by
    rw [ser, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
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
    rw [hS, coeff_mul, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [f, coeff_mk, hp]
    congr 1
    rw [← hp, pow_add]
    ring
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 ≤ N),
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun p hp => ?_
  simp only [Finset.mem_filter, not_le] at hp
  refine pow_smul_mem ?_ _
  refine (pow_dvd_pow hX hp.2).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem ser_one (x : A) (N : ℕ) : ser (fun m => coeff m (1 : ℚ⟦X⟧⟦X⟧)) x N = 1 := by
  rw [ser, Finset.sum_range_succ']
  simp [coeff_one]

theorem mk_mul_invCoeff {c : ℕ → ℚ⟦X⟧} (hc : c 0 = 1) : mk c * mk (invCoeff c) = 1 := by
  have : mk (invCoeff c) = invOfUnit (mk c) 1 := by ext m; simp [invCoeff]
  rw [this]
  exact mul_invOfUnit _ _ (by simp [hc])

theorem ser_mul_invCoeff {c : ℕ → ℚ⟦X⟧} (hc : c 0 = 1) (x : A) (N : ℕ) :
    ser c x N * ser (invCoeff c) x N - 1 ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have h := ser_mul_sub c (invCoeff c) x N
  rwa [mk_mul_invCoeff hc, ser_one] at h

theorem ser_invCoeff_mul {c : ℕ → ℚ⟦X⟧} (hc : c 0 = 1) (x : A) (N : ℕ) :
    ser (invCoeff c) x N * ser c x N - 1 ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have h := ser_mul_sub (invCoeff c) c x N
  rwa [mul_comm (mk (invCoeff c)), mk_mul_invCoeff hc, ser_one] at h

end UhSl2.CMul

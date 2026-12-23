/-
Vectors of square length one for a positive pairing.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Data
import Canon.Lemmas.QuantumGroup.IntegerExpansion
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.Loop.Lattice

/-!
# Square lengths for a pairing that is positive at `q = 0`

A pairing with values in `ℚ[[q]]` whose constant terms form a diagonal matrix with entries `≥ 1`
is anisotropic on `ℚ(q)^(P)`, and a symmetric vector with coordinates in `ℤ[q, q⁻¹]` whose square
length is `1` at `q = 0` is plus or minus a basis vector.

* `QuantumGroup.PositivityRoute.bilinExtend_apply`: the values of a bilinear extension.
* `QuantumGroup.PositivityRoute.eq_zero_of_bilinExtend_self`: anisotropy.
* `QuantumGroup.PositivityRoute.mem_regularAtZero_of_norm_one`: regularity of the coordinates.
* `QuantumGroup.PositivityRoute.exists_eq_single_of_norm_one`: the vectors of square length `1`.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

open Crystal (regularAtZero evalZero)

variable {P Q M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

/-- The value of a bilinear extension at two vectors. -/
theorem bilinExtend_apply (f : P → Q → M) (x : P →₀ RatFunc ℚ) (y : Q →₀ RatFunc ℚ) :
    bilinExtend f x y = ∑ a ∈ x.support, ∑ b ∈ y.support, (x a * y b) • f a b := by
  simp only [bilinExtend, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, mul_smul]

/-- The value of a bilinear extension at two basis vectors. -/
@[simp] theorem bilinExtend_single (f : P → Q → M) (a : P) (b : Q) (x y : RatFunc ℚ) :
    bilinExtend f (Finsupp.single a x) (Finsupp.single b y) = (x * y) • f a b := by
  simp [bilinExtend, mul_smul]

variable {G : P → P → PowerSeries ℚ}

/-- The pairing of a vector with itself, for coordinates regular at `0`: a power series whose
constant term is the sum of the squares of the values, weighted by the diagonal. -/
theorem exists_bilinExtend_self_eq_ofPowerSeries
    (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0) (x : P →₀ RatFunc ℚ)
    (hx : ∀ a, x a ∈ regularAtZero) :
    (bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) x x).coeff 0 =
      ∑ a ∈ x.support, evalZero (x a) ^ 2 * PowerSeries.constantCoeff (G a a) := by
  classical
  choose p hp using fun a => exists_ofPowerSeries_eq_of_mem_regularAtZero (hx a)
  have hp0 : ∀ a, PowerSeries.constantCoeff (p a) = evalZero (x a) := by
    intro a
    have h := coeff_zero_of_mem_regularAtZero (hx a)
    rw [hp a] at h
    rw [← h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (p a) 0, Nat.cast_zero]
  have h1 : bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) x x =
      HahnSeries.ofPowerSeries ℤ ℚ (∑ a ∈ x.support, ∑ b ∈ x.support, p a * p b * G a b) := by
    rw [bilinExtend_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def, map_mul, hp a, hp b, map_mul, map_mul]
  rw [h1]
  have h2 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (∑ a ∈ x.support, ∑ b ∈ x.support, p a * p b * G a b) 0
  rw [Nat.cast_zero] at h2
  rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum, Finset.sum_eq_single a]
  · rw [map_mul, map_mul, hp0, sq]
  · intro b _ hb
    rw [map_mul, hoff a b (Ne.symm hb), mul_zero]
  · exact fun h => absurd ha h

/-- After multiplying a nonzero vector by a power of `q` to make its coordinates regular at `0`
and not all zero there, the constant term of its square length is positive. -/
theorem exists_zpow_smul_pos (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
    (hdiag : ∀ a, 1 ≤ PowerSeries.constantCoeff (G a a)) {x : P →₀ RatFunc ℚ} (hx : x ≠ 0) :
    ∃ k : ℤ, (∀ a, RatFunc.X ^ k * x a ∈ regularAtZero) ∧
      0 < (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (RatFunc.X ^ k * RatFunc.X ^ k) *
        bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) x x).coeff 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨k, hk, a₁, ha₁, hne⟩ := Crystal.exists_X_zpow_mul_mem_regularAtZero x.support
    (fun a => x a) ⟨a₀, ha₀, Finsupp.mem_support_iff.mp ha₀⟩
  have hreg : ∀ a, RatFunc.X ^ k * x a ∈ regularAtZero := by
    intro a
    by_cases ha : a ∈ x.support
    · exact hk a ha
    · rw [Finsupp.notMem_support_iff.mp ha, mul_zero]
      exact zero_mem _
  refine ⟨k, hreg, ?_⟩
  have h1 := exists_bilinExtend_self_eq_ofPowerSeries hoff ((RatFunc.X : RatFunc ℚ) ^ k • x)
    (fun a => by rw [Finsupp.smul_apply, smul_eq_mul]; exact hreg a)
  rw [map_smul, map_smul, LinearMap.smul_apply, ← mul_smul, Algebra.smul_def,
    Finsupp.support_smul_eq (zpow_ne_zero k RatFunc.X_ne_zero)] at h1
  rw [h1]
  refine Finset.sum_pos' (fun a _ => mul_nonneg (sq_nonneg _) (zero_le_one.trans (hdiag a)))
    ⟨a₁, ha₁, mul_pos ?_ (zero_lt_one.trans_le (hdiag a₁))⟩
  rw [Finsupp.smul_apply, smul_eq_mul]
  positivity

/-- The pairing is anisotropic. -/
theorem eq_zero_of_bilinExtend_self (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
    (hdiag : ∀ a, 1 ≤ PowerSeries.constantCoeff (G a a)) {x : P →₀ RatFunc ℚ}
    (hx : bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) x x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨k, -, hpos⟩ := exists_zpow_smul_pos hoff hdiag hne
  rw [hx, mul_zero, HahnSeries.coeff_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The coordinates of a vector whose square length is regular at `0` with value `1` are regular
at `0`. -/
theorem mem_regularAtZero_of_norm_one
    (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
    (hdiag : ∀ a, 1 ≤ PowerSeries.constantCoeff (G a a)) {x : P →₀ RatFunc ℚ}
    {n : RatFunc ℚ} (hn : n ∈ regularAtZero) (hn1 : evalZero n = 1)
    (hxx : bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) x x =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) n) (a : P) : x a ∈ regularAtZero := by
  classical
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxx
    have h2 := coeff_zero_of_mem_regularAtZero hn
    rw [← hxx, HahnSeries.coeff_zero, hn1] at h2
    exact zero_ne_one h2
  obtain ⟨k, hk, hpos⟩ := exists_zpow_smul_pos hoff hdiag hx
  -- the coordinates are regular at `0`
  have hk0 : k ≤ 0 := by
    by_contra hk1
    have hk1 : 0 < k := not_le.mp hk1
    rw [hxx, ← map_mul] at hpos
    have hr : (RatFunc.X : RatFunc ℚ) ^ (k - 1) * (RatFunc.X ^ k * n) ∈ regularAtZero :=
      mul_mem (Crystal.X_zpow_mem_regularAtZero (by omega))
        (mul_mem (Crystal.X_zpow_mem_regularAtZero hk1.le) hn)
    have h4 : (RatFunc.X : RatFunc ℚ) ^ k * RatFunc.X ^ k * n =
        RatFunc.X * (RatFunc.X ^ (k - 1) * (RatFunc.X ^ k * n)) := by
      rw [← mul_assoc RatFunc.X, ← zpow_one_add₀ RatFunc.X_ne_zero, add_sub_cancel, mul_assoc]
    rw [h4, coeff_zero_of_mem_regularAtZero (mul_mem Crystal.X_mem_regularAtZero hr),
      Crystal.evalZero_X_mul hr] at hpos
    exact lt_irrefl 0 hpos
  have h := mul_mem (Crystal.X_zpow_mem_regularAtZero (k := -k) (by omega)) (hk a)
  rwa [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul] at h

/-- A vector with coordinates in `ℤ[q, q⁻¹]` fixed by `q ↦ q⁻¹` whose square length is regular
at `0` with value `1` is plus or minus a basis vector. -/
theorem exists_eq_single_of_norm_one
    (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
    (hdiag : ∀ a, 1 ≤ PowerSeries.constantCoeff (G a a)) {x : P →₀ RatFunc ℚ}
    (hint : ∀ a, x a ∈ laurentSubalgebra ℤ ℚ) (hbar : ∀ a, ratFuncBar (x a) = x a)
    {n : RatFunc ℚ} (hn : n ∈ regularAtZero) (hn1 : evalZero n = 1)
    (hxx : bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) x x =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) n) :
    ∃ a, x = Finsupp.single a 1 ∨ x = Finsupp.single a (-1) := by
  classical
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxx
    have h2 := coeff_zero_of_mem_regularAtZero hn
    rw [← hxx, HahnSeries.coeff_zero, hn1] at h2
    exact zero_ne_one h2
  have hreg : ∀ a, x a ∈ regularAtZero :=
    mem_regularAtZero_of_norm_one hoff hdiag hn hn1 hxx
  -- the coordinates are integers
  have hcint : ∀ a, ∃ m : ℤ, x a = algebraMap ℚ (RatFunc ℚ) m := by
    intro a
    obtain ⟨r, hr⟩ := exists_rat_eq_of_mem_laurentSubalgebra
      (mem_laurentSubalgebra_rat_of_mem_int (hint a)) (hbar a) (hreg a)
    have h1 := mem_integerExpansion_of_mem_laurentSubalgebra (hint a)
    rw [hr] at h1
    obtain ⟨m, hm⟩ := (algebraMap_mem_integerExpansion_iff r).mp h1
    exact ⟨m, by rw [hr, hm]⟩
  choose m hm using hcint
  have hm0 : ∀ a ∈ x.support, m a ≠ 0 := by
    intro a ha h0
    exact Finsupp.mem_support_iff.mp ha (by rw [hm a, h0, Int.cast_zero, map_zero])
  -- the weighted sum of their squares is one
  have hsum : ∑ a ∈ x.support, (m a : ℚ) ^ 2 * PowerSeries.constantCoeff (G a a) = 1 := by
    rw [← hn1, ← coeff_zero_of_mem_regularAtZero hn, ← hxx,
      exists_bilinExtend_self_eq_ofPowerSeries hoff x hreg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hm a, Crystal.evalZero_algebraMap]
  have hsq : ∀ a ∈ x.support, (1 : ℚ) ≤ (m a : ℚ) ^ 2 := by
    intro a ha
    have h : (1 : ℤ) ≤ m a ^ 2 := by
      have := hm0 a ha
      have h2 : 0 < m a ^ 2 := by positivity
      omega
    exact_mod_cast h
  have hterm : ∀ a ∈ x.support,
      (1 : ℚ) ≤ (m a : ℚ) ^ 2 * PowerSeries.constantCoeff (G a a) :=
    fun a ha => one_le_mul_of_one_le_of_one_le (hsq a ha) (hdiag a)
  have hcard : x.support.card = 1 := by
    have h1 := Finset.card_nsmul_le_sum x.support _ (1 : ℚ) hterm
    rw [hsum, nsmul_one] at h1
    have h2 : 0 < x.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hx)
    have h3 : x.support.card ≤ 1 := by exact_mod_cast h1
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha' : a ∈ x.support := ha ▸ Finset.mem_singleton_self a
  rw [ha, Finset.sum_singleton] at hsum
  have h5 : (m a : ℚ) ^ 2 = 1 := by
    have h6 := le_mul_of_one_le_right (sq_nonneg (m a : ℚ)) (hdiag a)
    rw [hsum] at h6
    exact le_antisymm h6 (hsq a ha')
  obtain ⟨-, hx1⟩ := Finsupp.support_eq_singleton.mp ha
  refine ⟨a, ?_⟩
  rcases sq_eq_one_iff.mp h5 with h | h
  · left
    rw [hx1, hm a, h, map_one]
  · right
    rw [hx1, hm a, h, map_neg, map_one]

end PositivityRoute

end QuantumGroup

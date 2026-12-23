/-
The Drinfeld polynomial of a highest ℓ-weight vector of the quantum loop algebra of sl(2).
-/
import Canon.Lemmas.QuantumLoop.DrinfeldSeries
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# The Drinfeld polynomial of a highest `ℓ`-weight vector

On a finite-dimensional representation a highest weight of `U_q(sl 2)` is a natural number `N`.
The eigenvalue series `Ψ⁺(u) = ∑ Ψ⁺ s u^s` and `Ψ⁻(u) = ∑ Ψ⁻ s u^{-s}` then have polynomials `P`,
`Q` of degree at most `N` on the two sides; as `Ψ⁺ - Ψ⁻` satisfies a linear recurrence, the two
series are expansions of one rational function, so `P` is a multiple of `u^N Q(1/u)` and has degree
`N`.

Doubly infinite sequences are the functions `ℤ → K`, on which polynomials act through the shift.

## Main statements

* `QuantumLoop.exists_natCast_eq_and_pow_succ_eq_zero`: the highest weight is natural.
* `QuantumLoop.exists_shift_annihilator`: the recurrence.
* `QuantumLoop.exists_monic_drinfeld`: the monic polynomial of degree `N`.
* `QuantumLoop.monic_drinfeld_unique`: its uniqueness.
-/

namespace QuantumLoop

open Polynomial

variable {K : Type*} [Field K]

/-- The shift of doubly infinite sequences by one place to the right. -/
def shiftSeq : Module.End K (ℤ → K) :=
  LinearMap.funLeft K K fun m => m - 1

/-- A power series as a doubly infinite sequence vanishing at negative places. -/
noncomputable def extendSeq : PowerSeries K →ₗ[K] (ℤ → K) where
  toFun F m := if 0 ≤ m then PowerSeries.coeff m.toNat F else 0
  map_add' F G := by ext m; by_cases h : 0 ≤ m <;> simp [h]
  map_smul' a F := by ext m; by_cases h : 0 ≤ m <;> simp [h]

/-- The entries of the sequence of a power series at natural places are its coefficients. -/
@[simp]
theorem extendSeq_natCast (F : PowerSeries K) (n : ℕ) :
    extendSeq F n = PowerSeries.coeff n F := by
  simp [extendSeq]

/-- The sequence of a power series vanishes at negative places. -/
theorem extendSeq_of_neg (F : PowerSeries K) {m : ℤ} (h : m < 0) : extendSeq F m = 0 :=
  if_neg (not_le.2 h)

/-- Shifting the sequence of a series is multiplying the series by the variable. -/
theorem shiftSeq_extendSeq (F : PowerSeries K) :
    shiftSeq (extendSeq F) = extendSeq (PowerSeries.X * F) := by
  ext m
  rcases lt_trichotomy m 0 with h | rfl | h
  · exact (extendSeq_of_neg F (m := m - 1) (by omega)).trans (extendSeq_of_neg _ h).symm
  · simp [shiftSeq, extendSeq]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    rw [extendSeq_natCast, PowerSeries.coeff_succ_X_mul, ← extendSeq_natCast]
    simp [shiftSeq]

/-- A polynomial acts on the sequence of a series as multiplication. -/
theorem aeval_shiftSeq_extendSeq (P : K[X]) (F : PowerSeries K) :
    aeval shiftSeq P (extendSeq F) = extendSeq ((P : PowerSeries K) * F) := by
  induction P using Polynomial.induction_on generalizing F with
  | C a => simp [← PowerSeries.smul_eq_C_mul, Module.algebraMap_end_apply]
  | add P Q hP hQ => simp [hP, hQ, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, shiftSeq_extendSeq, ih,
      Polynomial.coe_mul _ Polynomial.X, Polynomial.coe_X, mul_assoc]

/-- The reflection of a sequence of a series: `m ↦ F (-m)`. -/
noncomputable def reflectSeq : PowerSeries K →ₗ[K] (ℤ → K) :=
  LinearMap.funLeft K K (fun m => -m) ∘ₗ extendSeq

/-- A reflected polynomial acts on a reflected sequence as the polynomial on the sequence. -/
theorem aeval_reflect_reflectSeq {Q : K[X]} {N : ℕ} (hQ : Q.natDegree ≤ N) (F : PowerSeries K)
    (m : ℤ) :
    aeval shiftSeq (Q.reflect N) (reflectSeq F) m = aeval shiftSeq Q (extendSeq F) (N - m) := by
  have hpow : ∀ (j : ℕ) (s : ℤ → K) (m : ℤ), (shiftSeq ^ j) s m = s (m - j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro s m
      rw [pow_succ, Module.End.mul_apply, ih]
      simp [shiftSeq, sub_sub]
  have hR : (Q.reflect N).natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    rw [coeff_reflect, revAt_eq_self_of_lt hj]
    exact coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hj)
  rw [aeval_eq_sum_range' hR, aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hpow]
  conv_lhs => rw [← Finset.sum_range_reflect _ (N + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show N + 1 - 1 - j = N - j by omega, coeff_reflect, revAt_le (Nat.sub_le _ _),
    show N - (N - j) = j by omega]
  change Q.coeff j * extendSeq F (-(m - ((N - j : ℕ) : ℤ))) = _
  rw [show -(m - ((N - j : ℕ) : ℤ)) = N - m - j by omega]

/-- **The highest weight is natural.**  If `e` kills a nonzero vector `v` of weight `q^N`, some
power of `f` kills it, `q` is not a root of unity and `e`, `f`, `k`, `k'` satisfy the relations of
`U_q(sl 2)`, then `N` is natural, `f^N` does not kill `v` and `f^(N+1)` does. -/
theorem exists_natCast_eq_of_pow_apply_eq_zero {V : Type*} [AddCommGroup V] [Module K V] {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {e f k k' : Module.End K V}
    (hkf : k * f = (q ^ 2)⁻¹ • (f * k)) (hk : k' * k = 1)
    (hef : e * f - f * e = (q - q⁻¹)⁻¹ • (k - k'))
    {v : V} (hv : v ≠ 0) {N : ℤ} (hev : e v = 0) (hkv : k v = q ^ N • v)
    (hex : ∃ r, (f ^ r) v = 0) :
    ∃ m : ℕ, (m : ℤ) = N ∧ (f ^ m) v ≠ 0 ∧ ∀ r, m < r → (f ^ r) v = 0 := by
  set x := q ^ N
  set b := (q ^ 2)⁻¹ with hb
  have hx : x ≠ 0 := zpow_ne_zero _ hq0
  have hb0 : b ≠ 0 := inv_ne_zero (pow_ne_zero 2 hq0)
  have hzpow : ∀ z : ℤ, q ^ z = 1 → z = 0 := fun z hz => by
    by_contra h0
    rcases Int.natAbs_eq z with h | h
    · exact hq z.natAbs (by omega) (by rwa [h, zpow_natCast] at hz)
    · exact hq z.natAbs (by omega) (by rwa [h, zpow_neg, zpow_natCast, inv_eq_one] at hz)
  have hbr : ∀ r : ℕ, b ^ r = q ^ (-2 * (r : ℤ)) := fun r => by
    rw [hb, neg_mul, zpow_neg, inv_pow, ← pow_mul, ← zpow_natCast q (2 * r)]
    norm_cast
  have hk' : ∀ r : ℕ, k ((f ^ r) v) = (x * b ^ r) • (f ^ r) v := fun r => by
    induction r with
    | zero => simpa using hkv
    | succ r ih =>
      rw [pow_succ' f, Module.End.mul_apply, ← Module.End.mul_apply k, hkf, LinearMap.smul_apply,
        Module.End.mul_apply, ih, map_smul, smul_smul, pow_succ b]
      congr 1
      ring
  have hk'' : ∀ r : ℕ, k' ((f ^ r) v) = (x * b ^ r)⁻¹ • (f ^ r) v := fun r => by
    have h := congrArg k' (hk' r)
    rw [← Module.End.mul_apply, hk, Module.End.one_apply, map_smul] at h
    rw [eq_inv_smul_iff₀ (mul_ne_zero hx (pow_ne_zero r hb0)), ← h]
  have hcomm : ∀ r : ℕ, e ((f ^ (r + 1)) v) =
      ((q - q⁻¹)⁻¹ * (x * geom b (r + 1) - x⁻¹ * geom (q ^ 2) (r + 1))) • (f ^ r) v := by
    intro r
    induction r with
    | zero =>
      have h := LinearMap.congr_fun hef v
      have h0 := hk'' 0
      simp only [pow_zero, Module.End.one_apply, mul_one] at h0
      simpa [geom, hev, hkv, h0, smul_smul, ← sub_smul, mul_sub] using h
    | succ r ih =>
      have h := LinearMap.congr_fun hef ((f ^ (r + 1)) v)
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ih, map_smul,
        LinearMap.smul_apply, LinearMap.sub_apply, hk', hk'', ← Module.End.mul_apply f, ← pow_succ',
        ← Module.End.mul_apply f, ← pow_succ', sub_eq_iff_eq_add, ← sub_smul, smul_smul,
        ← add_smul] at h
      rw [h, geom_succ b (r + 1), geom_succ (q ^ 2) (r + 1), hb, inv_pow (q ^ 2)]
      congr 1
      field_simp
      ring
  classical
  have hspec := Nat.find_spec hex
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0] at hspec
    exact hv (by simpa using hspec)
  rw [hm] at hspec
  have hmne : (f ^ m) v ≠ 0 := Nat.find_min hex (by omega)
  have hc0 := hcomm m
  rw [hspec, map_zero] at hc0
  have hc1 := (smul_eq_zero.1 hc0.symm).resolve_right hmne
  have hq1 : q - q⁻¹ ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    exact hq 2 (by omega) (by nth_rewrite 1 [sq, h]; exact inv_mul_cancel₀ hq0)
  rw [geom_eq_pow_mul (mul_inv_cancel₀ (pow_ne_zero 2 hq0)) m, ← hb] at hc1
  have hgb : geom b (m + 1) ≠ 0 := fun h => by
    have h1 := geom_sum_mul b (m + 1)
    rw [geom] at h
    rw [h, zero_mul, eq_comm, sub_eq_zero, hbr] at h1
    have := hzpow _ h1
    omega
  have hc2 : x * x = (q ^ 2) ^ m := by
    have : (x - x⁻¹ * (q ^ 2) ^ m) * geom b (m + 1) = 0 := by
      rw [← (mul_eq_zero.1 hc1).resolve_left (inv_ne_zero hq1)]
      ring
    have h := (mul_eq_zero.1 this).resolve_right hgb
    field_simp at h
    linear_combination h
  refine ⟨m, ?_, hmne, fun r hr => ?_⟩
  · have h1 : q ^ (N + N - (2 * m : ℕ)) = 1 := by
      rw [zpow_sub₀ hq0, zpow_add₀ hq0, zpow_natCast, pow_mul, ← hc2,
        div_self (mul_ne_zero hx hx)]
    have := hzpow _ h1
    omega
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hr
    rw [show m + s + 1 = s + (m + 1) by omega, pow_add, Module.End.mul_apply, hspec, map_zero]

section Recurrence

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A sequence read off by a linear form from vectors that an endomorphism of a finite-dimensional
space shifts down satisfies a linear recurrence. -/
theorem exists_shift_annihilator (A : Module.End K V) (w : ℤ → V) (hA : ∀ m, w (m - 1) = A (w m))
    (L : V →ₗ[K] K) :
    ∃ D : K[X], D ≠ 0 ∧ aeval shiftSeq D (fun m => L (w m)) = 0 := by
  have key : ∀ (D : K[X]) (m : ℤ),
      aeval shiftSeq D (fun m => L (w m)) m = L (aeval A D (w m)) := by
    intro D
    induction D using Polynomial.induction_on' with
    | add P Q hP hQ => intro m; simp [hP, hQ]
    | monomial n a =>
      intro m
      simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
        Pi.smul_apply]
      congr 1
      induction n generalizing m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← hA]
        exact ih (m - 1)
  refine ⟨minpoly K A, minpoly.ne_zero (Algebra.IsIntegral.isIntegral A), funext fun m => ?_⟩
  rw [key, minpoly.aeval, LinearMap.zero_apply, map_zero]
  rfl

/-- **The highest weight is natural.**  If `e` kills a nonzero vector `v` of weight `q^N` of a
finite-dimensional space, `q` not being a root of unity, and `e`, `f`, `k`, `k'` satisfy the
relations of `U_q(sl 2)`, then `N` is natural and `f^(N+1)` kills `v`. -/
theorem exists_natCast_eq_and_pow_succ_eq_zero {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {e f k k' : Module.End K V}
    (hkf : k * f = (q ^ 2)⁻¹ • (f * k)) (hk : k' * k = 1)
    (hef : e * f - f * e = (q - q⁻¹)⁻¹ • (k - k'))
    {v : V} (hv : v ≠ 0) {N : ℤ} (hev : e v = 0) (hkv : k v = q ^ N • v) :
    ∃ m : ℕ, (m : ℤ) = N ∧ ∀ r, m < r → (f ^ r) v = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, (f ^ r) v = 0 := by
    by_contra hne
    push Not at hne
    have hb : (q ^ 2)⁻¹ = q ^ (-2 : ℤ) := by simp [zpow_neg, zpow_ofNat]
    have hk' : ∀ r : ℕ, k ((f ^ r) v) = q ^ (N - 2 * r) • (f ^ r) v := fun r => by
      induction r with
      | zero => simpa using hkv
      | succ r ih =>
        rw [pow_succ' f, Module.End.mul_apply, ← Module.End.mul_apply k, hkf, LinearMap.smul_apply,
          Module.End.mul_apply, ih, map_smul, smul_smul, hb, ← zpow_add₀ hq0]
        congr 2
        push_cast
        ring
    refine Set.infinite_range_of_injective (f := fun r : ℕ => q ^ (N - 2 * (r : ℤ)))
      (fun r r' h => ?_) ((Module.End.finite_hasEigenvalue k).subset ?_)
    · by_contra hne'
      have h1 : q ^ ((N - 2 * (r : ℤ)) - (N - 2 * r')) = 1 := by
        rw [zpow_sub₀ hq0, show q ^ (N - 2 * (r : ℤ)) = q ^ (N - 2 * (r' : ℤ)) from h,
          div_self (zpow_ne_zero _ hq0)]
      rcases Int.natAbs_eq ((N - 2 * (r : ℤ)) - (N - 2 * r')) with h' | h'
      · rw [h', zpow_natCast] at h1
        exact hq _ (by omega) h1
      · rw [h', zpow_neg, zpow_natCast, inv_eq_one] at h1
        exact hq _ (by omega) h1
    · rintro _ ⟨r, rfl⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (hk' r), hne r⟩
  obtain ⟨m, hm, -, h⟩ :=
    exists_natCast_eq_of_pow_apply_eq_zero hq0 hq hkf hk hef hv hev hkv ⟨r, hr⟩
  exact ⟨m, hm, h⟩

end Recurrence

/-- Two solutions of `P(b u) / P(u)` with the same value, one of them with constant term one, are
proportional. -/
theorem eq_smul_of_mul_comp_eq {b : K} (hb : ∀ n : ℕ, n ≠ 0 → b ^ n ≠ 1) {P R : K[X]}
    (hP : P.coeff 0 = 1)
    (h : R * P.comp (C b * X) = P * R.comp (C b * X)) : R = R.coeff 0 • P := by
  rw [← sub_eq_zero]
  set F := R - R.coeff 0 • P with hF
  by_contra hF0
  have hFP : F * P.comp (C b * X) = P * F.comp (C b * X) := by
    simp only [hF, sub_comp, smul_comp, sub_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm]
  set j := F.natTrailingDegree
  have hj : j ≠ 0 := fun hj0 => by
    have := mt trailingCoeff_eq_zero.1 hF0
    rw [trailingCoeff, show F.natTrailingDegree = 0 from hj0] at this
    simp [hF, hP] at this
  have hlow : ∀ i < j, F.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hc := congrArg (fun p : K[X] => p.coeff j) hFP
  simp only [coeff_mul] at hc
  rw [Finset.sum_eq_single (j, 0), Finset.sum_eq_single (0, j)] at hc
  · simp [hP] at hc
    have hFj : F.coeff j ≠ 0 := mt trailingCoeff_eq_zero.1 hF0
    exact hb j hj (mul_left_cancel₀ hFj (by rw [mul_one]; exact hc.symm))
  · rintro ⟨a, c⟩ hac hne
    rw [Finset.mem_antidiagonal] at hac
    have : c < j := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact absurd (by simp_all) hne
      · omega
    simp [comp_C_mul_X_coeff, hlow c this]
  · simp
  · rintro ⟨a, c⟩ hac hne
    rw [Finset.mem_antidiagonal] at hac
    have : a < j := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact absurd (by simp_all) hne
      · omega
    simp [hlow a this]
  · simp

/-- Rescaling the series of a polynomial is composing the polynomial with `b X`. -/
theorem rescale_coe (b : K) (P : K[X]) :
    PowerSeries.rescale b (P : PowerSeries K) = ((P.comp (C b * X) : K[X]) : PowerSeries K) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe, comp_C_mul_X_coeff,
    mul_comm]

/-- **The Drinfeld polynomial.**  From the polynomials `P` and `Q` of the two sides and a linear
recurrence for `Ψ⁺ - Ψ⁻`, there is a monic polynomial `R` of degree `N` with nonzero constant term
such that the two series are the expansions at `0` and at infinity of
`q^N R(q⁻² u) / R(u)`. -/
theorem exists_monic_drinfeld {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {N : ℕ}
    {Ψ Ψm : ℕ → K} {P Q : K[X]} (hP0 : P.coeff 0 = 1) (hQd : Q.natDegree ≤ N)
    (hQ0 : Q.coeff 0 = 1)
    (hP : PowerSeries.mk Ψ * (P : PowerSeries K) =
      PowerSeries.C (q ^ N) * PowerSeries.rescale (q ^ 2)⁻¹ (P : PowerSeries K))
    (hQ : PowerSeries.mk Ψm * (Q : PowerSeries K) =
      PowerSeries.C (q ^ N)⁻¹ * PowerSeries.rescale (q ^ 2) (Q : PowerSeries K))
    {D : K[X]} (hD : D ≠ 0)
    (hrec : aeval shiftSeq D
      (extendSeq (PowerSeries.mk Ψ) - reflectSeq (PowerSeries.mk Ψm)) = 0) :
    ∃ R : K[X], R.Monic ∧ R.natDegree = N ∧ R.coeff 0 ≠ 0 ∧
      PowerSeries.mk Ψ * (R : PowerSeries K) =
        PowerSeries.C (q ^ N) * PowerSeries.rescale (q ^ 2)⁻¹ (R : PowerSeries K) ∧
      PowerSeries.mk Ψm * (R.reflect N : PowerSeries K) =
        PowerSeries.C (q ^ N)⁻¹ * PowerSeries.rescale (q ^ 2) (R.reflect N : PowerSeries K) := by
  set b := (q ^ 2)⁻¹ with hb
  set R := Q.reflect N with hR
  have hbpow : ∀ n : ℕ, n ≠ 0 → b ^ n ≠ 1 := fun n hn h => hq (2 * n) (by omega) <| by
    rwa [hb, inv_pow, inv_eq_one, ← pow_mul] at h
  have hRd : R.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [hR, coeff_reflect, revAt_eq_self_of_lt hj]
    exact coeff_eq_zero_of_natDegree_lt (hQd.trans_lt hj)
  have hRN : R.coeff N = 1 := by rw [hR, coeff_reflect, revAt_le le_rfl, Nat.sub_self, hQ0]
  have hplus : aeval shiftSeq P (extendSeq (PowerSeries.mk Ψ)) =
      extendSeq ((C (q ^ N) * P.comp (C b * X) : K[X]) : PowerSeries K) := by
    rw [aeval_shiftSeq_extendSeq, mul_comm, hP, Polynomial.coe_mul, Polynomial.coe_C, rescale_coe]
  have hminus : aeval shiftSeq R (reflectSeq (PowerSeries.mk Ψm)) =
      extendSeq ((C (q ^ N) * R.comp (C b * X) : K[X]) : PowerSeries K) := by
    funext m
    rw [hR, aeval_reflect_reflectSeq hQd, aeval_shiftSeq_extendSeq, mul_comm _ (PowerSeries.mk Ψm),
      hQ]
    rcases lt_or_ge m 0 with hm | hm
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (N : ℤ) - m = n := ⟨((N : ℤ) - m).toNat, by omega⟩
      rw [extendSeq_of_neg _ hm, hn, extendSeq_natCast]
      simp [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n by omega)]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
      rw [extendSeq_natCast, Polynomial.coeff_coe, coeff_C_mul, comp_C_mul_X_coeff, coeff_reflect]
      rcases le_or_gt n N with hn | hn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show ((n + k : ℕ) : ℤ) - n = (k : ℕ) by omega, extendSeq_natCast,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, Polynomial.coeff_coe,
          revAt_le hn, Nat.add_sub_cancel_left, hb, pow_add q n k, inv_pow, ← pow_mul, ← pow_mul]
        field_simp
        ring
      · rw [extendSeq_of_neg _ (by omega), revAt_eq_self_of_lt hn,
          coeff_eq_zero_of_natDegree_lt (hQd.trans_lt hn), zero_mul, mul_zero]
  have hcross : R * P.comp (C b * X) = P * R.comp (C b * X) := by
    have h0 := congrArg (aeval shiftSeq (P * R)) hrec
    rw [← Module.End.mul_apply, ← map_mul, mul_comm (P * R) D, map_mul, Module.End.mul_apply,
      map_sub, map_zero] at h0
    nth_rewrite 1 [mul_comm P R] at h0
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hplus, hminus,
      aeval_shiftSeq_extendSeq, aeval_shiftSeq_extendSeq, ← map_sub, aeval_shiftSeq_extendSeq] at h0
    have h1 : D * (R * (C (q ^ N) * P.comp (C b * X)) - P * (C (q ^ N) * R.comp (C b * X))) = 0 :=
      Polynomial.ext fun n => by
        have h2 := congrFun h0 (n : ℤ)
        rw [extendSeq_natCast, Pi.zero_apply] at h2
        rwa [← Polynomial.coeff_coe, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_mul R,
          Polynomial.coe_mul P, coeff_zero]
    have h2 := (mul_eq_zero.1 h1).resolve_left hD
    rw [mul_left_comm R, mul_left_comm P, ← mul_sub, mul_eq_zero, sub_eq_zero] at h2
    exact h2.resolve_left (C_ne_zero.2 (pow_ne_zero _ hq0))
  have hRP := eq_smul_of_mul_comp_eq hbpow hP0 hcross
  have hR0 : R.coeff 0 ≠ 0 := fun h => by
    rw [hRP, h, zero_smul, coeff_zero] at hRN
    exact zero_ne_one hRN
  have hdeg : R.natDegree = N :=
    le_antisymm hRd (le_natDegree_of_ne_zero (hRN ▸ one_ne_zero))
  refine ⟨R, by rw [Monic, leadingCoeff, hdeg, hRN], hdeg, hR0, ?_, ?_⟩
  · nth_rewrite 1 2 [hRP]
    simp only [rescale_coe, smul_comp]
    rw [smul_eq_C_mul, smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C,
      ← rescale_coe, mul_left_comm, hP, mul_left_comm]
  · rwa [hR, reflect_reflect]

/-- The monic polynomial with nonzero constant term that gives a series as
`q^(deg R) R(q⁻² u) / R(u)` is unique. -/
theorem monic_drinfeld_unique {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {Ψ : PowerSeries K} {R R' : K[X]} (hR : R.Monic) (hR' : R'.Monic) (h0 : R.coeff 0 ≠ 0)
    (h0' : R'.coeff 0 ≠ 0)
    (h : Ψ * (R : PowerSeries K) = PowerSeries.C (q ^ R.natDegree) *
      PowerSeries.rescale (q ^ 2)⁻¹ (R : PowerSeries K))
    (h' : Ψ * (R' : PowerSeries K) = PowerSeries.C (q ^ R'.natDegree) *
      PowerSeries.rescale (q ^ 2)⁻¹ (R' : PowerSeries K)) : R = R' := by
  have e : R' * (C (q ^ R.natDegree) * R.comp (C (q ^ 2)⁻¹ * X)) =
      R * (C (q ^ R'.natDegree) * R'.comp (C (q ^ 2)⁻¹ * X)) := by
    apply Polynomial.coe_inj.1
    simp only [Polynomial.coe_mul, Polynomial.coe_C, ← rescale_coe, ← h, ← h']
    ring
  have hd : q ^ R.natDegree = q ^ R'.natDegree := by
    have := congrArg (fun p : K[X] => p.coeff 0) e
    simp only [mul_coeff_zero, coeff_C_zero, comp_C_mul_X_coeff, pow_zero, mul_one] at this
    exact mul_right_cancel₀ (mul_ne_zero h0 h0') (by linear_combination this)
  rw [hd, mul_left_comm R', mul_left_comm R, mul_eq_mul_left_iff] at e
  have e' := e.resolve_right (C_ne_zero.2 (pow_ne_zero _ hq0))
  have key := eq_smul_of_mul_comp_eq (b := (q ^ 2)⁻¹)
    (fun n hn hh => hq (2 * n) (by omega) (by rwa [inv_pow, inv_eq_one, ← pow_mul] at hh))
    (P := (R.coeff 0)⁻¹ • R) (R := R') (by simp [h0])
    (by rw [smul_comp, mul_smul_comm, smul_mul_assoc, e'])
  rw [smul_smul] at key
  have hlc : R'.leadingCoeff = R'.coeff 0 * (R.coeff 0)⁻¹ * R.leadingCoeff := by
    rw [key, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]
    simp [h0]
  rw [hR.leadingCoeff, hR'.leadingCoeff, mul_one] at hlc
  rw [key, ← hlc, one_smul]

end QuantumLoop

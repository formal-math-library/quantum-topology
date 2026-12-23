/-
Stein's lemma for formal Gaussian moments, and bounds on the series that have moments.
-/
import Canon.Lemmas.WRT.FormalGauss
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Stein's lemma for formal Gaussian moments

For a series of polynomials and a colour `i`, the moments of `ħ n_i R` are `c_i` times those of
`∂ R / ∂ n_i`, whatever the series.  Bounds on the degrees of the monomials, preserved by
products and by operators on the coefficients, decide whether moments may be added.

## Main definitions and results

* `FormalGauss.mapCoeff`
* `FormalGauss.HasDegreeLE`, `FormalGauss.IsBounded`
* `FormalGauss.isSummable_iff`
* `FormalGauss.moments_X_mul_C_X_mul`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ : Type*} {K : Type*} [Field K]

/-- A linear operator on polynomials applied to every coefficient of a series. -/
def mapCoeff (φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K) :
    PowerSeries (MvPolynomial σ K) →+ PowerSeries (MvPolynomial σ K) where
  toFun R := PowerSeries.mk fun d => φ (PowerSeries.coeff d R)
  map_zero' := by ext; simp
  map_add' R S := by ext; simp

/-- The coefficients of `mapCoeff φ R` are the images under `φ` of those of `R`. -/
@[simp]
theorem coeff_mapCoeff (φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K) (d : ℕ)
    (R : PowerSeries (MvPolynomial σ K)) :
    PowerSeries.coeff d (mapCoeff φ R) = φ (PowerSeries.coeff d R) := by
  simp [mapCoeff]

/-- An operator on the coefficients of a monomial series. -/
theorem mapCoeff_monomial (φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K) (d : ℕ)
    (p : MvPolynomial σ K) :
    mapCoeff φ (PowerSeries.monomial d p) = PowerSeries.monomial d (φ p) := by
  ext1 n
  simp only [coeff_mapCoeff, PowerSeries.coeff_monomial, apply_ite φ, map_zero]

/-- The product rule for the derivative of the coefficients. -/
theorem mapCoeff_pderiv_mul (i : σ) (R S : PowerSeries (MvPolynomial σ K)) :
    mapCoeff (pderiv i).toLinearMap (R * S) =
      mapCoeff (pderiv i).toLinearMap R * S + R * mapCoeff (pderiv i).toLinearMap S := by
  ext1 d
  simp only [coeff_mapCoeff, map_add, PowerSeries.coeff_mul, map_sum, ← sum_add_distrib,
    Derivation.coeFn_coe, pderiv_mul]

/-- A series without the variable `i` has derivative zero. -/
theorem mapCoeff_pderiv_map_C (i : σ) (s : PowerSeries K) :
    mapCoeff (pderiv i).toLinearMap (PowerSeries.map (MvPolynomial.C : K →+* MvPolynomial σ K) s) =
      0 := by
  ext1 d
  simp

/-- The derivative of a constant series. -/
theorem mapCoeff_pderiv_C (i : σ) (p : MvPolynomial σ K) :
    mapCoeff (pderiv i).toLinearMap (PowerSeries.C p) = PowerSeries.C (pderiv i p) := by
  rw [← PowerSeries.monomial_zero_eq_C_apply, mapCoeff_monomial,
    PowerSeries.monomial_zero_eq_C_apply]
  rfl

/-- The chain rule for an exponential `exp (ħ p)`. -/
theorem mapCoeff_pderiv_rescale_exp [CharZero K] (i : σ) (p : MvPolynomial σ K) :
    mapCoeff (pderiv i).toLinearMap (PowerSeries.rescale p (PowerSeries.exp (MvPolynomial σ K))) =
      PowerSeries.X * (PowerSeries.C (pderiv i p) *
        PowerSeries.rescale p (PowerSeries.exp (MvPolynomial σ K))) := by
  ext1 d
  rcases d with _ | d
  · simp
  · rw [coeff_mapCoeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, IsScalarTower.algebraMap_apply ℚ K (MvPolynomial σ K),
      IsScalarTower.algebraMap_apply ℚ K (MvPolynomial σ K), MvPolynomial.algebraMap_eq,
      Derivation.coeFn_coe, pderiv_mul, pderiv_C, mul_zero, add_zero, pderiv_pow,
      Nat.add_sub_cancel]
    rw [show ((d + 1 : ℕ) : MvPolynomial σ K) = MvPolynomial.C ((d + 1 : ℕ) : K) by simp]
    have h : ((d + 1 : ℕ) : K) * algebraMap ℚ K (1 / (d + 1).factorial) =
        algebraMap ℚ K (1 / d.factorial) := by
      rw [← map_natCast (algebraMap ℚ K), ← map_mul, Nat.factorial_succ]
      congr 1
      have : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero d)
      push_cast at this ⊢
      field_simp
    rw [← h, map_mul MvPolynomial.C]
    ring

/-- Every monomial at `ħ ^ d` has degree at most `2 d + k`. -/
def HasDegreeLE (k : ℤ) (R : PowerSeries (MvPolynomial σ K)) : Prop :=
  ∀ d e, (PowerSeries.coeff d R).coeff e ≠ 0 → (e.degree : ℤ) ≤ 2 * d + k

/-- At every bound on the excess `2 d - degree`, the degrees are bounded. -/
def IsBounded (R : PowerSeries (MvPolynomial σ K)) : Prop :=
  ∀ N, ∃ D, ∀ d e, (PowerSeries.coeff d R).coeff e ≠ 0 → 2 * d ≤ e.degree + N → e.degree ≤ D

variable {k l : ℤ} {R S A : PowerSeries (MvPolynomial σ K)}

/-- A degree bound holds for a sum when it holds for both summands. -/
theorem HasDegreeLE.add (h : HasDegreeLE k R) (h' : HasDegreeLE k S) : HasDegreeLE k (R + S) :=
  fun d e he => by
    rw [map_add, MvPolynomial.coeff_add] at he
    rcases ne_or_eq ((PowerSeries.coeff d R).coeff e) 0 with h1 | h1
    · exact h d e h1
    · exact h' d e (by simpa [h1] using he)

/-- A sum of two bounded series is bounded. -/
theorem IsBounded.add (h : IsBounded R) (h' : IsBounded S) : IsBounded (R + S) := fun N => by
  obtain ⟨D, hD⟩ := h N
  obtain ⟨D', hD'⟩ := h' N
  refine ⟨max D D', fun d e he hde => ?_⟩
  rw [map_add, MvPolynomial.coeff_add] at he
  rcases ne_or_eq ((PowerSeries.coeff d R).coeff e) 0 with h1 | h1
  · exact (hD d e h1 hde).trans (le_max_left _ _)
  · exact (hD' d e (by simpa [h1] using he) hde).trans (le_max_right _ _)

/-- A product adds the bounds on the degree. -/
theorem HasDegreeLE.mul (h : HasDegreeLE k R) (h' : HasDegreeLE l S) :
    HasDegreeLE (k + l) (R * S) := fun d e he => by
  classical
  rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at he
  obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨u, v⟩, huv, hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h1 := h a u (left_ne_zero_of_mul hne')
  have h2 := h' b v (right_ne_zero_of_mul hne')
  rw [HasAntidiagonal.mem_antidiagonal] at hab huv
  rw [← huv, map_add]
  simp only at hab h1 h2 ⊢
  push_cast
  omega

/-- A factor whose monomials at `ħ ^ d` have degree at most `d + a` keeps boundedness. -/
theorem IsBounded.mul_left {a : ℕ}
    (hA : ∀ d e, (PowerSeries.coeff d A).coeff e ≠ 0 → e.degree ≤ d + a)
    (hdeg : HasDegreeLE k R) (h : IsBounded R) : IsBounded (A * R) := fun N => by
  classical
  obtain ⟨D, hD⟩ := h (N + a)
  refine ⟨N + k.toNat + 2 * a + D, fun d e he hde => ?_⟩
  rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at he
  obtain ⟨⟨p, q⟩, hpq, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨u, v⟩, huv, hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h1 := hA p u (left_ne_zero_of_mul hne')
  have h2 := hdeg q v (right_ne_zero_of_mul hne')
  rw [HasAntidiagonal.mem_antidiagonal] at hpq huv
  rw [← huv, map_add] at hde ⊢
  simp only at hpq h1 h2 hde ⊢
  have h3 := hD q v (right_ne_zero_of_mul hne') (by omega)
  omega

/-- An operator that does not raise the degree by more than `-j` moves the bound on the degree. -/
theorem HasDegreeLE.mapCoeff (h : HasDegreeLE k R) {φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    {j : ℕ} (hφ : ∀ p e, (φ p).coeff e ≠ 0 → ∃ e', p.coeff e' ≠ 0 ∧ e.degree + j ≤ e'.degree) :
    HasDegreeLE (k - j) (mapCoeff φ R) := fun d e he => by
  rw [coeff_mapCoeff] at he
  obtain ⟨e', he', hle⟩ := hφ _ _ he
  have := h d e' he'
  omega

/-- An operator that does not raise the degree keeps boundedness. -/
theorem IsBounded.mapCoeff (h : IsBounded R) {φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hφ : ∀ p e, (φ p).coeff e ≠ 0 → ∃ e', p.coeff e' ≠ 0 ∧ e.degree ≤ e'.degree) :
    IsBounded (mapCoeff φ R) := fun N => by
  obtain ⟨D, hD⟩ := h N
  refine ⟨D, fun d e he hde => ?_⟩
  rw [coeff_mapCoeff] at he
  obtain ⟨e', he', hle⟩ := hφ _ _ he
  exact hle.trans (hD d e' he' (by omega))

/-- The derivative lowers the degree. -/
theorem degree_le_of_coeff_pderiv (i : σ) (p : MvPolynomial σ K) (e : σ →₀ ℕ)
    (he : ((pderiv i).toLinearMap p).coeff e ≠ 0) :
    ∃ e', p.coeff e' ≠ 0 ∧ e.degree + 1 ≤ e'.degree := by
  classical
  rw [Derivation.coeFn_coe, MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum] at he
  obtain ⟨e', he', hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [pderiv_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hee
  · refine ⟨e', MvPolynomial.mem_support_iff.1 he', ?_⟩
    have hi : 1 ≤ e' i := Nat.one_le_iff_ne_zero.2 fun h0 => hne (by simp [h0])
    rw [← hee, ← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi), map_add]
    simp
  · exact absurd rfl hne

/-- The moments exist exactly for bounded series whose monomials at `ħ ^ d` have degree at most
`2 d`. -/
theorem isSummable_iff : IsSummable R ↔ HasDegreeLE 0 R ∧ IsBounded R := by
  refine ⟨fun h => ⟨fun d e he => ?_, fun N => ?_⟩, fun ⟨h, h'⟩ => ⟨fun d e he => ?_, fun N => ?_⟩⟩
  · have := h.1 d e he
    omega
  · choose D hD using h.2
    refine ⟨∑ n ∈ range (N + 1), D n, fun d e he hde => ?_⟩
    have := h.1 d e he
    refine (hD (d - e.degree / 2) e (by rwa [show d - e.degree / 2 + e.degree / 2 = d by omega])).trans
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))
  · have := h d e he
    omega
  · obtain ⟨D, hD⟩ := h' (2 * N)
    exact ⟨D, fun e he => hD _ e he (by omega)⟩

/-- A sum of two summable series is summable. -/
theorem IsSummable.add (h : IsSummable R) (h' : IsSummable S) : IsSummable (R + S) :=
  isSummable_iff.2 ⟨(isSummable_iff.1 h).1.add (isSummable_iff.1 h').1,
    (isSummable_iff.1 h).2.add (isSummable_iff.1 h').2⟩

/-- The zero series is summable. -/
theorem isSummable_zero : IsSummable (0 : PowerSeries (MvPolynomial σ K)) :=
  ⟨fun d e he => absurd (by simp) he, fun N => ⟨0, fun e he => absurd (by simp) he⟩⟩

/-- A finite sum of summable series is summable. -/
theorem IsSummable.sum {ι : Type*} {s : Finset ι} {F : ι → PowerSeries (MvPolynomial σ K)}
    (h : ∀ i ∈ s, IsSummable (F i)) : IsSummable (∑ i ∈ s, F i) :=
  sum_induction _ IsSummable (fun _ _ => IsSummable.add) isSummable_zero h

/-- A bounded factor keeps summability. -/
theorem IsSummable.mul_left {a : ℕ} (h : IsSummable R) (hA : HasDegreeLE 0 A)
    (hA' : ∀ d e, (PowerSeries.coeff d A).coeff e ≠ 0 → e.degree ≤ d + a) :
    IsSummable (A * R) :=
  isSummable_iff.2 ⟨by simpa using hA.mul (isSummable_iff.1 h).1,
    IsBounded.mul_left hA' (isSummable_iff.1 h).1 (isSummable_iff.1 h).2⟩

/-- A product with a series of exponential type keeps summability. -/
theorem IsSummable.expType_mul (h : IsSummable R) (hA : IsExpType A) : IsSummable (A * R) :=
  h.mul_left (a := 0) (fun d e he => by have := hA d e he; omega) fun d e he => hA d e he

/-- A scalar factor keeps summability. -/
theorem IsSummable.C_mul (h : IsSummable R) (r : K) :
    IsSummable (PowerSeries.C (MvPolynomial.C r) * R) :=
  h.expType_mul fun d e he => by
    classical
    rw [PowerSeries.coeff_C] at he
    split_ifs at he with hd
    · rw [MvPolynomial.coeff_C] at he
      split_ifs at he with h0
      · simp [← h0, hd]
      · exact absurd rfl he
    · exact absurd (by simp) he

variable [Fintype σ] {c : σ → K}

/-- The moments of a finite sum of summable series are the sums of their moments. -/
theorem moments_sum {ι : Type*} {s : Finset ι} {F : ι → PowerSeries (MvPolynomial σ K)}
    (h : ∀ i ∈ s, IsSummable (F i)) :
    moments c (∑ i ∈ s, F i) = ∑ i ∈ s, moments c (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, moments_add (h i (mem_insert_self i s))
      (IsSummable.sum fun j hj => h j (mem_insert_of_mem hj)),
      ih fun j hj => h j (mem_insert_of_mem hj)]

/-- A scalar comes out of the moments. -/
theorem moments_C_mul (h : IsSummable R) (r : K) :
    moments c (PowerSeries.C (MvPolynomial.C r) * R) = PowerSeries.C r * moments c R := by
  rw [← PowerSeries.map_C, moments_map_C_mul h]

/-- A power of `ħ` comes out of the moments. -/
theorem moments_X_pow_mul (h : IsSummable R) (j : ℕ) :
    moments c (PowerSeries.X ^ j * R) = PowerSeries.X ^ j * moments c R := by
  have := moments_map_C_mul (c := c) h (PowerSeries.X ^ j)
  rwa [map_pow, PowerSeries.map_X] at this

/-- The moment of an odd exponent vanishes. -/
theorem pairing_eq_zero {e : σ →₀ ℕ} {i : σ} (h : ¬ Even (e i)) : pairing c e = 0 :=
  prod_eq_zero (mem_univ i) (if_neg h)

/-- The recursion of the moments of monomials. -/
theorem pairing_add_two [CharZero K] (e : σ →₀ ℕ) (i : σ) :
    pairing c (e + Finsupp.single i 2) = c i * ((e i + 1 : ℕ) : K) * pairing c e := by
  classical
  simp only [pairing]
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
  have hrest : ∀ j ∈ univ.erase i, (e + Finsupp.single i 2 : σ →₀ ℕ) j = e j := fun j hj => by
    simp [(mem_erase.1 hj).1.symm]
  rw [prod_congr rfl fun j hj => by rw [hrest j hj], ← mul_assoc]
  congr 1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.even_add, even_two,
    iff_true]
  by_cases he : Even (e i)
  · obtain ⟨j, hj⟩ := he
    rw [if_pos ⟨j, hj⟩, if_pos ⟨j, hj⟩, hj, show (j + j + 2) / 2 = j + 1 by omega,
      show (j + j) / 2 = j by omega, pow_succ, show j + j + 2 = j + j + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ j]
    have h1 : ((j.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have h2 : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    push_cast
    field_simp
    ring
  · rw [if_neg he, if_neg he, mul_zero]

/-- **Stein's lemma**: the moments of `ħ n_i R` are `c_i` times those of `∂ R / ∂ n_i`. -/
theorem moments_X_mul_C_X_mul [CharZero K] (i : σ) (R : PowerSeries (MvPolynomial σ K)) :
    moments c (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * R)) =
      PowerSeries.C (c i) * moments c (mapCoeff (pderiv i).toLinearMap R) := by
  classical
  ext N
  set g : (σ →₀ ℕ) → (σ →₀ ℕ) := fun e => e + Finsupp.single i 2 with hg
  rw [PowerSeries.coeff_C_mul, moments, moments, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    mul_finsum, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ Set.univ (Set.range g) fun e he => ?_,
    finsum_mem_range fun a b h => add_right_cancel h]
  · refine finsum_congr fun e => ?_
    have hdeg : N + (g e).degree / 2 = N + e.degree / 2 + 1 := by
      simp [g]
      omega
    have hsingle : e + Finsupp.single i 2 = Finsupp.single i 1 + (e + Finsupp.single i 1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add]
      abel
    rw [hdeg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_mapCoeff,
      pairing_add_two, Derivation.coeFn_coe]
    rw [hsingle, MvPolynomial.coeff_X_mul, coeff_pderiv]
    push_cast
    ring
  · simp only [Set.mem_univ, true_iff]
    have heven : Even (e i) := by
      by_contra h
      exact left_ne_zero_of_mul he (pairing_eq_zero h)
    have hpos : e i ≠ 0 := fun h0 => right_ne_zero_of_mul he (by
      rcases hd : N + e.degree / 2 with _ | d
      · simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul',
          if_neg (by simp [h0])])
    obtain ⟨a, ha⟩ := heven
    exact ⟨e - Finsupp.single i 2, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))⟩

end FormalGauss

end

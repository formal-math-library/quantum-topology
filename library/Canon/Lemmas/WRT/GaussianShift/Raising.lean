/-
Moments of the image of a series under an operator that raises degrees.
-/
import Canon.Lemmas.WRT.GaussianShift.Stein
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Moments of a degree-raising image of a series of low degree

When a linear map raises degrees by `g` and the polynomial at `ħ ^ d` has degree at most
`3 d / 2`, the product with a homogeneous polynomial of degree `g` and `ħ ^ g` has moments, and
the coefficient at `ħ ^ N` sees the parts of degree `2 d - 2 N` for `N ≤ d ≤ 4 N`.

## Main results

* `FormalGauss.coeff_moments_X_pow_mul_C_mul_map`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ τ : Type*} [Fintype σ] {K : Type*} [Field K]

omit [Fintype σ] in
/-- A map that raises degrees by `g` gives homogeneous images of homogeneous polynomials. -/
theorem coeff_mul_map_homogeneousComponent {g : ℕ} {G : MvPolynomial σ K}
    (hG : G.IsHomogeneous g) {Φ : MvPolynomial τ K →ₗ[K] MvPolynomial σ K}
    (hΦ : ∀ k f, MvPolynomial.IsHomogeneous f k → (Φ f).IsHomogeneous (k + g))
    (f : MvPolynomial τ K) {e : σ →₀ ℕ} {k : ℕ} (he : e.degree = k + 2 * g) :
    (G * Φ f).coeff e = (G * Φ (homogeneousComponent k f)).coeff e := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum, mul_sum, coeff_sum]
  refine sum_eq_single k (fun i _ hi => ?_) fun hk => ?_
  · refine (hG.mul (hΦ i _ (homogeneousComponent_isHomogeneous i f))).coeff_eq_zero ?_
    omega
  · rw [homogeneousComponent_eq_zero]
    · simp
    · simp only [Finset.mem_range, not_lt] at hk
      omega

omit [Fintype σ] in
/-- The terms of a degree-raising image have excess at least a quarter of their power. -/
theorem degree_bound_of_coeff_mul_map {g : ℕ} {G : MvPolynomial σ K} (hG : G.IsHomogeneous g)
    {Φ : MvPolynomial τ K →ₗ[K] MvPolynomial σ K}
    (hΦ : ∀ k f, MvPolynomial.IsHomogeneous f k → (Φ f).IsHomogeneous (k + g))
    {f : MvPolynomial τ K} {d : ℕ} (hf : f.totalDegree ≤ 3 * d / 2) {e : σ →₀ ℕ}
    (he : (G * Φ f).coeff e ≠ 0) :
    2 * g ≤ e.degree ∧ 2 * e.degree ≤ 4 * g + 3 * d := by
  classical
  rw [← sum_homogeneousComponent f, map_sum, mul_sum, coeff_sum] at he
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  have h := (hG.mul (hΦ i _ (homogeneousComponent_isHomogeneous i f))) hne
  rw [Finsupp.degree_eq_weight_one]
  simp only [mem_range] at hi
  simp only [Pi.one_def] at h ⊢
  omega

/-- **The moments of the image of a series of low degree.** -/
theorem coeff_moments_X_pow_mul_C_mul_map {g : ℕ} {G : MvPolynomial σ K} (hG : G.IsHomogeneous g)
    {Φ : MvPolynomial τ K →ₗ[K] MvPolynomial σ K}
    (hΦ : ∀ k f, MvPolynomial.IsHomogeneous f k → (Φ f).IsHomogeneous (k + g))
    {f : ℕ → MvPolynomial τ K} (hf : ∀ d, (f d).totalDegree ≤ 3 * d / 2) (c : σ → K) :
    IsSummable (PowerSeries.X ^ g * (PowerSeries.C G * PowerSeries.mk fun d => Φ (f d))) ∧
      ∀ N, PowerSeries.coeff N (moments c
          (PowerSeries.X ^ g * (PowerSeries.C G * PowerSeries.mk fun d => Φ (f d)))) =
        ∑ d ∈ Icc N (4 * N), ∑ e ∈ (G * Φ (homogeneousComponent (2 * d - 2 * N) (f d))).support,
          pairing c e * (G * Φ (homogeneousComponent (2 * d - 2 * N) (f d))).coeff e := by
  classical
  set S := PowerSeries.X ^ g * (PowerSeries.C G * PowerSeries.mk fun d => Φ (f d)) with hS
  have hcoef : ∀ D, PowerSeries.coeff D S = if g ≤ D then G * Φ (f (D - g)) else 0 := fun D => by
    rw [hS, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have hsupp : ∀ D e, (PowerSeries.coeff D S).coeff e ≠ 0 →
      g ≤ D ∧ 2 * g ≤ e.degree ∧ 2 * e.degree ≤ 4 * g + 3 * (D - g) := fun D e he => by
    rw [hcoef] at he
    split_ifs at he with hD
    · exact ⟨hD, degree_bound_of_coeff_mul_map hG hΦ (hf _) he⟩
    · exact absurd (coeff_zero _) he
  have hle : ∀ N e, (PowerSeries.coeff (N + e.degree / 2) S).coeff e ≠ 0 →
      e.degree ≤ 6 * N + 2 * g := fun N e he => by
    have := hsupp _ e he
    omega
  refine ⟨⟨fun D e he => by have := hsupp D e he; omega, fun N => ⟨_, hle N⟩⟩, fun N => ?_⟩
  rw [coeff_moments_eq (hle N)]
  set F : ℕ → MvPolynomial σ K := fun d => G * Φ (homogeneousComponent (2 * d - 2 * N) (f d))
  have hFdeg : ∀ d e, (F d).coeff e ≠ 0 → e.degree = 2 * d - 2 * N + 2 * g := fun d e he => by
    have h := (hG.mul (hΦ _ _ (homogeneousComponent_isHomogeneous (2 * d - 2 * N) (f d)))) he
    rw [Finsupp.degree_eq_weight_one]
    simp only [Pi.one_def] at h ⊢
    omega
  calc _ = ∑ e ∈ exponents σ (6 * N + 2 * g), ∑ d ∈ Icc N (4 * N),
        pairing c e * (F d).coeff e := by
        refine sum_congr rfl fun e _ => ?_
        by_cases hev : ∀ i, Even (e i)
        · obtain ⟨q, hq⟩ : Even e.degree := by
            rw [Finsupp.degree_eq_sum]
            exact even_sum _ fun i _ => hev i
          rw [hq, show (q + q) / 2 = q by omega, hcoef]
          by_cases hgq : g ≤ q
          · rw [if_pos (by omega), coeff_mul_map_homogeneousComponent hG hΦ (f _)
              (show e.degree = 2 * (q - g) + 2 * g by omega)]
            rw [sum_eq_single (N + q - g)]
            · simp only [F]
              rw [show 2 * (N + q - g) - 2 * N = 2 * (q - g) by omega]
            · intro d hd hne
              rw [mem_Icc] at hd
              by_contra h
              have := hFdeg d e (right_ne_zero_of_mul h)
              omega
            · intro hd
              rw [mem_Icc] at hd
              by_contra h
              have h1 := degree_bound_of_coeff_mul_map hG hΦ (d := N + q - g)
                (f := homogeneousComponent (2 * (N + q - g) - 2 * N) (f (N + q - g)))
                ((totalDegree_le_of_support_subset fun u hu => by
                  rw [mem_support_iff, coeff_homogeneousComponent] at hu
                  split_ifs at hu with hd
                  · exact mem_support_iff.2 hu
                  · exact absurd rfl hu).trans (hf _))
                (right_ne_zero_of_mul h)
              omega
          · have hz : ∀ d, (F d).coeff e = 0 := fun d => by
              by_contra h
              have := hFdeg d e h
              omega
            split_ifs with hgD
            · have hz' : (G * Φ (f (N + q - g))).coeff e = 0 := by
                by_contra h
                have := degree_bound_of_coeff_mul_map hG hΦ (hf _) h
                omega
              simp [hz, hz']
            · simp [hz]
        · obtain ⟨i, hi⟩ := not_forall.1 hev
          simp [pairing_eq_zero hi]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d hd => ?_
        rw [mem_Icc] at hd
        refine (sum_subset (fun e he => ?_) fun e _ he => ?_).symm
        · have := hFdeg d e (mem_support_iff.1 he)
          rw [mem_exponents]
          omega
        · rw [notMem_support_iff.1 he, mul_zero]

end FormalGauss

end

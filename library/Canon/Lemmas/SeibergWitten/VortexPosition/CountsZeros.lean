/-
Polynomials that count the zeros of functions on discs.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.ModeSize
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingZeros
import Canon.Lemmas.SeibergWitten.VortexPosition.RootsNear
import Canon.Lemmas.SeibergWitten.VortexPosition.ZeroPolynomial

/-!
# Polynomials that count zeros

The zeros of a function that is holomorphic up to a small error are counted by a polynomial. If the
function has zeros near given points then this determines the coefficients of the polynomial.

## Main definition

* `SeibergWitten.VortexPosition.CountsZeros`: the polynomial `Q` counts the zeros of `f`.

## Main results

* `SeibergWitten.VortexPosition.exists_countsZeros`: polynomials that count the zeros of a section.
* `SeibergWitten.VortexPosition.CountsZeros.exists_norm_coeff_le`: their coefficients.
-/

open Complex EmbeddedContact.Ends Metric Polynomial Set SeibergWitten.VortexEnd
open StableMappingClass.Moduli

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The coefficients of a polynomial change little with its roots. -/
theorem exists_norm_coeff_prod_sub_le (m : ℕ) (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (y y' : Fin m → ℂ) (θ : ℝ),
    (∀ i, ‖y i‖ ≤ R) → (∀ i, ‖y' i‖ ≤ R) → 0 ≤ θ → (∀ i, ‖y i - y' i‖ ≤ θ) → ∀ j,
      ‖(∏ i, (X - C (y i)) - ∏ i, (X - C (y' i))).coeff j‖ ≤ K * θ := by
  choose K hK using fun j : ℕ => ((contDiff_coeff_prod (E := Fin m → ℂ) (r := fun i y => y i)
    (fun i => contDiff_apply ℝ ℂ i) Finset.univ j).of_le (m := 1)
      (by simp)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : Fin m → ℂ) |R|)
  refine ⟨∑ j ∈ Finset.range (m + 1), K j, by positivity, fun y y' θ hy hy' hθ h j => ?_⟩
  have hR {y : Fin m → ℂ} (hy : ∀ i, ‖y i‖ ≤ R) : y ∈ closedBall 0 |R| :=
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i =>
      (hy i).trans (le_abs_self R))
  rcases le_or_gt j m with hj | hj
  · rw [coeff_sub]
    refine ((hK j).norm_sub_le (hR hy) (hR hy')).trans (mul_le_mul ?_
      ((pi_norm_le_iff_of_nonneg hθ).2 h) (norm_nonneg _) (by positivity))
    exact Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · have h1 (y : Fin m → ℂ) : (∏ i, (X - C (y i))).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa using hj)
    rw [coeff_sub, h1, h1, sub_zero, norm_zero]
    positivity

/-- The monic polynomial `Q` of degree `m` counts the zeros of the function `f` on the disc of
radius `d`, up to errors of size `x`. -/
structure CountsZeros (f : ℂ → ℂ) (d x : ℝ) (m : ℕ) (Q : ℂ[X]) : Prop where
  monic : Q.Monic
  natDegree_eq : Q.natDegree = m
  continuousOn : ContinuousOn f (ball 0 d)
  norm_lt (y : Fin m → ℂ) (hy : Q = ∏ i, (X - C (y i))) (i : Fin m) : ‖y i‖ < d / 2
  hasRootsNear (y : Fin m → ℂ) (hy : Q = ∏ i, (X - C (y i))) (t : ℝ) (ht : 0 ≤ t)
    (h : x < t ^ m) : HasRootsNear f (5 / 8 * d) t y

theorem CountsZeros.mono {f : ℂ → ℂ} {d x x' : ℝ} {m : ℕ} {Q : ℂ[X]} (h : CountsZeros f d x m Q)
    (hx : x ≤ x') : CountsZeros f d x' m Q :=
  { h with hasRootsNear := fun y hy t ht hx' => h.hasRootsNear y hy t ht (hx.trans_lt hx') }

/-- **Polynomials that count the zeros** of a section that is holomorphic up to small errors. -/
theorem exists_countsZeros {K d : ℝ} (hd : 0 < d) (m : ℕ) : ∃ N : ℕ, ∀ (r η : ℝ) (D : Set ℂ) w A,
    N ≤ r → 0 < η → η * r ^ N ≤ 1 → IsOpen D → IsFlatSection K r η d m D w A → ∃ Q : ℂ → ℂ[X],
      (∀ j, ContDiffOn ℝ 1 (fun b => (Q b).coeff j) D) ∧
      (∀ b ∈ D, CountsZeros (fun z => w (b, z)) d (η * r ^ N) m (Q b) ∧
        ∀ j, ‖(Q b).coeff j‖ ≤ N ∧ ‖wirtingerBar (fun b => (Q b).coeff j) b‖ ≤ η * r ^ N) ∧
      ∀ b ∈ D, ∀ b' ∈ D, ∀ φ : ℝ, (∀ z ∈ ball (0 : ℂ) d, w (b', z) = w (b, exp (φ * I) * z) ∧
          ∀ x, A (b', z) (0, x) = A (b, exp (φ * I) * z) (0, exp (φ * I) * x)) →
        ∀ j, (Q b').coeff j * exp (m * φ * I) = exp (j * φ * I) * (Q b).coeff j := by
  classical
  obtain ⟨N, hN⟩ := exists_isZeroPolynomial (K := K) hd m
  refine ⟨2 * N + 2, fun r η D w A hr hη hηr hD h => ?_⟩
  push_cast at hr
  have hr1 : 2 ≤ r := by linarith
  have h0 : 1 ≤ r ^ N := one_le_pow₀ (by linarith)
  have h1 : 4 * (η * r ^ N * r ^ N) ≤ η * r ^ (2 * N + 2) := by
    have h2 : η * r ^ (2 * N + 2) = r ^ 2 * (η * r ^ N * r ^ N) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : η * r ^ N ≤ η * r ^ N * r ^ N := le_mul_of_one_le_right (by positivity) h0
  have h3 : 0 < η * r ^ N := by positivity
  obtain ⟨Q, hQ, hQD, hQφ⟩ := hN r η D w A (by linarith) hη (by linarith) hD h
  refine ⟨Q, hQ, fun b hb => ⟨?_, fun j => ?_⟩, hQφ⟩
  · obtain ⟨h4, h5, -, h6, h7⟩ := hQD b hb
    have hc : ContinuousOn (fun z => w (b, z)) (ball 0 d) :=
      h.contDiffOn.continuousOn.comp (by fun_prop) fun z hz => ⟨hb, hz⟩
    refine ⟨h4, h5, hc, fun y hy => ?_, fun y hy t ht hx => ?_⟩
    · have hlarge (x : ℂ) (hx : x ∈ ball 0 d) := (h.isDiscSection hD hb).half_lt_norm
        (mem_ball_zero_iff.1 hx)
      have h8 := h7 0 (d / 2) (by positivity) (closedBall_subset_ball (by linarith)) fun x hx => by
        rw [mem_sphere_zero_iff_norm] at hx
        linarith [hlarge x (mem_ball_zero_iff.2 (by linarith)) hx.ge]
      have hn {σ : ℝ} (hσ : σ ∈ Icc (d / 2) (3 / 4 * d)) (t : ℝ) :
          ‖σ * exp (2 * Real.pi * t * I)‖ = σ := by
        simpa using circle_mem_sphere 0 (show 0 ≤ σ by linarith [hσ.1]) t
      have hball {σ : ℝ} (hσ : σ ∈ Icc (d / 2) (3 / 4 * d)) (t : ℝ) :
          σ * exp (2 * Real.pi * t * I) ∈ ball (0 : ℂ) d := by
        rw [mem_ball_zero_iff, hn hσ]
        linarith [hσ.2]
      have h9 : HasWinding (fun t => w (b, (3 / 4 * d : ℝ) * exp (2 * Real.pi * t * I))) 1 m := by
        simpa using h.hasWinding b hb
      have h10 := h9.of_isPreconnected (S := Icc (d / 2) (3 / 4 * d))
        (F := fun p => w (b, p.1 * exp (2 * Real.pi * p.2 * I))) isPreconnected_Icc
        (hc.comp (by fun_prop) fun p hp => hball hp.1 p.2) (fun σ hσ t h0 => ?_) one_pos
        (fun σ _ t => ?_) (right_mem_Icc.2 (by linarith)) (left_mem_Icc.2 (by linarith))
      · simp only [zero_add] at h8
        have h11 := h8.unique h10
        rw [hy, roots_prod_eq_map, Multiset.filter_map, Multiset.card_map] at h11
        have h12 := (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin m)))
          (p := fun i => y i ∈ ball 0 (d / 2))).1
            ((Int.natCast_inj.1 h11).trans (Finset.card_fin m).symm)
        exact fun i => mem_ball_zero_iff.1 (h12 i (Finset.mem_univ i))
      · have h11 := hlarge _ (hball hσ t) ((hn hσ t).symm ▸ hσ.1)
        simp only [h0, norm_zero] at h11
        linarith
      · have h11 : 2 * Real.pi * (t + 1 : ℝ) * I = 2 * Real.pi * t * I + 2 * Real.pi * I := by
          push_cast
          ring
        simp only [h11, exp_periodic _]
    · refine hasRootsNear_of_norm_eval_le (κ := η * r ^ N) (M := r ^ N) (fun z s hs hz hx => ?_)
        (fun x hx => ?_) (by positivity) (by positivity) ht ?_
      · rw [← hy]
        exact h7 z s hs (hz.trans (ball_subset_ball (by linarith))) hx
      · rw [← hy]
        exact h6 x (ball_subset_ball (by linarith) hx)
      · linarith
  · obtain ⟨h4, h5⟩ := (hQD b hb).2.2.1 j
    exact ⟨h4.trans (by push_cast; linarith), by linarith⟩

/-- **The roots near the sheets.** -/
theorem CountsZeros.exists_append (k q : ℕ) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∃ K δ₁, 1 ≤ K ∧ 0 < δ₁ ∧ ∀ {f : ℂ → ℂ} {Q : ℂ[X]} {x t δ₀ δ : ℝ} {a : Fin q → ℂ},
      CountsZeros f d x (k + q) Q → 0 < t → x < t ^ (k + q) → t ≤ δ₀ → δ₀ ≤ δ₁ → 0 ≤ δ →
      (∀ i, c ≤ ‖a i‖) → (∀ i j, i ≠ j → c ≤ ‖a i - a j‖) →
      HasRootsNear f (5 / 8 * d) δ₀ (Fin.append (0 : Fin k → ℂ) a) →
      (∀ z ∈ ball (0 : ℂ) (5 / 8 * d), f z = 0 → ‖z‖ ≤ δ₀ ∨ ∃ i, ‖z - a i‖ ≤ δ) →
      ∃ (y : Fin k → ℂ) (v : Fin q → ℂ), Q = ∏ i, (X - C (Fin.append y v i)) ∧
        (∀ i, ‖y i‖ ≤ K * δ₀) ∧ ∀ i, ‖v i - a i‖ ≤ K * δ₀ ∧ ‖v i - a i‖ ≤ δ + K * t := by
  set K : ℝ := 4 * 8 ^ (k + q) + 8 ^ ((k + q) * ((k + q) + (k + q))) + 1 with hK
  have hK' : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hK1 : 0 < K := zero_lt_one.trans_le hK'
  refine ⟨K, min (d / (64 * K)) (c / (4 * K)), hK', by positivity,
    fun {f Q x t δ₀ δ a} hQ ht hx ht0 hδ₀ hδ ha ha' h h' => ?_⟩
  have h1 : K * δ₀ ≤ d / 64 := by
    refine (mul_le_mul_of_nonneg_left (hδ₀.trans (min_le_left _ _)) hK1.le).trans_eq ?_
    field_simp
  have h2 : K * δ₀ ≤ c / 4 := by
    refine (mul_le_mul_of_nonneg_left (hδ₀.trans (min_le_right _ _)) hK1.le).trans_eq ?_
    field_simp
  have hδ₀0 : 0 < δ₀ := ht.trans_le ht0
  have h3 : 8 ^ ((k + q) * ((k + q) + (k + q))) * δ₀ ≤ K * δ₀ := by
    refine mul_le_mul_of_nonneg_right ?_ hδ₀0.le
    linarith [(by positivity : (0 : ℝ) < 8 ^ (k + q))]
  have h4 : 4 * 8 ^ (k + q) * t ≤ K * t := by
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    linarith [(by positivity : (0 : ℝ) < 8 ^ ((k + q) * ((k + q) + (k + q))))]
  have h5 : K * t ≤ K * δ₀ := mul_le_mul_of_nonneg_left ht0 hK1.le
  obtain ⟨y, -, hy⟩ := PlaneVortex.exists_roots_eq hQ.monic hQ.natDegree_eq
  have hyd := hQ.norm_lt y hy
  have hyt := hQ.hasRootsNear y hy t ht.le hx
  obtain ⟨σ, hσ⟩ := (hyt.mono le_rfl ht0).exists_embedding hδ₀0 h fun i => by linarith [hyd i]
  let e : Fin (k + q) ≃ Fin (k + q) :=
    Equiv.ofBijective σ (Finite.injective_iff_bijective.1 σ.injective)
  have he (j) : ‖y (e.symm j) - Fin.append (0 : Fin k → ℂ) a j‖ ≤ K * δ₀ := by
    have h6 := (hσ (e.symm j)).trans h3
    rwa [show σ (e.symm j) = j from e.apply_symm_apply j] at h6
  refine ⟨fun i => y (e.symm (Fin.castAdd q i)), fun i => y (e.symm (Fin.natAdd k i)), ?_,
    fun i => ?_, fun i => ?_⟩
  · rw [Fin.append_castAdd_natAdd (f := fun j => y (e.symm j)), hy]
    exact (e.symm.prod_comp fun i => X - C (y i)).symm
  · simpa using he (Fin.castAdd q i)
  · have h6 : ‖y (e.symm (Fin.natAdd k i)) - a i‖ ≤ K * δ₀ := by simpa using he (Fin.natAdd k i)
    refine ⟨h6, ?_⟩
    obtain ⟨z, hz, hfz⟩ := hyt.exists_eq_zero ht (hQ.continuousOn.mono (ball_subset_ball
      (by linarith))) (i := e.symm (Fin.natAdd k i)) (by linarith [hyd (e.symm (Fin.natAdd k i))])
    have h7 := hyd (e.symm (Fin.natAdd k i))
    beta_reduce
    generalize y (e.symm (Fin.natAdd k i)) = v at h6 hz h7 ⊢
    have h8 := norm_sub_le_norm_sub_add_norm_sub v z (a i)
    rw [norm_sub_rev] at hz
    have h9 : ‖z‖ ≤ ‖v‖ + ‖v - z‖ := by simpa [norm_sub_rev] using norm_add_le v (z - v)
    have h10 := norm_sub_le_norm_sub_add_norm_sub z v (a i)
    rw [norm_sub_rev z v] at h10
    rcases h' z (mem_ball_zero_iff.2 (by linarith)) hfz with h11 | ⟨j, hj⟩
    · have h12 := norm_sub_norm_le (a i) z
      rw [norm_sub_rev] at h12
      linarith [ha i, le_mul_of_one_le_left hδ₀0.le hK']
    · rcases eq_or_ne i j with rfl | hij
      · linarith
      · have h12 := norm_sub_le_norm_sub_add_norm_sub (a i) z (a j)
        rw [norm_sub_rev (a i) z] at h12
        linarith [ha' i j hij, mul_pos hK1 ht]

/-- **The roots near the origin** are those on a smaller disc. -/
theorem CountsZeros.exists_norm_sub_le (k q : ℕ) {d d₀ c : ℝ} (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (hc : 0 < c) : ∃ K δ₁, 0 < K ∧ 0 < δ₁ ∧ ∀ {f : ℂ → ℂ} {Q R : ℂ[X]} {x t : ℝ} {y : Fin k → ℂ}
      {v : Fin q → ℂ}, CountsZeros f d x (k + q) Q → CountsZeros f d₀ x k R →
      Q = ∏ i, (X - C (Fin.append y v i)) → 0 < t → t ≤ δ₁ → x < t ^ (k + q) → x < t ^ k →
      (∀ i, ‖y i‖ ≤ δ₁) → (∀ i, c ≤ ‖v i‖) →
        ∃ u : Fin k → ℂ, R = ∏ i, (X - C (u i)) ∧ ∀ i, ‖y i - u i‖ ≤ K * t := by
  set K : ℝ := 8 ^ (k * (k + k)) with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  obtain ⟨d₂, hd₂, hd₂0, hd₂c⟩ : ∃ d₂, 0 < d₂ ∧ d₂ ≤ 5 / 8 * d₀ ∧ d₂ ≤ c / 2 :=
    ⟨min (5 / 8 * d₀) (c / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨K, d₂ / (8 * K), by positivity, by positivity,
    fun {f Q R x t y v} hQ hR hyv ht htδ hx hx' hy hv => ?_⟩
  have h1 : K * (d₂ / (8 * K)) = d₂ / 8 := by field_simp
  have h2 : d₂ / (8 * K) ≤ d₂ / 8 := by
    rw [← h1]
    exact le_mul_of_one_le_left (by positivity) hK1
  have h3 : K * t ≤ d₂ / 8 := (mul_le_mul_of_nonneg_left htδ (by positivity)).trans_eq h1
  obtain ⟨u, -, hu⟩ := PlaneVortex.exists_roots_eq hR.monic hR.natDegree_eq
  obtain ⟨σ, hσ⟩ := (((hQ.hasRootsNear _ hyv t ht.le hx).mono (by linarith) le_rfl).of_append ht.le
    fun i => by linarith [hv i]).exists_embedding ht ((hR.hasRootsNear u hu t ht.le hx').mono hd₂0
      le_rfl) fun i => by linarith [hy i]
  refine ⟨u ∘ σ, ?_, hσ⟩
  rw [hu]
  exact ((Equiv.ofBijective σ (Finite.injective_iff_bijective.1 σ.injective)).prod_comp
    fun i => X - C (u i)).symm

/-- **The coefficients over one point** near the beginning of an end. -/
theorem CountsZeros.exists_norm_coeff_le (k q : ℕ) {d d₀ c A : ℝ} (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (hc : 0 < c) : ∃ K δ₁, 1 ≤ K ∧ 0 < δ₁ ∧ ∀ {f : ℂ → ℂ} {Q : ℂ[X]} {x t δ₀ δ : ℝ} {a : Fin q → ℂ},
      CountsZeros f d x (k + q) Q → 0 < t → x < t ^ (k + q) → x < t ^ k → t ≤ δ₀ → δ₀ ≤ δ₁ →
      0 ≤ δ → (∀ i, c ≤ ‖a i‖ ∧ ‖a i‖ ≤ A) → (∀ i j, i ≠ j → c ≤ ‖a i - a j‖) →
      HasRootsNear f (5 / 8 * d) δ₀ (Fin.append (0 : Fin k → ℂ) a) →
      (∀ z ∈ ball (0 : ℂ) (5 / 8 * d), f z = 0 → ‖z‖ ≤ δ₀ ∨ ∃ i, ‖z - a i‖ ≤ δ) →
      (k = 0 → ∀ j, ‖(Q - ∏ i, (X - C (Fin.append (0 : Fin k → ℂ) a i))).coeff j‖ ≤
        K * (δ + t)) ∧ ∀ {R : ℂ[X]}, CountsZeros f d₀ x k R →
          (∃ O : ℂ[X], ∀ j, ‖(Q - R * O).coeff j‖ ≤ K * t ∧
            ‖(O - ∏ i, (X - C (a i))).coeff j‖ ≤ K * δ₀) ∧ (∀ j < k, ‖R.coeff j‖ ≤ K * δ₀) ∧
          ∀ ρ, 0 ≤ ρ → (∀ z, R.eval z = 0 → ‖z‖ ≤ ρ) → (∀ j < k, ‖Q.coeff j‖ ≤ K * (ρ + t)) ∧
            ∀ j, ‖(Q - ∏ i, (X - C (Fin.append (0 : Fin k → ℂ) a i))).coeff j‖ ≤
              K * (δ + ρ + t) := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ := CountsZeros.exists_append k q (hd₀.trans_le hd) hc
  obtain ⟨K₂, δ₂, hK₂, hδ₂, h₂⟩ := CountsZeros.exists_norm_sub_le k q hd₀ hd (half_pos hc)
  obtain ⟨L, hL, hLm⟩ := exists_norm_coeff_prod_sub_le (k + q) (|A| + 2)
  obtain ⟨L', hL', hLq⟩ := exists_norm_coeff_prod_sub_le q (|A| + 2)
  obtain ⟨L'', hL'', hLk⟩ := exists_norm_coeff_prod_sub_le k 2
  have hcoeff {v : Fin q → ℂ} {j : ℕ} (hj : j < k) :
      (∏ i, (X - C (Fin.append (0 : Fin k → ℂ) v i))).coeff j = 0 := by
    simp [Fin.prod_univ_add, coeff_X_pow_mul', hj.not_ge]
  set M := 1 + K₁ + K₂ with hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  refine ⟨1 + (L + L' + L'') * M, min (min δ₁ (δ₂ / M)) (min 1 c / (4 * M)), ?_, by positivity,
    fun {f Q x t δ₀ δ a} hQ ht hx hx' ht0 hδ₀ hδ ha ha' h h' => ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  have hδ₀0 : 0 < δ₀ := ht.trans_le ht0
  have h3 : M * δ₀ ≤ min 1 c / 4 := by
    refine (mul_le_mul_of_nonneg_left (hδ₀.trans (min_le_right _ _)) hM0.le).trans_eq ?_
    field_simp
  have h4 : M * δ₀ ≤ δ₂ := by
    refine (mul_le_mul_of_nonneg_left (hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hM0.le).trans_eq ?_
    field_simp
  have h6 : K₂ * t ≤ K₂ * δ₀ := mul_le_mul_of_nonneg_left ht0 hK₂.le
  have h7 : 0 < K₁ * δ₀ := mul_pos (by linarith) hδ₀0
  have h8 : 0 < K₂ * δ₀ := mul_pos hK₂ hδ₀0
  have h9 := min_le_left 1 c
  have h10 := min_le_right 1 c
  obtain ⟨y, v, hyv, hy, hv⟩ := h₁ hQ ht hx ht0 (hδ₀.trans ((min_le_left _ _).trans
    (min_le_left _ _))) hδ (fun i => (ha i).1) ha' h h'
  -- the sizes of the points
  have haA (i) : ‖a i‖ ≤ |A| + 2 := by linarith [(ha i).2, le_abs_self A]
  have hvA (i) : ‖v i‖ ≤ |A| + 2 := by
    have h12 := norm_add_le (v i - a i) (a i)
    rw [sub_add_cancel] at h12
    linarith [(hv i).1, (ha i).2, le_abs_self A]
  have hy2 (i) : ‖y i‖ ≤ 2 := by linarith [hy i]
  have happ {y : Fin k → ℂ} {v : Fin q → ℂ} (hy : ∀ i, ‖y i‖ ≤ 2) (hv : ∀ i, ‖v i‖ ≤ |A| + 2) (i) :
      ‖Fin.append y v i‖ ≤ |A| + 2 := by
    induction i using Fin.addCases with
    | left i => simpa using (hy i).trans (by linarith [abs_nonneg A])
    | right i => simpa using hv i
  have hsub {y y' : Fin k → ℂ} {v v' : Fin q → ℂ} {θ : ℝ} (hy : ∀ i, ‖y i - y' i‖ ≤ θ)
      (hv : ∀ i, ‖v i - v' i‖ ≤ θ) (i) : ‖Fin.append y v i - Fin.append y' v' i‖ ≤ θ := by
    induction i using Fin.addCases with
    | left i => simpa using hy i
    | right i => simpa using hv i
  have h0 (i : Fin k) : ‖(0 : Fin k → ℂ) i‖ ≤ 2 := by simp
  have hK {B θ s : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ L + L' + L'') (hθ : θ ≤ M * s) (hs : 0 ≤ s) :
      B * θ ≤ (1 + (L + L' + L'') * M) * s := by
    have h12 := mul_le_mul_of_nonneg_left hθ hB0
    have h13 := mul_le_mul_of_nonneg_right hB (mul_nonneg hM0.le hs)
    linarith
  have hMs {s : ℝ} (hs : 0 ≤ s) : s ≤ M * s := le_mul_of_one_le_left hs hM1
  have hK₁s {s : ℝ} (hs : 0 ≤ s) : K₁ * s ≤ M * s := mul_le_mul_of_nonneg_right (by linarith) hs
  have hK₂s {s : ℝ} (hs : 0 ≤ s) : K₂ * s ≤ M * s := mul_le_mul_of_nonneg_right (by linarith) hs
  refine ⟨fun hk j => ?_, fun {R} hR => ?_⟩
  · rw [hyv]
    refine (hLm _ _ (δ + K₁ * t) (happ hy2 hvA) (happ h0 haA) (by positivity) (hsub (fun i => ?_)
      fun i => (hv i).2) j).trans (hK hL (by linarith) ?_ (by positivity))
    · subst hk
      exact i.elim0
    · linarith [hMs hδ, hK₁s ht.le]
  obtain ⟨u, hu, hyu⟩ := h₂ hQ hR hyv ht (by linarith) hx hx' (fun i => by linarith [hy i])
    fun i => by
      have h12 := norm_sub_norm_le (a i) (v i)
      rw [norm_sub_rev] at h12
      linarith [(hv i).1, (ha i).1]
  have hu' (i) : ‖u i‖ ≤ M * δ₀ := by
    have h12 := norm_sub_norm_le (u i) (y i)
    rw [norm_sub_rev] at h12
    linarith [hy i, hyu i]
  have hu2 (i) : ‖u i‖ ≤ 2 := by linarith [hu' i]
  refine ⟨⟨∏ i, (X - C (v i)), fun j => ⟨?_, ?_⟩⟩, fun j hj => ?_, fun ρ hρ hRρ => ?_⟩
  · have h12 : R * ∏ i, (X - C (v i)) = ∏ i, (X - C (Fin.append u v i)) := by
      rw [hu, Fin.prod_univ_add]
      simp
    rw [hyv, h12]
    exact (hLm _ _ (K₂ * t) (happ hy2 hvA) (happ hu2 hvA) (by positivity) (hsub hyu fun i => by
      rw [sub_self, norm_zero]; positivity) j).trans (hK hL (by linarith) (hK₂s ht.le) ht.le)
  · exact (hLq _ _ (K₁ * δ₀) hvA haA h7.le (fun i => (hv i).1) j).trans
      (hK hL' (by linarith) (hK₁s hδ₀0.le) hδ₀0.le)
  · have h12 := hLk u 0 (M * δ₀) hu2 h0 (by positivity) (fun i => by simpa using hu' i) j
    rw [← hu, coeff_sub] at h12
    simp only [Pi.zero_apply, map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, coeff_X_pow, hj.ne, if_false] at h12
    exact h12.trans (hK hL'' (by linarith) le_rfl hδ₀0.le)
  · have huρ (i) : ‖u i‖ ≤ ρ := hRρ _ (by
      rw [hu, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    have hyρ (i) : ‖y i‖ ≤ ρ + K₂ * t := by
      linarith [norm_le_norm_sub_add (y i) (u i), hyu i, huρ i]
    have h12 : ρ + K₂ * t ≤ M * (ρ + t) := by linarith [hMs hρ, hK₂s ht.le]
    refine ⟨fun j hj => ?_, fun j => ?_⟩
    · have h13 := hLm _ _ (ρ + K₂ * t) (happ hy2 hvA) (happ h0 hvA) (by positivity)
        (hsub (fun i => by simpa using hyρ i) fun i => by rw [sub_self, norm_zero]; positivity) j
      rw [← hyv, coeff_sub, hcoeff hj, sub_zero] at h13
      exact h13.trans (hK hL (by linarith) h12 (by positivity))
    · rw [hyv]
      refine (hLm _ _ (δ + ρ + (K₁ + K₂) * t) (happ hy2 hvA) (happ h0 haA) (by positivity) (hsub
        (fun i => ?_) fun i => (hv i).2.trans ?_) j).trans (hK hL (by linarith) ?_ (by positivity))
      · rw [Pi.zero_apply, sub_zero]
        linarith [hyρ i, mul_nonneg (zero_le_one.trans hK₁) ht.le]
      · linarith [mul_pos hK₂ ht]
      · linarith [hMs hδ, hMs hρ, mul_le_mul_of_nonneg_right (by linarith : K₁ + K₂ ≤ M) ht.le]

end SeibergWitten.VortexPosition

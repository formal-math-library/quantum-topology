/-
The zeros of nearly holomorphic sections in flat tubes.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StableCore
import Canon.Lemmas.SeibergWitten.VortexPosition.CountsZeros
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# The zeros in flat tubes

Near an orbit a curve of index one has two ends with sheets that wind as often as possible, and a
cylinder with multiplicity between them. The zeros of a section that is holomorphic up to small
errors are near these sheets everywhere if they are so where the ends begin.

## Main result

* `SeibergWitten.VortexPosition.IsStableTube.exists_hasRootsNear`: **stability in flat tubes**.
-/

open Complex Metric Polynomial SeibergWitten.VortexEnd StableMappingClass.Moduli

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The roots of a polynomial with small lower coefficients. -/
theorem exists_norm_root_le (k : ℕ) : ∃ K, 1 ≤ K ∧ ∀ {R : ℂ[X]} {θ : ℝ}, R.Monic →
    R.natDegree = k → 0 ≤ θ → θ ≤ 1 → (∀ j < k, ‖R.coeff j‖ ≤ θ) →
      ∃ y : Fin k → ℂ, R = ∏ i, (X - C (y i)) ∧ ∀ i, ‖y i‖ ≤ K * θ ^ (1 / (k : ℝ)) := by
  obtain ⟨K, hK, h⟩ := MonicRoots.exists_prod_X_sub_C_eq_of_lt k one_pos 0
  refine ⟨max 1 K, le_max_left _ _, fun {R θ} hR hRk hθ hθ1 hRθ => ?_⟩
  obtain ⟨y, hy, hy'⟩ := h 0 R 0 θ (by simp) (by simp) hR hRk le_rfl hθ hθ1 fun j hj => by
    obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (n := k - 1 - j) (by simp; omega)
    refine ⟨J, by omega, ?_⟩
    simpa [coeff_X_pow, hj.ne] using hRθ j hj
  refine ⟨y, hy, fun i => ?_⟩
  simpa using (hy' i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity))

variable {τ φ S : ℝ} {q : ℕ} {a : Fin q → ℂ → ℂ}

/-- **The zeros over an end**, from those where it begins. -/
theorem exists_hasRootsNear_of_strip (k : ℕ) {S' d d₀ : ℝ} (hτ : 0 < τ) (ha : IsSheets τ φ S a)
    (h0 : ∀ b : ℂ, S < b.re → ∀ i, a i b ≠ 0) (hφ : ∀ j : ℕ, 0 < j → exp (j * φ * I) ≠ 1)
    (hμ : ∀ (j : ℕ) (μ : ℝ), j < q → 0 < μ → exp (μ * τ * I) = exp ((j + 1) * φ * I) →
      ∃ J : Finset (Fin q), J.card = j ∧ ∃ c > 0, ∀ b : ℂ, S < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖) (hS : S < S') (hd₀ : 0 < d₀) (hd : d₀ ≤ d) :
    ∃ K δ₁, 1 ≤ K ∧ 0 < δ₁ ∧ ∀ {f : ℂ → ℂ → ℂ} {Q R : ℂ → ℂ[X]} {x t δ₀ δ ρ : ℝ}, 0 < t → x ≤ t →
      x < t ^ (k + q) → x < t ^ k → t ≤ δ₀ → δ₀ ≤ δ₁ → 0 ≤ δ → 0 ≤ ρ → ρ ≤ δ₁ →
      IsNearlyHolomorphic τ φ S' x (k + q) Q →
      (∀ b : ℂ, S' < b.re → CountsZeros (f b) d x (k + q) (Q b)) →
      (∀ b : ℂ, S' < b.re → b.re < S' + 1 →
        HasRootsNear (f b) (5 / 8 * d) δ₀ (Fin.append (0 : Fin k → ℂ) (a · b)) ∧
        (∀ z ∈ ball (0 : ℂ) (5 / 8 * d), f b z = 0 → ‖z‖ ≤ δ₀ ∨ ∃ i, ‖z - a i b‖ ≤ δ) ∧
        (k ≠ 0 → CountsZeros (f b) d₀ x k (R b) ∧ ∀ z, (R b).eval z = 0 → ‖z‖ ≤ ρ)) →
      ∀ b : ℂ, S' < b.re → HasRootsNear (f b) (5 / 8 * d)
        (t + K * (δ + (ρ + t) ^ (1 / ((k + q : ℕ) : ℝ)))) (Fin.append (0 : Fin k → ℂ) (a · b)) := by
  obtain ⟨A, hA⟩ := ha.exists_norm_le_const hτ hS
  obtain ⟨c, hc, hac⟩ := ha.exists_le_of_ne_zero hτ h0 hS (S' + 1)
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ := CountsZeros.exists_norm_coeff_le k q (A := A) hd₀ hd hc
  obtain ⟨K₂, hK₂, h₂⟩ := exists_norm_sub_le_of_strip (k := k) hτ ha hφ hμ hS
  have hK₁0 : 0 < K₁ := by linarith
  have hK₂0 : 0 < K₂ := by linarith
  refine ⟨K₂ * (2 * K₁), min δ₁ (1 / (2 * K₁ * K₂)), by nlinarith, by positivity,
    fun {f Q R x t δ₀ δ ρ} ht hxt hx hx' ht0 hδ₀ hδ hρ hρ1 hQ hf hb b hb' => ?_⟩
  have h3 : K₂ * (K₁ * (ρ + t)) ≤ 1 := by
    have h4 : ρ + t ≤ 2 * (1 / (2 * K₁ * K₂)) := by
      linarith [hρ1.trans (min_le_right _ _), (ht0.trans hδ₀).trans (min_le_right _ _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hK₁0.le) hK₂0.le).trans_eq ?_
    field_simp
  have h4 : ρ + t ≤ K₁ * (ρ + t) := le_mul_of_one_le_left (by positivity) hK₁
  have h5 : K₁ * (ρ + t) ≤ K₂ * (K₁ * (ρ + t)) := le_mul_of_one_le_left (by positivity) hK₂
  have hQ' : IsNearlyHolomorphic τ φ S' (K₁ * (ρ + t)) (k + q) Q :=
    { hQ with
      norm_wirtingerBar_le := fun j b hb => (hQ.norm_wirtingerBar_le j b hb).trans (by linarith) }
  have hstrip (b : ℂ) (hb1 : S' < b.re) (hb2 : b.re < S' + 1) :
      (∀ j < k, ‖(Q b).coeff j‖ ≤ K₁ * (ρ + t)) ∧ ∀ j, ‖(Q b).coeff j -
        (∏ i, (X - C (Fin.append (0 : Fin k → ℂ) (a · b) i))).coeff j‖ ≤ K₁ * (δ + ρ + t) := by
    obtain ⟨h6, h7, h8⟩ := hb b hb1 hb2
    obtain ⟨h9, h10⟩ := h₁ (hf b hb1) ht hx hx' ht0 (hδ₀.trans (min_le_left _ _)) hδ
      (fun i => ⟨(hac b hb1 hb2).1 i, hA i b hb1⟩) (hac b hb1 hb2).2 h6 h7
    simp only [← coeff_sub]
    rcases eq_or_ne k 0 with hk | hk
    · exact ⟨fun j hj => absurd hj (by omega), fun j => (h9 hk j).trans
        (mul_le_mul_of_nonneg_left (by linarith) hK₁0.le)⟩
    · obtain ⟨h11, h12⟩ := h8 hk
      exact (h10 h11).2.2 ρ hρ h12
  obtain ⟨y, hy, hya⟩ := h₂ Q (K₁ * (δ + ρ + t)) (K₁ * (ρ + t)) (by positivity) (by positivity) h3
    hQ' hstrip b hb'
  refine ((((hf b hb').hasRootsNear y hy t ht.le hx).of_norm_sub_le ht.le hya)).mono le_rfl
    (add_le_add le_rfl ?_)
  set α : ℝ := 1 / ((k + q : ℕ) : ℝ) with hα
  have hα1 : α ≤ 1 := by
    rw [hα, one_div]
    exact Nat.cast_inv_le_one _
  have h6 : (K₁ * (ρ + t)) ^ α ≤ K₁ * (ρ + t) ^ α := by
    rw [Real.mul_rpow hK₁0.le (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le hK₁ hα1).trans_eq (Real.rpow_one K₁)
  have h7 : ρ + t ≤ (ρ + t) ^ α := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hα1)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK₂0.le
  nlinarith [mul_nonneg hK₁0.le hδ]

variable {τ φ S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ}

/-- **The multiple cylinder** between the ends does not move. -/
theorem IsStableTube.exists_norm_coeff_le (h : IsStableTube τ φ S k a a') {S' d d₀ : ℝ}
    (hS : S < S') (hd₀ : 0 < d₀) (hd : d₀ ≤ d) : ∃ K δ₁, 1 ≤ K ∧ 0 < δ₁ ∧
    ∀ {f : ℂ → ℂ → ℂ} {Q Q' R : ℂ → ℂ[X]} {x t δ₀ δ B : ℝ}, 0 < t → x ≤ t → x < t ^ (k + q) →
      x < t ^ (k + q') → x < t ^ k → t ≤ δ₀ → δ₀ ≤ δ₁ → 0 ≤ δ →
      IsNearlyHolomorphic τ φ S' x (k + q) Q → IsNearlyHolomorphic τ (-φ) S' x (k + q') Q' →
      (∀ b : ℂ, |b.re| < S' + 3 → CountsZeros (f b) d₀ x k (R b) ∧ ∀ j, ‖(R b).coeff j‖ ≤ B ∧
        ‖wirtingerBar (fun b => (R b).coeff j) b‖ ≤ x ∧
          (R (b + τ * I)).coeff j * exp (k * φ * I) = exp (j * φ * I) * (R b).coeff j) →
      (∀ j, ContDiffOn ℝ 1 (fun b => (R b).coeff j) {b | |b.re| < S' + 3}) →
      (∀ b : ℂ, S' < b.re → b.re < S' + 1 → CountsZeros (f b) d x (k + q) (Q b) ∧
        CountsZeros (f (-b)) d x (k + q') (Q' b) ∧
        (HasRootsNear (f b) (5 / 8 * d) δ₀ (Fin.append (0 : Fin k → ℂ) (a · b)) ∧
          ∀ z ∈ ball (0 : ℂ) (5 / 8 * d), f b z = 0 → ‖z‖ ≤ δ₀ ∨ ∃ i, ‖z - a i b‖ ≤ δ) ∧
        HasRootsNear (f (-b)) (5 / 8 * d) δ₀ (Fin.append (0 : Fin k → ℂ) (a' · b)) ∧
          ∀ z ∈ ball (0 : ℂ) (5 / 8 * d), f (-b) z = 0 → ‖z‖ ≤ δ₀ ∨ ∃ i, ‖z - a' i b‖ ≤ δ) →
      ∀ b : ℂ, |b.re| < S' + 1 → ∀ j < k, ‖(R b).coeff j‖ ≤ K * t := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨1, 1, le_rfl, one_pos, by intros; omega⟩
  have hφ (j : ℕ) (hj : 0 < j) := h.exp_ne_one j hj
  obtain ⟨A, hA⟩ := h.isSheets.exists_norm_le_const h.pos hS
  obtain ⟨A', hA'⟩ := h.isSheets_neg.exists_norm_le_const h.pos hS
  obtain ⟨c, hc, hac⟩ := h.isSheets.exists_le_of_ne_zero h.pos (fun b hb => (h.ne_zero b hb).1) hS
    (S' + 1)
  obtain ⟨c', hc', hac'⟩ := h.isSheets_neg.exists_le_of_ne_zero h.pos
    (fun b hb => (h.ne_zero b hb).2) hS (S' + 1)
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ := CountsZeros.exists_norm_coeff_le k q (A := A) hd₀ hd hc
  obtain ⟨K₂, δ₂, hK₂, hδ₂, h₂⟩ := CountsZeros.exists_norm_coeff_le k q' (A := A') hd₀ hd hc'
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_coeff_le_of_ends k S' h.pos hφ
  obtain ⟨Λ, Λ', ⟨c₀, hc₀, hΛ⟩, hadd⟩ := h.exists_rates hk
  obtain ⟨C, δ₃, hC, hδ₃, h₄⟩ := exists_norm_coeff_le_of_cylinder h.pos (h.isSheets.mono hS.le)
    (h.isSheets_neg.mono hS.le) ⟨c₀, hc₀, fun b hb => hΛ b (hS.trans hb)⟩ hφ hadd
  have hM : 0 < K₁ + K₂ := by linarith
  refine ⟨1 + C * (K₁ + K₂), min (min δ₁ δ₂) (δ₃ / (K₃ * (K₁ + K₂))),
    le_add_of_nonneg_right (by positivity), by positivity,
    fun {f Q Q' R x t δ₀ δ B} ht hxt hx hx' hx'' ht0 hδ₀ hδ hQ hQ' hR hRc hb b hbT j hj => ?_⟩
  have hδ₀0 : 0 < δ₀ := ht.trans_le ht0
  have h5 : K₃ * ((K₁ + K₂) * δ₀) ≤ δ₃ := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hδ₀.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
    field_simp
  have h6 : (K₁ + K₂) * δ₀ ≤ K₃ * ((K₁ + K₂) * δ₀) :=
    le_mul_of_one_le_left (by positivity) hK₃
  have h7 : (K₁ + K₂) * t ≤ (K₁ + K₂) * δ₀ := mul_le_mul_of_nonneg_left ht0 hM.le
  have h8 : t ≤ (K₁ + K₂) * t := le_mul_of_one_le_left ht.le (by linarith)
  have hK₁ {s : ℝ} (hs : 0 ≤ s) : K₁ * s ≤ (K₁ + K₂) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  have hK₂ {s : ℝ} (hs : 0 ≤ s) : K₂ * s ≤ (K₁ + K₂) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  have hS0 : 0 < S' + 1 := (abs_nonneg _).trans_lt hbT
  have hR' (b : ℂ) (hb : |b.re| < S' + 1) := hR b (hb.trans (by linarith))
  have hRc' (j) := (hRc j).mono fun b (hb : |b.re| < S' + 1) => hb.trans (by linarith)
  -- the polynomials near the ends of the cylinder
  have key (b : ℂ) (hb1 : S' < b.re) (hb2 : b.re < S' + 1) := by
    obtain ⟨g1, g2, ⟨g3, g4⟩, g5, g6⟩ := hb b hb1 hb2
    have hb3 : |b.re| < S' + 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact And.intro ((h₁ g1 ht hx hx'' ht0 (hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hδ (fun i => ⟨(hac b hb1 hb2).1 i, hA i b hb1⟩) (hac b hb1 hb2).2 g3 g4).2 (hR b hb3).1)
      ((h₂ g2 ht hx' hx'' ht0 (hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))) hδ
        (fun i => ⟨(hac' b hb1 hb2).1 i, hA' i b hb1⟩) (hac' b hb1 hb2).2 g5 g6).2
          (hR (-b) (by simpa using hb3)).1)
  have hmid := h₃ (R := R) (θ := (K₁ + K₂) * δ₀) (B := B) (fun b hb j _ => by
    obtain ⟨g1, g2, g3⟩ := (hR' b hb).2 j
    exact ⟨g1, g2.trans (by linarith), g3⟩) hRc' fun b hb1 hb2 j hj =>
      ⟨((key b hb1 hb2).1.2.1 j hj).trans (hK₁ hδ₀0.le),
        ((key b hb1 hb2).2.2.1 j hj).trans (hK₂ hδ₀0.le)⟩
  refine (h₄ R Q Q' ((K₁ + K₂) * t) (by positivity) (by linarith) (fun b hb => ?_) hRc'
    (hQ.mono (by linarith)) (hQ'.mono (by linarith)) (fun b hb1 hb2 => ?_) b hbT j hj).trans ?_
  · exact ⟨(hR' b hb).1.monic, (hR' b hb).1.natDegree_eq, fun j hj => ⟨(hmid b hb j hj).trans h5,
      ((hR' b hb).2 j).2.1.trans (by linarith), ((hR' b hb).2 j).2.2⟩⟩
  · obtain ⟨⟨⟨O, hO⟩, -⟩, ⟨O', hO'⟩, -⟩ := key b hb1 hb2
    refine ⟨O, O', fun j => ⟨(hO j).1.trans (hK₁ ht.le), (hO' j).1.trans (hK₂ ht.le), ?_, ?_⟩⟩
    · simpa [sheetPolynomial] using (hO j).2.trans ((hK₁ hδ₀0.le).trans (h6.trans h5))
    · simpa [sheetPolynomial] using (hO' j).2.trans ((hK₂ hδ₀0.le).trans (h6.trans h5))
  · linarith

/-- Roots of small powers. -/
theorem mul_pow_rpow_le {p K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) {m e : ℕ} (hm : m ≠ 0)
    (hme : m ≤ e) (n : ℕ) : (K * p ^ (e * n)) ^ (1 / (m : ℝ)) ≤ K * p ^ n := by
  have h1 : K * p ^ (e * n) ≤ (K * p ^ n) ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm n m]
    exact mul_le_mul (le_self_pow₀ hK hm) (pow_le_pow_of_le_one hp hp1
      (Nat.mul_le_mul_right n hme)) (by positivity) (by positivity)
  refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq ?_
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hm]

set_option maxHeartbeats 400000 in
/-- **Stability in flat tubes**: the zeros of a section that is holomorphic up to small errors are
near the sheets everywhere, if they are so where the ends begin. -/
theorem IsStableTube.exists_hasRootsNear {τ φ S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ}
    {a' : Fin q' → ℂ → ℂ} (h : IsStableTube τ φ S k a a') (K : ℝ) {d d₀ S' : ℝ} (hd₀ : 0 < d₀)
    (hd : d₀ ≤ d) (hS : S < S') (hS' : 0 ≤ S') : ∃ (C δ₀ : ℝ) (N : ℕ), 0 < N ∧ 0 < δ₀ ∧
    ∀ (r η δ : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ), N ≤ r → 0 < η → η * r ^ N ≤ 1 →
      0 ≤ δ → IsFlatSection K r η d (k + q) {b | S' < b.re} w A →
      IsFlatSection K r η d (k + q') {b | b.re < -S'} w A →
      (k ≠ 0 → IsFlatSection K r η d₀ k {b | |b.re| < S' + 3} w A) →
      (∀ b : ℂ, ∀ z ∈ ball (0 : ℂ) d, w (b + τ * I, z) = w (b, exp (φ * I) * z) ∧
        ∀ x, A (b + τ * I, z) (0, x) = A (b, exp (φ * I) * z) (0, exp (φ * I) * x)) →
      (∀ b : ℂ, S' < b.re → b.re < S' + 3 →
        (HasRootsNear (fun x => w (b, x)) (3 / 4 * d) δ₀ (Fin.append (0 : Fin k → ℂ) (a · b)) ∧
          ∀ x ∈ ball (0 : ℂ) (3 / 4 * d), w (b, x) = 0 → ‖x‖ ≤ δ₀ ∨ ∃ i, ‖x - a i b‖ ≤ δ) ∧
        HasRootsNear (fun x => w (-b, x)) (3 / 4 * d) δ₀ (Fin.append (0 : Fin k → ℂ) (a' · b)) ∧
          ∀ x ∈ ball (0 : ℂ) (3 / 4 * d), w (-b, x) = 0 → ‖x‖ ≤ δ₀ ∨ ∃ i, ‖x - a' i b‖ ≤ δ) →
      let ε := C * (η * r ^ N) ^ (1 / (N : ℝ))
      (∀ b : ℂ, S' < b.re →
        HasRootsNear (fun x => w (b, x)) (5 / 8 * d) (C * δ + ε)
          (Fin.append (0 : Fin k → ℂ) (a · b)) ∧
        HasRootsNear (fun x => w (-b, x)) (5 / 8 * d) (C * δ + ε)
          (Fin.append (0 : Fin k → ℂ) (a' · b))) ∧
      (k ≠ 0 → ∀ b : ℂ, |b.re| < S' + 1 →
        HasRootsNear (fun x => w (b, x)) (5 / 8 * d₀) ε (0 : Fin k → ℂ)) := by
  have hd' : 0 < d := hd₀.trans_le hd
  obtain ⟨N₁, hN₁⟩ := exists_countsZeros (K := K) hd' (k + q)
  obtain ⟨N₂, hN₂⟩ := exists_countsZeros (K := K) hd' (k + q')
  obtain ⟨N₃, hN₃⟩ := exists_countsZeros (K := K) hd₀ k
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ := exists_hasRootsNear_of_strip k h.pos h.isSheets
    (fun b hb => (h.ne_zero b hb).1) h.exp_ne_one h.exists_le_prod hS hd₀ hd
  obtain ⟨K₂, δ₂, hK₂, hδ₂, h₂⟩ := exists_hasRootsNear_of_strip k h.pos h.isSheets_neg
    (fun b hb => (h.ne_zero b hb).2) (fun j hj he => h.exp_ne_one j hj (by
      rw [ofReal_neg, mul_neg, neg_mul, exp_neg, inv_eq_one] at he
      exact he)) (fun j μ hj hμ he => h.exists_le_prod_neg j μ hj hμ
        (he.trans (by push_cast; ring_nf))) hS hd₀ hd
  obtain ⟨K₃, δ₃, hK₃, hδ₃, h₃⟩ := h.exists_norm_coeff_le hS hd₀ hd
  obtain ⟨K₄, hK₄, h₄⟩ := exists_norm_root_le k
  set e := k + q + q' + 1 with he
  set G := K₃ * K₄ with hG
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le hK₃ hK₄
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀2, hδ₀3, hδ₀'⟩ : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₂ ∧ δ₀ ≤ δ₃ ∧ δ₀ ≤ 1 :=
    ⟨min (min δ₁ δ₂) (min δ₃ 1), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set p₀ := δ₀ / (2 * G) with hp₀
  have hp₀0 : 0 < p₀ := by positivity
  have hp₀G : G * p₀ = δ₀ / 2 := by rw [hp₀]; field_simp
  set M := N₁ + N₂ + N₃ with hM
  refine ⟨1 + 2 * G * (K₁ + K₂), δ₀, M + e * (e * e) + ⌈(p₀ ^ (e * (e * e)))⁻¹⌉₊ + 1, by omega, hδ₀,
    fun r η δ w A hr hη hηr hδ hw hw' hw₀ hper hstrip => ?_⟩
  set N := M + e * (e * e) + ⌈(p₀ ^ (e * (e * e)))⁻¹⌉₊ + 1 with hN
  have hNe : e * (e * e) ≤ N := by omega
  have hr0 : (p₀ ^ (e * (e * e)))⁻¹ ≤ r := by
    refine (Nat.le_ceil _).trans (le_trans ?_ hr)
    exact_mod_cast (by omega : ⌈(p₀ ^ (e * (e * e)))⁻¹⌉₊ ≤ N)
  have hr1 : 1 ≤ r := le_trans (by exact_mod_cast (by omega : 1 ≤ N)) hr
  have hpow {n : ℕ} (hn : n ≤ N) : η * r ^ n ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hn) hη.le).trans hηr
  have hpowM {n : ℕ} (hn : n ≤ M) : η * r ^ n ≤ η * r ^ M :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hn) hη.le
  have hMN : η * r ^ M ≤ η * r ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) hη.le
  have hNr {n : ℕ} (hn : n ≤ N) : (n : ℝ) ≤ r := le_trans (by exact_mod_cast hn) hr
  have hx0 : 0 < η * r ^ M := by positivity
  obtain ⟨p, hp, hpp₀, hpx, hpN⟩ : ∃ p, 0 < p ∧ p ≤ p₀ ∧ p ^ (e * (e * e)) = η * r ^ M ∧
      p ≤ (η * r ^ N) ^ (1 / (N : ℝ)) := by
    have he0 : e * (e * e) ≠ 0 := by positivity
    refine ⟨(η * r ^ M) ^ (((e * (e * e) : ℕ) : ℝ)⁻¹), by positivity, ?_,
      Real.rpow_inv_natCast_pow hx0.le he0, ?_⟩
    · have h5 : η * r ^ M ≤ p₀ ^ (e * (e * e)) := by
        have h6 := mul_le_mul_of_nonneg_left hr0 hx0.le
        rw [← div_eq_mul_inv, mul_assoc, ← pow_succ] at h6
        exact (div_le_one (by positivity)).1 (h6.trans (hpow (by omega)))
      exact (Real.rpow_le_rpow hx0.le h5 (by positivity)).trans_eq
        (Real.pow_rpow_inv_natCast hp₀0.le he0)
    · refine (Real.rpow_le_rpow hx0.le hMN (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) hηr ?_)
      rw [one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hNe)
  set x := η * r ^ M with hx
  have hp₀1 : p₀ ≤ 1 / 2 := by
    rw [hp₀, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hp1 : p < 1 := by linarith
  set t := p ^ (e * e) with ht
  have hxt {m : ℕ} (hm : m < e) : x < t ^ m := by
    rw [← hpx, ht, ← pow_mul, mul_comm e (e * e)]
    exact pow_lt_pow_right_of_lt_one₀ hp hp1 (Nat.mul_lt_mul_of_pos_left hm (by positivity))
  have hxt' : x ≤ t := by
    rw [← hpx]
    exact pow_le_pow_of_le_one hp.le hp1.le (Nat.le_mul_of_pos_left _ (by positivity))
  have hpe {n : ℕ} (hn : 0 < n) : p ^ n ≤ p := pow_le_of_le_one hp.le hp1.le hn.ne'
  have ht0 : 0 < t := by positivity
  have htp : t ≤ p := hpe (by positivity)
  have hte : t ≤ p ^ e :=
    pow_le_pow_of_le_one hp.le hp1.le (Nat.le_mul_of_pos_left _ (by positivity))
  have hρ : G * p ^ e ≤ δ₀ / 2 :=
    (mul_le_mul_of_nonneg_left ((hpe (by positivity)).trans hpp₀) (by positivity)).trans_eq hp₀G
  have hpδ₀ : p ≤ δ₀ := by
    have h5 : p₀ ≤ G * p₀ := le_mul_of_one_le_left hp₀0.le hG1
    linarith
  -- the polynomials over the two ends and over the cylinder between them
  obtain ⟨Q, hQ, hQD, hQφ⟩ := hN₁ r η _ w A (hNr (by omega)) hη (hpow (by omega))
    (isOpen_lt continuous_const continuous_re) hw
  obtain ⟨Q', hQ', hQD', hQφ'⟩ := hN₂ r η _ w A (hNr (by omega)) hη (hpow (by omega))
    (isOpen_lt continuous_re continuous_const) hw'
  have hQn : IsNearlyHolomorphic τ φ S' x (k + q) Q := by
    refine ⟨fun b hb => ⟨(hQD b hb).1.monic, (hQD b hb).1.natDegree_eq⟩, hQ, fun j b hb => ?_,
      fun j b hb => ((hQD b hb).2 j).2.trans (hpowM (by omega)), fun j => ⟨N₁, fun b hb =>
        ((hQD b hb).2 j).1⟩⟩
    exact hQφ b hb (b + τ * I) (by simpa using hb) φ (hper b) j
  have hQn' : IsNearlyHolomorphic τ (-φ) S' x (k + q') fun b => Q' (-b) := by
    have hneg {b : ℂ} (hb : S' < b.re) : -b ∈ {b : ℂ | b.re < -S'} := neg_lt_neg hb
    refine ⟨fun b hb => ⟨(hQD' _ (hneg hb)).1.monic, (hQD' _ (hneg hb)).1.natDegree_eq⟩,
      fun j => (hQ' j).comp contDiff_neg.contDiffOn fun b hb => hneg hb, fun j b hb => ?_,
      fun j b hb => ?_, fun j => ⟨N₂, fun b hb => ((hQD' _ (hneg hb)).2 j).1⟩⟩
    · refine hQφ' (-b) (hneg hb) (-(b + τ * I)) (hneg (by simpa using hb)) (-φ) (fun z hz => ?_) j
      have h5 (z : ℂ) : exp (φ * I) * (exp ((-φ : ℝ) * I) * z) = z := by
        rw [← mul_assoc, ← exp_add, ofReal_neg, neg_mul, add_neg_cancel, exp_zero, one_mul]
      have h6 := hper (-(b + τ * I)) (exp ((-φ : ℝ) * I) * z) (by
        rwa [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← mem_ball_zero_iff])
      rw [neg_add_rev, neg_add_cancel_comm, h5] at h6
      rw [neg_add_rev]
      exact ⟨h6.1.symm, fun y => by rw [h6.2, h5]⟩
    · rw [(PlaneVortex.wirtinger_comp_neg (fun b => (Q' b).coeff j) b).2, norm_neg]
      exact ((hQD' _ (hneg hb)).2 j).2.trans (hpowM (by omega))
  obtain ⟨R, hR, hRc⟩ : ∃ R : ℂ → ℂ[X], (k ≠ 0 → ∀ b : ℂ, |b.re| < S' + 3 →
      CountsZeros (fun z => w (b, z)) d₀ x k (R b) ∧ ∀ j, ‖(R b).coeff j‖ ≤ N₃ ∧
        ‖wirtingerBar (fun b => (R b).coeff j) b‖ ≤ x ∧
          (R (b + τ * I)).coeff j * exp (k * φ * I) = exp (j * φ * I) * (R b).coeff j) ∧
      (k ≠ 0 → ∀ j, ContDiffOn ℝ 1 (fun b => (R b).coeff j) {b | |b.re| < S' + 3}) := by
    rcases eq_or_ne k 0 with hk | hk
    · exact ⟨0, fun h => absurd hk h, fun h => absurd hk h⟩
    · obtain ⟨R, g1, g2, g3⟩ := hN₃ r η _ w A (hNr (by omega)) hη (hpow (by omega))
        (isOpen_lt (by fun_prop) continuous_const) (hw₀ hk)
      exact ⟨R, fun _ b hb => ⟨(g2 b hb).1.mono (hpowM (by omega)), fun j => ⟨((g2 b hb).2 j).1,
        ((g2 b hb).2 j).2.trans (hpowM (by omega)), g3 b hb (b + τ * I) (by simpa using hb) φ
          (fun z hz => hper b z (ball_subset_ball hd hz)) j⟩⟩, fun _ => g1⟩
  have h58 : ball (0 : ℂ) (5 / 8 * d) ⊆ ball 0 (3 / 4 * d) := ball_subset_ball (by linarith)
  have hb' (b : ℂ) (hb1 : S' < b.re) (hb2 : b.re < S' + 1) :=
    hstrip b hb1 (hb2.trans (by linarith))
  have hf (b : ℂ) (hb : S' < b.re) : CountsZeros (fun z => w (b, z)) d x (k + q) (Q b) :=
    (hQD b hb).1.mono (hpowM (by omega))
  have hf' (b : ℂ) (hb : S' < b.re) : CountsZeros (fun z => w (-b, z)) d x (k + q') (Q' (-b)) :=
    (hQD' (-b) (neg_lt_neg hb)).1.mono (hpowM (by omega))
  -- the cylinder between the ends
  have hroots (hk : k ≠ 0) (b : ℂ) (hb : |b.re| < S' + 1) : ∃ y : Fin k → ℂ,
      R b = ∏ i, (X - C (y i)) ∧ ∀ i, ‖y i‖ ≤ G * p ^ e := by
    have h5 := h₃ (f := fun b z => w (b, z)) ht0 hxt' (hxt (m := k + q) (by omega))
      (hxt (m := k + q') (by omega)) (hxt (m := k) (by omega)) (htp.trans hpδ₀) hδ₀3 hδ hQn hQn'
      (hR hk) (hRc hk) (fun b hb1 hb2 => ⟨hf b hb1, hf' b hb1,
        ⟨(hb' b hb1 hb2).1.1.mono (by linarith) le_rfl, fun z hz => (hb' b hb1 hb2).1.2 z (h58 hz)⟩,
        (hb' b hb1 hb2).2.1.mono (by linarith) le_rfl,
        fun z hz => (hb' b hb1 hb2).2.2 z (h58 hz)⟩) b hb
    have h6 := (hR hk b (hb.trans (by linarith))).1
    have h7 : K₃ * t ≤ 1 := by
      have h8 : K₃ * t ≤ G * p := mul_le_mul (le_mul_of_one_le_right (by linarith) hK₄) htp ht0.le
        (by positivity)
      linarith [mul_le_mul_of_nonneg_left hpp₀ (zero_le_one.trans hG1)]
    obtain ⟨y, hy, hyp⟩ := h₄ h6.monic h6.natDegree_eq (by positivity) h7 h5
    refine ⟨y, hy, fun i => (hyp i).trans ?_⟩
    have h9 := mul_pow_rpow_le hp.le hp1.le hK₃ hk (by omega : k ≤ e) e
    rw [hG, mul_comm K₃ K₄, mul_assoc]
    exact mul_le_mul_of_nonneg_left h9 (by linarith)
  have hconv {m : ℕ} (hm : m < e) {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ K₁ + K₂) {f : ℂ → ℂ}
      {y : Fin m → ℂ}
      (H : HasRootsNear f (5 / 8 * d) (t + K * (δ + (G * p ^ e + t) ^ (1 / (m : ℝ)))) y) :
      HasRootsNear f (5 / 8 * d) ((1 + 2 * G * (K₁ + K₂)) * δ +
        (1 + 2 * G * (K₁ + K₂)) * (η * r ^ N) ^ (1 / (N : ℝ))) y := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨fun x hx h0 => (H.1 x hx h0).elim fun i => i.elim0,
        fun z s hs hz _ => H.2 z s hs hz fun i => i.elim0⟩
    · refine H.mono le_rfl ?_
      have h5 : (G * p ^ e + t) ^ (1 / (m : ℝ)) ≤ 2 * G * p ^ 1 := by
        refine (Real.rpow_le_rpow (by positivity) ?_ (by positivity)).trans
          (mul_pow_rpow_le hp.le hp1.le (by linarith) hm0 hm.le 1)
        rw [mul_one]
        linarith [hte, le_mul_of_one_le_left (pow_nonneg hp.le e) hG1]
      rw [pow_one] at h5
      have h6 : K * (δ + (G * p ^ e + t) ^ (1 / (m : ℝ))) ≤
          (K₁ + K₂) * (2 * G * δ + 2 * G * (η * r ^ N) ^ (1 / (N : ℝ))) := by
        refine mul_le_mul hK (add_le_add (le_mul_of_one_le_left hδ (by linarith)) (h5.trans
          (mul_le_mul_of_nonneg_left hpN (by positivity)))) (by positivity) (by linarith)
      linarith
  have hRb (hk : k ≠ 0) (b : ℂ) (hb : |b.re| < S' + 1) :
      CountsZeros (fun z => w (b, z)) d₀ x k (R b) ∧ ∀ z, (R b).eval z = 0 → ‖z‖ ≤ G * p ^ e := by
    refine ⟨(hR hk b (hb.trans (by linarith))).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hyp⟩ := hroots hk b hb
    rw [hy, eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact hi ▸ hyp i
  refine ⟨fun b hb => ⟨hconv (by omega) (by linarith) (by linarith) (h₁ (f := fun b z => w (b, z))
    (Q := Q) (R := R) ht0 hxt' (hxt (by omega)) (hxt (by omega)) (htp.trans hpδ₀) hδ₀1 hδ
    (by positivity) (by linarith) hQn hf (fun b hb1 hb2 => ?_) b hb), hconv (by omega)
      (by linarith) (by linarith) (h₂ (f := fun b z => w (-b, z)) (Q := fun b => Q' (-b))
        (R := fun b => R (-b)) ht0 hxt' (hxt (by omega)) (hxt (by omega)) (htp.trans hpδ₀) hδ₀2 hδ
        (by positivity) (by linarith) hQn' hf' (fun b hb1 hb2 => ?_) b hb)⟩, fun hk b hb => ?_⟩
  · have hb3 : |b.re| < S' + 1 := abs_lt.2 ⟨by linarith, hb2⟩
    exact ⟨(hb' b hb1 hb2).1.1.mono (by linarith) le_rfl,
      fun z hz => (hb' b hb1 hb2).1.2 z (h58 hz), fun hk => hRb hk b hb3⟩
  · have hb3 : |(-b).re| < S' + 1 := abs_lt.2 ⟨by simpa using hb2, by rw [neg_re]; linarith⟩
    exact ⟨(hb' b hb1 hb2).2.1.mono (by linarith) le_rfl,
      fun z hz => (hb' b hb1 hb2).2.2 z (h58 hz), fun hk => hRb hk (-b) hb3⟩
  · obtain ⟨y, hy, hyp⟩ := hroots hk b hb
    refine (((hRb hk b hb).1.hasRootsNear y hy t ht0.le (hxt (by omega))).of_norm_sub_le ht0.le
      (y' := 0) (δ := G * p ^ e) fun i => by simpa using hyp i).mono le_rfl ?_
    have h5 : G * p ^ e ≤ G * (η * r ^ N) ^ (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left ((hpe (by positivity)).trans hpN) (by positivity)
    have h6 : G * (η * r ^ N) ^ (1 / (N : ℝ)) ≤
        2 * G * (K₁ + K₂) * (η * r ^ N) ^ (1 / (N : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith

end SeibergWitten.VortexPosition

/-
Estimates near the lines of zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowStability
import Canon.Lemmas.SeibergWitten.ZeroLine.BoundedPair
import Canon.Lemmas.SeibergWitten.ZeroLine.PotentialBounds

/-!
# Local estimates near the lines of zeros

Over a flat region near a line of zeros of the perturbation take a solution that is near the
solutions on the planes across the line, and a parameter `ρ` whose square is comparable to the rate
of the perturbation. The linearised equations bound the variations over the region with the norm
with exponent four, and the fast parts with the factor `ρ ^ (2 / 3)`. The directions of the slow
part may differ from those at the line by a multiple of the distance from it.

## Main result

* `SeibergWitten.ZeroLine.IsNearSlices.exists_hasLocalEstimates`: the estimates.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The sizes of the solutions on the planes, if the coordinates are bounded. -/
private theorem exists_size_bounds {κ : ℝ} (hκ : 0 < κ) {K : ℝ} (hK : 1 ≤ K) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {μ : ℂ} {c ρ : ℝ} {g : ℂ → ℝ}, 1 ≤ ρ → ρ ^ 2 ≤ K * ‖μ‖ → ‖μ‖ ≤ K * ρ ^ 2 → |c| ≤ K * ρ ^ 2 →
      IsPotential κ c μ g → ∀ z : ℂ, ‖z‖ ≤ K → fieldSize c μ z ≤ M * ρ ^ 2 ∧
        ρ ^ 2 * ‖z‖ ^ 2 ≤ M * ‖betaSection μ g z‖ ^ 2 ∧
          (ρ ^ (2 / 3 : ℝ)) ^ 2 ≤ M * fieldSize c μ z := by
  set L : ℝ := K + 2 * K ^ 2 / κ with hL
  have hK0 : 0 < K := by linarith
  have hL1 : 2 * K ^ 2 / κ ≤ L := by linarith
  have hLK : K ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 1 ≤ L := hK.trans hLK
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hM : 3 * K ^ 2 ≤ 4 * K ^ 2 * (L + K ^ 2) := by nlinarith
  refine ⟨4 * K ^ 2 * (L + K ^ 2), by nlinarith, fun {μ c ρ g} hρ h1 h2 hc hg z hz => ?_⟩
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have hμ0 : 0 < ‖μ‖ := pos_of_mul_pos_right (by linarith : 0 < K * ‖μ‖) hK0.le
  have hμ : μ ≠ 0 := norm_pos_iff.1 hμ0
  have hl0 : 0 < L * ρ ^ 2 := by positivity
  have hμz : ‖μ‖ * ‖z‖ ≤ K ^ 2 * ρ ^ 2 := by
    refine (mul_le_mul h2 hz (norm_nonneg z) (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · have h3 : ‖μ‖ ^ (2 / 3 : ℝ) ≤ K * ρ ^ 2 := by
      refine (Real.rpow_le_rpow hμ0.le h2 (by norm_num)).trans
        (Real.rpow_le_self_of_one_le ?_ (by norm_num))
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
    unfold fieldSize
    nlinarith
  · have h3 : ‖μ‖ ^ 2 ≤ K ^ 2 * (ρ ^ 2) ^ 2 :=
      (pow_le_pow_left₀ hμ0.le h2 2).trans_eq (mul_pow _ _ _)
    have hl : 2 * ‖μ‖ ^ 2 ≤ κ * (L * ρ ^ 2) ^ 3 := by
      rw [div_le_iff₀ hκ] at hL1
      have h4 : L * (ρ ^ 2) ^ 2 ≤ (L * ρ ^ 2) ^ 3 := by
        rw [mul_pow]
        exact mul_le_mul (le_self_pow₀ hL0 (by simp)) (pow_le_pow_right₀ hρ2 (by simp))
          (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h4 hκ.le, mul_le_mul_of_nonneg_right hL1
        (sq_nonneg (ρ ^ 2))]
    have h4 := hg.exp_le hκ hμ hl0 (hc.trans (mul_le_mul_of_nonneg_right hLK (by positivity))) hl z
    have h5 : growth (L * ρ ^ 2) μ z ≤ (L + K ^ 2) * ρ ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← mul_pow, add_mul]
      nlinarith [mul_nonneg hl0.le (mul_nonneg hμ0.le (norm_nonneg z)),
        pow_le_pow_left₀ (mul_nonneg hμ0.le (norm_nonneg z)) hμz 2,
        mul_nonneg hl0.le (mul_nonneg (sq_nonneg K) (sq_nonneg ρ))]
    rw [le_div_iff₀ (by positivity)] at h4
    have hE := Real.exp_pos (2 * g z)
    have h6 : Real.exp (2 * g z) * ‖z‖ ^ 2 ≤ 4 * ((L + K ^ 2) * ρ ^ 2) := by
      have h7 : 0 ≤ Real.exp (2 * g z) * (4 * κ * (L * ρ ^ 2))⁻¹ := by positivity
      linarith
    rw [(norm_sections_sq μ g z).2, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hE]
    have h7 : (ρ ^ 2) ^ 2 ≤ K ^ 2 * ‖μ‖ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (mul_pow _ _ _)
    calc ρ ^ 2 * ‖z‖ ^ 2 * Real.exp (2 * g z)
        = ρ ^ 2 * (Real.exp (2 * g z) * ‖z‖ ^ 2) := by ring
      _ ≤ ρ ^ 2 * (4 * ((L + K ^ 2) * ρ ^ 2)) := by gcongr
      _ = 4 * (L + K ^ 2) * (ρ ^ 2) ^ 2 := by ring
      _ ≤ 4 * (L + K ^ 2) * (K ^ 2 * ‖μ‖ ^ 2) := by gcongr
      _ = 4 * K ^ 2 * (L + K ^ 2) * ‖μ‖ ^ 2 := by ring
  · have h3 : (ρ ^ (2 / 3 : ℝ)) ^ 2 ≤ K * ‖μ‖ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm,
        Real.rpow_mul (by linarith), Real.rpow_natCast]
      refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans ?_
      rw [Real.mul_rpow hK0.le hμ0.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hK (by norm_num))
        (by positivity)
    refine h3.trans (mul_le_mul (by linarith) ?_ (by positivity) (by linarith))
    exact le_add_of_nonneg_left (by positivity)

/-- Products with nearby vectors. -/
private theorem norm_mul_sub_le {a b a' b' : Fin 3 → ℝ} {δ : ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (ha' : ‖a' - a‖ ≤ δ) (hb' : ‖b' - b‖ ≤ δ) (q : ℍ[ℝ]) :
    ‖imQ a' * q * imQ b' - imQ a * q * imQ b‖ ≤ 4 * δ * (1 + δ) * ‖q‖ := by
  have h (a a' : Fin 3 → ℝ) : imQ a' - imQ a = imQ (a' - a) := (map_sub imQCLM a' a).symm
  have h1 : ‖imQ a' - imQ a‖ ≤ 2 * δ := by
    rw [h]
    exact (norm_imQ_le (a := _)).trans (by linarith)
  have h2 : ‖imQ b' - imQ b‖ ≤ 2 * δ := by
    rw [h]
    exact (norm_imQ_le (a := _)).trans (by linarith)
  have h3 : imQ a' * q * imQ b' - imQ a * q * imQ b =
      (imQ a' - imQ a) * q * imQ b + (imQ a' - imQ a) * q * (imQ b' - imQ b) +
        imQ a * q * (imQ b' - imQ b) := by
    noncomm_ring
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ha'
  rw [h3]
  refine norm_add₃_le.trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ ha, norm_imQ hb, one_mul,
    mul_one]
  have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg q)
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg q)
  have h6 := mul_le_mul h4 h2 (norm_nonneg _) (by positivity)
  linarith

/-- Slow parts for nearby directions. -/
private theorem norm_slowHalf_sub_le {v m n v' m' : Fin 3 → ℝ} {δ : ℝ} (hv : v ⬝ᵥ v = 1)
    (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) (hv' : ‖v' - v‖ ≤ δ) (hm' : ‖m' - m‖ ≤ δ) (s : ℝ)
    (V : SpinorPair) : ‖slowHalf s v' m' n V - slowHalf s v m n V‖ ≤ 4 * δ * (1 + δ) * ‖V‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hv'
  have hn' : ‖n - n‖ ≤ δ := by rwa [sub_self, norm_zero]
  have h1 {a b a' b' : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (ha' : ‖a' - a‖ ≤ δ)
      (hb' : ‖b' - b‖ ≤ δ) (q : ℍ[ℝ]) :
      ‖alphaPart a' b' q - alphaPart a b q‖ ≤ 4 * δ * (1 + δ) * ‖q‖ ∧
        ‖betaPart a' b' q - betaPart a b q‖ ≤ 4 * δ * (1 + δ) * ‖q‖ := by
    have h2 := norm_mul_sub_le ha hb ha' hb' q
    have h3 : alphaPart a' b' q - alphaPart a b q =
        -(1 / 2 : ℝ) • (imQ a' * q * imQ b' - imQ a * q * imQ b) := by
      rw [alphaPart, alphaPart]
      module
    have h4 : betaPart a' b' q - betaPart a b q =
        (1 / 2 : ℝ) • (imQ a' * q * imQ b' - imQ a * q * imQ b) := by
      rw [betaPart, betaPart]
      module
    rw [h3, h4, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
    constructor <;> linarith [norm_nonneg (imQ a' * q * imQ b' - imQ a * q * imQ b)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add, ← mul_pow,
    ← mul_pow, slowHalf, slowHalf]
  split_ifs
  · exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 hm hv hm' hv' V.fst).1 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h1 hv hn hv' hn' V.snd).1 2)
  · exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 hv hv hv' hv' V.fst).2 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h1 hm hn hm' hn' V.snd).2 2)

/-- The fast part for other directions, which are near `v` and `-v` at the zero of `z`. -/
private theorem norm_sub_slowHalf_le {v n v' m' : Fin 3 → ℝ} {z : ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hz : ‖z‖ ≤ K) (hv' : ‖v' - v‖ ≤ K * ‖z‖)
    (hm' : ‖m' + v‖ ≤ K * ‖z‖) (s : ℝ) (V : SpinorPair) :
    ‖V - slowHalf s v' m' n V‖ ≤ 9 * K ^ 4 *
      (‖z‖ * ‖slowHalf s v (-v) n V‖ + ‖V - slowHalf s v (-v) n V‖) := by
  have hK0 : 0 ≤ K := by linarith
  have h1 := norm_slowHalf_sub_le hv (m := -v) (by simpa using hv) hn hv'
    (by rwa [sub_neg_eq_add]) s V
  have h2 := norm_sub_le_norm_sub_add_norm_sub V (slowHalf s v (-v) n V) (slowHalf s v' m' n V)
  rw [norm_sub_rev (slowHalf s v (-v) n V)] at h2
  have h3 := norm_le_norm_add_norm_sub' V (slowHalf s v (-v) n V)
  set x := ‖slowHalf s v (-v) n V‖
  set y := ‖V - slowHalf s v (-v) n V‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz0 := norm_nonneg z
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h4 : 4 * (K * ‖z‖) * (1 + K * ‖z‖) ≤ 8 * K ^ 3 * ‖z‖ := by
    have h5 : 1 + K * ‖z‖ ≤ 2 * K ^ 2 := by nlinarith
    calc 4 * (K * ‖z‖) * (1 + K * ‖z‖) ≤ 4 * (K * ‖z‖) * (2 * K ^ 2) := by gcongr
      _ = 8 * K ^ 3 * ‖z‖ := by ring
  have h5 := h1.trans (mul_le_mul h4 h3 (norm_nonneg V) (by positivity))
  have h6 : 8 * K ^ 3 * ‖z‖ * (x + y) ≤ 8 * K ^ 4 * (‖z‖ * x + y) := by
    have h7 : ‖z‖ * x ≤ K * (‖z‖ * x) := le_mul_of_one_le_left (by positivity) hK
    have h8 : ‖z‖ * y ≤ K * y := by gcongr
    calc 8 * K ^ 3 * ‖z‖ * (x + y) = 8 * K ^ 3 * (‖z‖ * x + ‖z‖ * y) := by ring
      _ ≤ 8 * K ^ 3 * (K * (‖z‖ * x) + K * y) := by gcongr
      _ = 8 * K ^ 4 * (‖z‖ * x + y) := by ring
  have h7 : y ≤ K ^ 4 * (‖z‖ * x + y) := by
    have h8 : 1 ≤ K ^ 4 := one_le_pow₀ hK
    nlinarith [mul_nonneg hz0 hx]
  linarith

/-- The sizes are not zero. -/
private theorem one_le_of_le_mul {K ρ r : ℝ} (hr : 0 < r) (hρ : 1 ≤ ρ) (h1 : ρ ^ 2 ≤ K * r)
    (h2 : r ≤ K * ρ ^ 2) : 1 ≤ K := by
  have hK : 0 < K := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h1) hr.le
  have h3 : r ≤ K ^ 2 * r := h2.trans ((mul_le_mul_of_nonneg_left h1 hK.le).trans_eq (by ring))
  by_contra h4
  nlinarith [mul_pos hr hK]

private theorem mul_add_le {ρ a b : ℝ} (hρ : 1 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (b + ρ * a) ≤ 2 * (ρ * a * (a + b) + b ^ 2) := by
  nlinarith [mul_le_mul_of_nonneg_right hρ (mul_nonneg ha hb), mul_nonneg ha hb,
    mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg a), sq_nonneg b]

private theorem sq_mul_sq_le {θ ρ M N z x y β F S w : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hθρ : θ ≤ ρ)
    (hw0 : 0 ≤ w) (hw : w ≤ N * (z * x + y)) (h1 : ρ ^ 2 * z ^ 2 ≤ M * β ^ 2) (h2 : θ ^ 2 ≤ M * F)
    (h3 : β ^ 2 * x ^ 2 + F * y ^ 2 ≤ S) : w ^ 2 * θ ^ 2 ≤ 2 * N ^ 2 * M * S := by
  have h4 : w ^ 2 ≤ N ^ 2 * (2 * (z ^ 2 * x ^ 2 + y ^ 2)) := by
    refine (pow_le_pow_left₀ hw0 hw 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (z * x - y)]) (sq_nonneg N)
  have h5 : θ ^ 2 * z ^ 2 ≤ M * β ^ 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ hθρ 2) (sq_nonneg z)).trans h1
  have h6 : θ ^ 2 * (z ^ 2 * x ^ 2 + y ^ 2) ≤ M * S := by
    linarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg x),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg y), mul_le_mul_of_nonneg_left h3 hM]
  linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg θ), mul_le_mul_of_nonneg_left h6 (sq_nonneg N)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The norm in mean square of a function over a flat region, from a bound in the coordinates. -/
private theorem pathMean_sq_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f)
    (hi : InjOn f D) {E : Type*} [NormedAddCommGroup E] {W : ℝ → Y → E} (hW : IsCompactPath W)
    (hW0 : ∀ t, ∀ y ∉ f '' D, W t y = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) {H : ℂ × ℂ → ℝ}
    (hH : Integrable H) (hH0 : ∀ p, 0 ≤ H p)
    (h : ∀ b z : ℂ, (b.im, z) ∈ D → ‖W (s * b.re) (f (b.im, z))‖ ^ 2 ≤ H (b, z)) :
    pathMean e W ^ 2 ≤ ∫ p, H p := by
  have h0 (b z : ℂ) : 0 ≤ D.indicator (fun p => ‖W (s * b.re) (f p)‖ ^ 2) (b.im, z) :=
    indicator_nonneg (fun p _ => sq_nonneg _) _
  rw [hf.pathMean_sq_eq he hi hW.1 hW.2 hW0 hs]
  refine (integral_mono_of_nonneg (.of_forall fun b => integral_nonneg (h0 b)) hH.integral_prod_left
    ?_).trans_eq (integral_prod _ hH).symm
  filter_upwards [hH.prod_right_ae] with b hb
  exact integral_mono_of_nonneg (.of_forall (h0 b)) hb
    (.of_forall fun z => indicator_apply_le' (h b z) fun _ => hH0 _)

/-- **Local estimates near a line of zeros**: a pair near the solutions on the planes satisfies the
estimates for slow and fast parts over the region. How near it has to be does not depend on the
frame. -/
theorem IsNearSlices.exists_hasLocalEstimates {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
    ∀ K : ℝ, ∃ C : ℝ, ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ}
      {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {v' m' : ℝ → Y → Fin 3 → ℝ} {ρ : ℝ},
      IsNearSlices he u v m n w D f κ ε μ c g A φ → 1 ≤ ρ → ρ ^ 2 ≤ K * ‖μ‖ → ‖μ‖ ≤ K * ρ ^ 2 →
      (∀ p ∈ D, |c p.1| ≤ K * ρ ^ 2 ∧ ‖p.2‖ ≤ K) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      Continuous (fun p : ℝ × Y => v' p.1 p.2) → Continuous (fun p : ℝ × Y => m' p.1 p.2) →
      (∀ t, ∀ p ∈ D, ‖v' t (f p) - v‖ ≤ K * ‖p.2‖ ∧ ‖m' t (f p) + v‖ ≤ K * ‖p.2‖) →
        HasLocalEstimates he u v' m' {q : ℝ × Y | q.2 ∈ f '' D} C ρ (ρ ^ (2 / 3 : ℝ)) A φ := by
  obtain ⟨ε, C, hε, hC, h1⟩ := IsNearSlices.exists_isBoundedPair (Y := Y) hκ
  obtain ⟨B, hB, h2⟩ := exists_pathFour_sq_le_mul (Y := Y) (EuclideanSpace ℂ (Fin 2))
  refine ⟨ε, hε, fun {e he u} hu hu0 K => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  rcases lt_or_ge K 1 with hK | hK
  · exact ⟨0, fun {v m n w D f μ c g A φ v' m' ρ} h hρ hμ1 hμ2 => absurd hK (not_lt.2
      (one_le_of_le_mul (norm_pos_iff.2 h.rate_ne_zero) hρ hμ1 hμ2))⟩
  obtain ⟨M, hM, h3⟩ := exists_size_bounds hκ hK
  have hK0 : 0 ≤ K := by linarith
  refine ⟨8 * B * C ^ 2 * M + 9 * K ^ 4 * √(8 * B * C ^ 2 * K ^ 2 * M) +
    √(2 * (9 * K ^ 4) ^ 2 * M * C), fun {v m n w D f μ c g A φ v' m' ρ} h hρ hμ1 hμ2 hcz hA hφ hv'
      hm' hvm => ?_⟩
  have hf := h.isFlatRegion
  have hv1 := hf.dotProduct_line
  have hn1 := h.isFlatFrame.spinorDirection
  have hV0 {V : ℝ → Y → SpinorPair} (hV : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} V) (t : ℝ) (y : Y)
      (hy : y ∉ f '' D) : V t y = 0 := image_eq_zero_of_notMem_tsupport
    (f := fun q : ℝ × Y => V q.1 q.2) (x := (t, y)) fun h' => hy (hV.2.2 h')
  have hm0 (V : ℝ → Y → SpinorPair) : 0 ≤ pathMean e V := Real.sqrt_nonneg _
  have hs {x y : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)}
      (h0 : ∀ b z : ℂ, (b.im, z) ∉ D → x (b, z) = 0 ∧ y (b, z) = 0) (p : ℂ × ℂ)
      (hp : x p ≠ 0 ∨ y p ≠ 0) : (p.1.im, p.2) ∈ D := by
    by_contra hp'
    exact hp.elim (fun hp => hp (h0 p.1 p.2 hp').1) fun hp => hp (h0 p.1 p.2 hp').2
  have hS {x y : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)}
      (h0 : ∀ b z : ℂ, (b.im, z) ∉ D → x (b, z) = 0 ∧ y (b, z) = 0) (p : ℂ × ℂ)
      (hp : x p ≠ 0 ∨ y p ≠ 0) := h3 hρ hμ1 hμ2 (hcz _ (hs h0 p hp)).1 (h.isPotential p.1.im) p.2
        (hcz _ (hs h0 p hp)).2
  have e1 : 0 ≤ 8 * B * C ^ 2 * M := by positivity
  have e2 : 0 ≤ 9 * K ^ 4 * √(8 * B * C ^ 2 * K ^ 2 * M) := by positivity
  have e3 := Real.sqrt_nonneg (2 * (9 * K ^ 4) ^ 2 * M * C)
  refine ⟨fun V hV => ?_, fun V hV => ?_, fun U hU => ?_⟩
  · obtain ⟨x, y, hxy, h0, hnorm⟩ := h1 hn h hA hφ 1 (.inl rfl) V hV
    obtain ⟨hx, hy⟩ := hxy.isPlaneBounded (hm0 _) (hm0 _) hC hM hρ fun p hp =>
      (hS h0 p (.inl hp)).1
    have h4 := h2 he hf h.injOn hV.isCompactPath.1 (hV0 hV) hx hy fun b z hz => by
      have h5 := hnorm b z hz
      rw [one_mul] at h5
      rw [← h5.1, ← h5.2]
      exact norm_le_norm_add_norm_sub' _ _
    set a := pathMean e V
    set b := pathMean e (pathHessian he u 1 A φ V)
    have ha : 0 ≤ a := hm0 _
    have hb : 0 ≤ b := hm0 _
    calc pathFour e V ^ 2 ≤ B * (2 * C * (a + b) * (2 * C * M * (b + ρ * a))) := h4
      _ = 4 * B * C ^ 2 * M * ((a + b) * (b + ρ * a)) := by ring
      _ ≤ 4 * B * C ^ 2 * M * (2 * (ρ * a * (a + b) + b ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_add_le hρ ha hb) (by positivity)
      _ = 8 * B * C ^ 2 * M * (ρ * a * (a + b) + b ^ 2) := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · obtain ⟨x, y, hxy, h0, hnorm⟩ := h1 hn h hA hφ 1 (.inl rfl) V hV
    set W : ℝ → Y → SpinorPair := fun t y =>
      V t y - slowPart (v' t y) (m' t y) (direction he u y) (V t y) with hWdef
    have hW : IsCompactPath W :=
      hV.isCompactPath.sub (hV.isCompactPath.slowPart hv' hm' hn.continuous).1
    have hW' : IsCompactPath fun t y => (9 * K ^ 4)⁻¹ • W t y :=
      hW.of_eq_zero (hW.1.fun_const_smul (9 * K ^ 4)⁻¹) fun t y h => by rw [h, smul_zero]
    have hW0 (t : ℝ) (y : Y) (hy : y ∉ f '' D) : (9 * K ^ 4)⁻¹ • W t y = 0 := by
      rw [hWdef]
      simp only [hV0 hV t y hy, (isLinearMap_slowPart _ _ _).map_zero, sub_zero, smul_zero]
    obtain ⟨hx, hy⟩ := hxy.isPlaneBounded_smul (hm0 _) (hm0 _) hC hM hK fun p hp =>
      ⟨(hcz _ (hs h0 p hp)).2, (hS h0 p hp).1, (hS h0 p hp).2.1⟩
    have h4 := h2 he hf h.injOn hW'.1 hW0 hx hy fun b z hz => by
      have h5 := hnorm b z hz
      have h6 := norm_sub_slowHalf_le hK hv1 hn1 (hcz _ hz).2 (hvm b.re _ hz).1 (hvm b.re _ hz).2 1
        (V b.re (f (b.im, z)))
      rw [one_mul] at h5
      rw [h5.1, h5.2, slowHalf, if_pos one_pos] at h6
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
        hWdef, norm_smul]
      simpa only [h.direction_eq _ hz] using h6
    have h5 := Real.le_sqrt_of_sq_le (h4.trans_eq (show _ = 8 * B * C ^ 2 * K ^ 2 * M *
      (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) ^ 2 by ring))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (add_nonneg (hm0 _) (hm0 _))] at h5
    refine (hW'.pathFour_le_mul he (f := W) (show 0 ≤ 9 * K ^ 4 by positivity) fun t y => ?_).trans
      ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_)
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        mul_inv_cancel_left₀ (by positivity)]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hm0 _) (hm0 _))
  · obtain ⟨x, y, hxy, h0, hnorm⟩ := h1 hn h hA hφ (-1) (.inr rfl) U hU
    have hθ : 0 < ρ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hθρ : ρ ^ (2 / 3 : ℝ) ≤ ρ := Real.rpow_le_self_of_one_le hρ (by norm_num)
    set θ := ρ ^ (2 / 3 : ℝ)
    set W : ℝ → Y → SpinorPair := fun t y =>
      U t y - slowValue (v' t y) (m' t y) (direction he u y) (U t y) with hWdef
    have hW : IsCompactPath W :=
      hU.isCompactPath.sub (hU.isCompactPath.slowPart hv' hm' hn.continuous).2
    have hW0 (t : ℝ) (y : Y) (hy : y ∉ f '' D) : W t y = 0 := by
      rw [hWdef]
      simp only [hV0 hU t y hy, (isLinearMap_slowValue _ _ _).map_zero, sub_zero]
    have h4 := pathMean_sq_le he hf h.injOn hW hW0 (.inr rfl)
      (hxy.integrable.const_mul ((θ ^ 2)⁻¹ * (2 * (9 * K ^ 4) ^ 2 * M)))
      (fun p => mul_nonneg (by positivity) ((sq_nonneg _).trans (le_pairEnergy p).1))
      fun b z hz => by
        have h5 := hnorm b z hz
        have h6 := norm_sub_slowHalf_le hK hv1 hn1 (hcz _ hz).2 (hvm (-1 * b.re) _ hz).1
          (hvm (-1 * b.re) _ hz).2 (-1) (U (-1 * b.re) (f (b.im, z)))
        rw [h5.1, h5.2, slowHalf, if_neg (by norm_num)] at h6
        have h7 : ‖W (-1 * b.re) (f (b.im, z))‖ ≤ 9 * K ^ 4 * (‖z‖ * ‖x (b, z)‖ + ‖y (b, z)‖) := by
          rw [hWdef]
          simpa only [h.direction_eq _ hz] using h6
        obtain ⟨-, h8, h9⟩ := h3 hρ hμ1 hμ2 (hcz _ hz).1 (h.isPotential b.im) z (hcz _ hz).2
        have h10 := (le_pairEnergy (μ := μ) (c := c) (g := g) (x := x) (y := y) (b, z)).2.2.2
        have h11 := sq_mul_sq_le (by linarith) hθ.le hθρ (norm_nonneg _) h7 h8 h9 h10
        rwa [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    rw [integral_const_mul] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left hxy.integral_le (by positivity))
    have h6 : (θ * pathMean e W) ^ 2 ≤ 2 * (9 * K ^ 4) ^ 2 * M * C *
        pathMean e (pathHessian he u (-1) A φ U) ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg θ)).trans_eq ?_
      field_simp
    have h7 := Real.le_sqrt_of_sq_le h6
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hm0 _)] at h7
    refine h7.trans (mul_le_mul (by linarith) (by linarith [hm0 U]) (hm0 _) (by linarith))

end SeibergWitten.ZeroLine

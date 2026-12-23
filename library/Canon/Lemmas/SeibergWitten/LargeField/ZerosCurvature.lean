/-
The curvature of solutions for a large perturbation with zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.LargeField.ZerosBeta
import Canon.Lemmas.SeibergWitten.LargeField.ZerosIntegral

/-!
# The curvature of a solution is bounded by the energy

Let `ξ` be the vector of the spinor of a solution on `Y` with the perturbation `r v - b` for large
`r`, where the field `v` may have zeros.  The curvature of the solution is `r (ξ - v) + b`.  We
bound its integral by the integral of the product of `r (v - ξ)` with a form that is positive on
`v`.  The part of the integral near the zeros of `v` is at most of order `log r` if they lie on
curves, and bounded if they are isolated.

## Main results

* `SeibergWitten.LargeField.exists_integral_norm_spinorVector_sub_le`: the bound for zeros on
  curves.
* `SeibergWitten.LargeField.exists_integral_norm_spinorVector_sub_le_family`: the bound for isolated
  zeros, with one constant for a smooth family.
-/

open scoped ContDiff
open Manifold MeasureTheory MonopoleFloer Quaternion FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The vector of a spinor is `(|α|² - |β|²) v` up to `2 |α| |β|`. -/
theorem norm_spinorVector_sub_smul_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (φ : ℍ[ℝ]) : ‖spinorVector n φ - (‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2) • v‖ ≤
      2 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by
  set α := alphaPart v n φ with hα
  set β := betaPart v n φ with hβ
  have hs (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h1 : imQ (spinorVector n φ - (‖α‖ ^ 2 - ‖β‖ ^ 2) • v) =
      α * imQ n * star β + β * imQ n * star α := by
    have h2 : α * imQ n * star α = ‖α‖ ^ 2 • imQ v := by
      rw [← imQ_mul_alphaPart hv hn, mul_assoc, hs, Quaternion.mul_coe_eq_smul]
    have h3 : β * imQ n * star β = -(‖β‖ ^ 2 • imQ v) := by
      rw [← neg_neg (β * imQ n), ← imQ_mul_betaPart hv hn, neg_mul, mul_assoc, hs,
        Quaternion.mul_coe_eq_smul]
    have h4 : imQ (spinorVector n φ) = (α + β) * imQ n * star (α + β) := by
      rw [imQ_spinorVector, hα, hβ, alphaPart_add_betaPart]
    rw [sub_eq_add_neg, ← neg_smul, imQ_add, imQ_smul, h4, star_add, add_mul, add_mul, mul_add,
      mul_add, h2, h3]
    module
  have h2 : ‖imQ (spinorVector n φ - (‖α‖ ^ 2 - ‖β‖ ^ 2) • v)‖ ≤ 2 * (‖α‖ * ‖β‖) := by
    rw [h1]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_mul, norm_star, norm_imQ hn]
    ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => le_trans ?_ h2
  rw [norm_imQ_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (f := fun k => (spinorVector n φ - (‖α‖ ^ 2 - ‖β‖ ^ 2) • v) k *
    (spinorVector n φ - (‖α‖ ^ 2 - ‖β‖ ^ 2) • v) k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ k)

/-- The inequality behind the bound of the curvature by the energy. -/
theorem le_of_energy_bounds {c M A m h p x l : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hp : p ^ 2 ≤ A * h * m) (hx : x ≤ h + m + 2 * p)
    (hl : c / 2 * h - 3 * M * m - 6 * M * p ≤ l) :
    x ≤ 8 / c * l + (1 + 24 * M / c + (2 + 48 * M / c) ^ 2 * A) * m := by
  set D := 2 + 48 * M / c with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : D * p ≤ h + D ^ 2 * A * m := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h2 : (D * p) ^ 2 ≤ D ^ 2 * (A * h * m) := by
      rw [mul_pow]
      gcongr
    nlinarith [sq_nonneg (h - D ^ 2 * A * m), mul_nonneg (mul_nonneg (sq_nonneg D) hA)
      (mul_nonneg hh hm)]
  have h2 : 4 * h - 24 * M / c * m - 48 * M / c * p ≤ 8 / c * l := by
    calc 4 * h - 24 * M / c * m - 48 * M / c * p = 8 / c * (c / 2 * h - 3 * M * m - 6 * M * p) := by
          field_simp
          ring
      _ ≤ 8 / c * l := by gcongr
  rw [hD] at h1
  linarith

/-- The product with a vector is bounded by the largest components. -/
theorem abs_dotProduct_le (L x : Fin 3 → ℝ) : |L ⬝ᵥ x| ≤ 3 * (‖L‖ * ‖x‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (abs_mul (L i) (x i)).trans_le
    (mul_le_mul (norm_le_pi_norm L i) (norm_le_pi_norm x i) (abs_nonneg _)
      (norm_nonneg _))).trans_eq ?_
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hΩ hv hb

/-- The distance of the vector of the spinor of a solution from the field is bounded by its product
with a form that is positive on the field, up to a function that is small away from the zeros of
the field, with constants for a smooth family. -/
theorem exists_mul_norm_sub_spinorVector_le_family {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ K ε, 0 ≤ K ∧ 0 < ε ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ z B, IsPath (he p) (u p) (v p) (b p) r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y L, ‖L‖ ≤ M →
        c * √(v p y ⬝ᵥ v p y) - ε * r ^ (-(1 / 3) : ℝ) ≤ L ⬝ᵥ v p y →
        r * ‖v p y - spinorVector (direction (he p) (u p) y) ((z t).2 y)‖ ≤
          8 / c * (r * (L ⬝ᵥ (v p y - spinorVector (direction (he p) (u p) y) ((z t).2 y)))) +
            K * (√(v p y ⬝ᵥ v p y) ^ 2 + (r ^ (-(1 / 3) : ℝ)) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, h1⟩ := exists_norm_sq_spinor_le_sqrt_family hE hdir hn hΩ hv hb
  obtain ⟨κ, hκ, h2⟩ := exists_norm_sq_betaPart_le_of_le_family hE hdir hn hΩ hv hb
  set A := 1 + 1 / κ ^ 2
  set K₁ := κ * (1 + 24 * M / c + (2 + 48 * M / c) ^ 2 * A) * A
  set K₂ := (2 * κ + κ₁) * (1 + 24 * M / c) * (1 + κ ^ 2)
  refine ⟨K₁ + K₂, c / 2 * κ, by positivity, by positivity,
    fun p hp r hr z B hz hB t y L hL hLv => ?_⟩
  have hr0 : 0 < r := by linarith
  set s := r ^ (-(1 / 3) : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hrs : r * s ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hr0.ne'
  set w := √(v p y ⬝ᵥ v p y) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  set ξ := spinorVector (direction (he p) (u p) y) ((z t).2 y)
  have hF : 0 < w ^ 2 + s ^ 2 := by positivity
  have hvw : ‖v p y‖ ≤ w := (pi_norm_le_iff_of_nonneg hw0).2 fun k => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact Finset.single_le_sum (f := fun k => v p y k * v p y k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have hLx := abs_dotProduct_le L (v p y - ξ)
  have hKK {K : ℝ} (h : K ≤ K₁ + K₂) : K * (w ^ 2 + s ^ 2)⁻¹ ≤ (K₁ + K₂) * (w ^ 2 + s ^ 2)⁻¹ := by
    gcongr
  rcases lt_or_ge w (κ * s) with hws | hws
  · have h3 : ‖ξ‖ ≤ ‖(z t).2 y‖ ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => abs_spinorVector_le (hn p y) _ k
    have h4 : ‖v p y - ξ‖ ≤ (2 * κ + κ₁) * s := by
      linarith [norm_sub_le (v p y) ξ, h1 p hp r hr z B hz hB t y]
    have h5 : r * s ≤ (1 + κ ^ 2) * (w ^ 2 + s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hF]
      calc r * s * (w ^ 2 + s ^ 2) ≤ r * s * ((κ * s) ^ 2 + s ^ 2) := by gcongr
        _ = r * s ^ 3 * (1 + κ ^ 2) := by ring
        _ = 1 + κ ^ 2 := by rw [hrs, one_mul]
    have h6 : -(3 * (M * ‖v p y - ξ‖)) ≤ L ⬝ᵥ (v p y - ξ) := by
      refine neg_le_of_abs_le (hLx.trans ?_)
      gcongr
    have h7 : -(8 / c * (r * (L ⬝ᵥ (v p y - ξ)))) ≤ 24 * M / c * (r * ‖v p y - ξ‖) := by
      have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 8 / c * r)
      calc _ = -(8 / c * r * (L ⬝ᵥ (v p y - ξ))) := by ring
        _ ≤ -(8 / c * r * -(3 * (M * ‖v p y - ξ‖))) := neg_le_neg this
        _ = _ := by ring
    have h8 : (1 + 24 * M / c) * (r * ‖v p y - ξ‖) ≤ K₂ * (w ^ 2 + s ^ 2)⁻¹ := by
      calc (1 + 24 * M / c) * (r * ‖v p y - ξ‖) ≤ (1 + 24 * M / c) * (r * ((2 * κ + κ₁) * s)) := by
            gcongr
        _ = (2 * κ + κ₁) * (1 + 24 * M / c) * (r * s) := by ring
        _ ≤ (2 * κ + κ₁) * (1 + 24 * M / c) * ((1 + κ ^ 2) * (w ^ 2 + s ^ 2)⁻¹) := by gcongr
        _ = _ := by ring
    have h9 := hKK (le_add_of_nonneg_left (by positivity : 0 ≤ K₁))
    linarith
  · have hw1 : 0 < w := lt_of_lt_of_le (by positivity) hws
    obtain ⟨h3, h4⟩ := h2 p hp r hr z B hz hB t y w hw hws
    have hw2 : w ^ 2 = v p y ⬝ᵥ v p y :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hV : (w⁻¹ • v p y) ⬝ᵥ (w⁻¹ • v p y) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, ← hw2, smul_eq_mul, smul_eq_mul]
      field_simp
    have h5 := norm_spinorVector_sub_smul_le hV (hn p y) ((z t).2 y)
    have h6 := norm_sq_eq (φ := (z t).2 y) hV (hn p y)
    set V := w⁻¹ • v p y with hVd
    set α := ‖alphaPart V (direction (he p) (u p) y) ((z t).2 y)‖
    set β := ‖betaPart V (direction (he p) (u p) y) ((z t).2 y)‖
    set X := ξ - (α ^ 2 - β ^ 2) • V with hX
    set m := κ / (r * w ^ 2) with hm
    have hm0 : 0 < m := by positivity
    have hα : 0 ≤ α := norm_nonneg _
    have hβ : 0 ≤ β := norm_nonneg _
    have hvV : v p y = w • V := by rw [hVd, smul_smul, mul_inv_cancel₀ hw1.ne', one_smul]
    have hV1 : ‖V‖ ≤ 1 := by
      rw [hVd, norm_smul, norm_inv, Real.norm_of_nonneg hw0, inv_mul_le_iff₀ hw1, mul_one]
      exact hvw
    have hLV : c / 2 ≤ L ⬝ᵥ V := by
      rw [hVd, dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hw1]
      have := mul_le_mul_of_nonneg_left hws (by positivity : 0 ≤ c / 2)
      linarith
    have hLV' : L ⬝ᵥ V ≤ 3 * M := by
      refine (le_abs_self _).trans ((abs_dotProduct_le L V).trans ?_)
      gcongr
      exact (mul_le_mul hL hV1 (norm_nonneg _) hM).trans_eq (mul_one M)
    have hLX : L ⬝ᵥ X ≤ 6 * M * (α * β) := by
      refine (le_abs_self _).trans ((abs_dotProduct_le L X).trans ?_)
      have := mul_le_mul hL h5 (norm_nonneg _) hM
      linarith
    have hd : v p y - ξ = (w - α ^ 2 + β ^ 2) • V - X := by
      rw [hX, hvV]
      module
    have hmw : m ≤ w / κ ^ 2 := by
      rw [hm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc κ * κ ^ 2 = r * (κ * s) ^ 3 := by linear_combination -κ ^ 3 * hrs
        _ ≤ r * w ^ 3 := by gcongr
        _ = w * (r * w ^ 2) := by ring
    set h := w - α ^ 2 + β ^ 2 + m with hh
    have hβh : β ^ 2 * w ≤ h * m := by
      rw [hm, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc β ^ 2 * w * (r * w ^ 2) = r * w ^ 3 * β ^ 2 := by ring
        _ ≤ κ * (w - α ^ 2 + m) := h4
        _ ≤ κ * h := by
          gcongr
          linarith [sq_nonneg β]
        _ = h * κ := mul_comm _ _
    have hh0 : 0 ≤ h := by linarith [sq_nonneg β]
    have hαβ : (α * β) ^ 2 ≤ A * h * m := by
      have h7 : α ^ 2 ≤ A * w := by
        have : A * w = w + w / κ ^ 2 := by ring
        linarith [sq_nonneg β]
      calc (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
        _ ≤ A * w * β ^ 2 := by gcongr
        _ = A * (β ^ 2 * w) := by ring
        _ ≤ A * (h * m) := by gcongr
        _ = A * h * m := by ring
    have hx : ‖v p y - ξ‖ ≤ h + m + 2 * (α * β) := by
      rw [hd]
      refine (norm_sub_le _ _).trans (add_le_add ?_ h5)
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hV1 (abs_nonneg _)).trans ?_
      rw [mul_one, abs_le]
      constructor <;> linarith
    have hl : c / 2 * h - 3 * M * m - 6 * M * (α * β) ≤ L ⬝ᵥ (v p y - ξ) := by
      have h7 : L ⬝ᵥ (v p y - ξ) = h * (L ⬝ᵥ V) - m * (L ⬝ᵥ V) - L ⬝ᵥ X := by
        rw [hd, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      rw [h7]
      have h8 := mul_le_mul_of_nonneg_left hLV hh0
      have h9 := mul_le_mul_of_nonneg_left hLV' hm0.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left
      (le_of_energy_bounds hc hM (by positivity) hm0.le hh0 hαβ hx hl) hr0.le
    have h8 : r * m ≤ κ * A * (w ^ 2 + s ^ 2)⁻¹ := by
      have h8 : s ^ 2 ≤ 1 / κ ^ 2 * w ^ 2 := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← mul_pow, mul_comm s]
        gcongr
      rw [← div_eq_mul_inv, le_div_iff₀ hF]
      calc r * m * (w ^ 2 + s ^ 2) ≤ r * m * (w ^ 2 + 1 / κ ^ 2 * w ^ 2) := by gcongr
        _ = r * m * w ^ 2 * A := by ring
        _ = κ * A := by
          congr 1
          rw [hm]
          field_simp
    have h9 := hKK (le_add_of_nonneg_right (by positivity : 0 ≤ K₂))
    have h10 := mul_le_mul_of_nonneg_left h8
      (by positivity : 0 ≤ 1 + 24 * M / c + (2 + 48 * M / c) ^ 2 * A)
    linarith

/-- **The curvature of a solution is bounded by the energy**, up to an integral over the field.  Let
`l` be a form for which there are exact forms `dg` such that `l + dg` is bounded and almost bounded
below by a multiple of the field `v` along `v`.  The constants are those of a smooth family. -/
theorem exists_integral_norm_spinorVector_sub_le_add [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Λ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) {M c : ℝ} (hc : 0 < c)
    (hg : ∀ p ∈ Ω, ∀ ε > 0, ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y,
      ‖l p y + fun i => frameDeriv (e p) i g y‖ ≤ M ∧
        c * √(v p y ⬝ᵥ v p y) - ε ≤ (l p y + fun i => frameDeriv (e p) i g y) ⬝ᵥ v p y) :
    ∃ κ, 0 ≤ κ ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x, IsPath (he p) (u p) (v p) (b p) r (fun _ => x) →
      ∫ y, r * ‖spinorVector (direction (he p) (u p) y) (x.2 y) - v p y‖ ∂frameVolume (e p) ≤
        8 / c * ∫ y, r * (l p y ⬝ᵥ (v p y - spinorVector (direction (he p) (u p) y) (x.2 y)))
            ∂frameVolume (e p) + κ * (1 +
          ∫ y, (√(v p y ⬝ᵥ v p y) ^ 2 + (r ^ (-(1 / 3) : ℝ)) ^ 2)⁻¹ ∂frameVolume (e p)) := by
  obtain ⟨K, ε, hK, hε, hd'⟩ := exists_mul_norm_sub_spinorVector_le_family hE hdir hn hΩ hv hb
    (abs_nonneg M) hc
  obtain ⟨L₀, hL₀, hlL⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hl
  obtain ⟨B₀, hB₀, hbB⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hb
  obtain ⟨m, hm, hvol⟩ := hE.exists_frameVolume_le he hΩ
  set C₀ := 3 * ((|M| + L₀) * B₀) * m
  refine ⟨8 / c * C₀ + K, by positivity, fun p hp r hr x hx => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume (he p)
  have hint {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume (e p)) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlc := (hl.contMDiff p).continuous
  have hvc := (hv.contMDiff p).continuous
  have hbc := (hb.contMDiff p).continuous
  have hr0 : 0 < r := by linarith
  set s := r ^ (-(1 / 3) : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr0 _
  obtain ⟨g, hg, hgl⟩ := hg p hp (ε * s) (by positivity)
  obtain ⟨hxs, hxF, -⟩ := isPath_const_iff.1 hx
  have hξ (k : Fin 3) : Continuous fun y => spinorVector (direction (he p) (u p) y) (x.2 y) k :=
    ((isSmoothFunctionFamily_spinorVector (hdir p) (isSmoothFunctionFamily_const hxs.2) k).contMDiff
      0).continuous
  have hF (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => starCurvature (he p) (u p) x.1 y k :=
    (isSmoothFunctionFamily_starCurvature (hdir p) (isSmoothFunctionFamily_const hxs.1)
      k).contMDiff 0
  have hG : Continuous fun y i => frameDeriv (e p) i g y :=
    (FrameHodge.contMDiff_frameDeriv_pi (he p) hg).continuous
  obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_zero (he p) hg hF
    (sum_frameDeriv_starCurvature (hdir p) (hn p) hxs.1)
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ => hxs.2.continuous
  set ξ := fun y => spinorVector (direction (he p) (u p) y) (x.2 y)
  set G := fun y i => frameDeriv (e p) i g y
  have h3 (y : Y) :=
    hd' p hp r hr _ B hx (fun _ => hB ()) 0 y _ ((hgl y).1.trans (le_abs_self M)) (hgl y).2
  have h4 (y : Y) : r * ((l p y + G y) ⬝ᵥ (v p y - ξ y)) = r * (l p y ⬝ᵥ (v p y - ξ y)) +
      G y ⬝ᵥ b p y - ∑ k, frameDeriv (e p) k g y * starCurvature (he p) (u p) x.1 y k := by
    have h5 : ∑ k, frameDeriv (e p) k g y * starCurvature (he p) (u p) x.1 y k =
        -(r * (G y ⬝ᵥ (v p y - ξ y))) + G y ⬝ᵥ b p y := by
      simp only [hxF, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, ξ, G]
      ring
    rw [h5, add_dotProduct]
    ring
  have hξ' : Continuous ξ := continuous_pi hξ
  have hd : Continuous fun y => v p y - ξ y := hvc.sub hξ'
  have hdot {f g : Y → Fin 3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun y => f y ⬝ᵥ g y := hf.dotProduct hg
  have i1 := hint ((hdot hlc hd).const_mul r)
  have i2 := hint (hdot hG hbc)
  have h5 : ∫ y, r * ((l p y + G y) ⬝ᵥ (v p y - ξ y)) ∂frameVolume (e p) ≤
      ∫ y, r * (l p y ⬝ᵥ (v p y - ξ y)) ∂frameVolume (e p) + C₀ := by
    have h6 : ∫ y, G y ⬝ᵥ b p y ∂frameVolume (e p) ≤ C₀ := by
      refine (integral_mono i2 (integrable_const (3 * ((|M| + L₀) * B₀))) fun y => ?_).trans ?_
      · refine (le_abs_self _).trans ((abs_dotProduct_le _ _).trans ?_)
        have h7 : ‖G y‖ ≤ |M| + L₀ := by
          rw [← add_sub_cancel_left (l p y) (G y)]
          exact (norm_sub_le _ _).trans
            (add_le_add ((hgl y).1.trans (le_abs_self M)) (hlL () p hp y))
        gcongr
        exact hbB () p hp y
      · rw [integral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hvol p hp) (by positivity)
    simp only [h4]
    rw [integral_sub (i1.fun_add i2) h1, h2, sub_zero, integral_add i1 i2]
    exact add_le_add_right h6 _
  have hw : Continuous fun y => √(v p y ⬝ᵥ v p y) := (hdot hvc hvc).sqrt
  have i3 : Integrable (fun y => r * ((l p y + G y) ⬝ᵥ (v p y - ξ y))) (frameVolume (e p)) :=
    hint ((hdot (hlc.add hG) hd).const_mul r)
  have i4 : Integrable (fun y => (√(v p y ⬝ᵥ v p y) ^ 2 + s ^ 2)⁻¹) (frameVolume (e p)) :=
    hint (((hw.pow 2).add continuous_const).inv₀ fun y =>
      (add_pos_of_nonneg_of_pos (sq_nonneg (√(v p y ⬝ᵥ v p y))) (pow_pos hs 2)).ne')
  have h7 : ∫ y, r * ‖ξ y - v p y‖ ∂frameVolume (e p) ≤
      8 / c * ∫ y, r * ((l p y + G y) ⬝ᵥ (v p y - ξ y)) ∂frameVolume (e p) +
        K * ∫ y, (√(v p y ⬝ᵥ v p y) ^ 2 + s ^ 2)⁻¹ ∂frameVolume (e p) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i3.const_mul _) (i4.const_mul _)]
    refine integral_mono (hint ((hξ'.sub hvc).norm.const_mul r))
      ((i3.const_mul _).add (i4.const_mul _)) fun y => ?_
    simp only [norm_sub_rev (ξ y)]
    exact h3 y
  refine h7.trans ?_
  have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 8 / c)
  have h9 : 0 ≤ ∫ y, (√(v p y ⬝ᵥ v p y) ^ 2 + s ^ 2)⁻¹ ∂frameVolume (e p) :=
    integral_nonneg fun y => by positivity
  have h10 : 0 ≤ 8 / c * C₀ * ∫ y, (√(v p y ⬝ᵥ v p y) ^ 2 + s ^ 2)⁻¹ ∂frameVolume (e p) := by
    positivity
  linarith

/-- **The curvature of a solution is bounded by the energy** for fields with isolated zeros, with
one constant for a smooth family. -/
theorem exists_integral_norm_spinorVector_sub_le_family [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {l : Λ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) {M c : ℝ} (hc : 0 < c)
    (hg : ∀ p ∈ Ω, ∀ ε > 0, ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y,
      ‖l p y + fun i => frameDeriv (e p) i g y‖ ≤ M ∧
        c * √(v p y ⬝ᵥ v p y) - ε ≤ (l p y + fun i => frameDeriv (e p) i g y) ⬝ᵥ v p y)
    (hvol : ∃ C k : ℝ, 2 < k ∧ ∀ p ∈ Ω, ∀ ε > 0,
      (frameVolume (e p)).real {y | √(v p y ⬝ᵥ v p y) ≤ ε} ≤ C * ε ^ k) :
    ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x, IsPath (he p) (u p) (v p) (b p) r (fun _ => x) →
      ∫ y, r * ‖spinorVector (direction (he p) (u p) y) (x.2 y) - v p y‖ ∂frameVolume (e p) ≤
        8 / c * ∫ y, r * (l p y ⬝ᵥ (v p y - spinorVector (direction (he p) (u p) y) (x.2 y)))
          ∂frameVolume (e p) + κ := by
  obtain ⟨κ, hκ, h⟩ := exists_integral_norm_spinorVector_sub_le_add hE hdir hn hΩ hv hb hl hc hg
  obtain ⟨m, hm, h'⟩ := hE.exists_frameVolume_le he hΩ
  obtain ⟨C, k, hk, hC⟩ := hvol
  have hk0 : 0 ≤ 2 / (k - 2) := div_nonneg zero_le_two (by linarith)
  refine ⟨κ * (1 + (m + |C| * (2 / (k - 2)))) + 1, by positivity, fun p hp r hr x hx =>
    (h p hp r hr x hx).trans ?_⟩
  have := isLocallyFiniteMeasure_frameVolume (he p)
  have hvc := (hv.contMDiff p).continuous
  have h1 := integral_inv_sq_add_sq_le_of_rpow (hvc.dotProduct hvc).sqrt.measurable
    (fun y => Real.sqrt_nonneg _) hk (hC p hp)
    (Real.rpow_pos_of_pos (by linarith : 0 < r) (-(1 / 3)))
  have h2 := mul_le_mul_of_nonneg_left
    (h1.trans (add_le_add (h' p hp) (mul_le_mul_of_nonneg_right (le_abs_self C) hk0))) hκ
  linarith

end Family

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- **The curvature of a solution is bounded by the energy.**  Let `l` be a form for which there are
exact forms `dg` such that `l + dg` is bounded and almost bounded below by a multiple of the field
`v` along `v`.  If the zeros of `v` lie on curves, then the curvature of a solution is bounded by
its product with `l`, up to a multiple of `log r`. -/
theorem exists_integral_norm_spinorVector_sub_le [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    {l : Y → Fin 3 → ℝ} (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) {M c : ℝ} (hc : 0 < c)
    (hg : ∀ ε > 0, ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y,
      ‖l y + fun i => frameDeriv e i g y‖ ≤ M ∧
        c * √(v y ⬝ᵥ v y) - ε ≤ (l y + fun i => frameDeriv e i g y) ⬝ᵥ v y)
    (hvol : ∃ C, ∀ ε > 0, (frameVolume e).real {y | √(v y ⬝ᵥ v y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ κ, 0 < κ ∧ ∀ r, 1 ≤ r → ∀ x, IsPath he u v b r (fun _ => x) →
      ∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e ≤
        8 / c * ∫ y, r * (l y ⬝ᵥ (v y - spinorVector (direction he u y) (x.2 y))) ∂frameVolume e +
          κ * (Real.log r + 1) := by
  obtain ⟨κ, hκ, h⟩ := exists_integral_norm_spinorVector_sub_le_add (Λ := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (isSmoothFunctionFamily_const hb)
    (isSmoothFunctionFamily_const hl) hc fun _ _ => hg
  obtain ⟨C, hC⟩ := hvol
  have := isLocallyFiniteMeasure_frameVolume he
  set m := (frameVolume e).real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hC0 : 0 ≤ C := by
    have := (measureReal_nonneg (μ := frameVolume e)).trans (hC 1 one_pos)
    linarith
  refine ⟨κ * (1 + m + C) + 1, by positivity, fun r hr x hx => (h 0 rfl r hr x hx).trans ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 := integral_inv_sq_add_sq_le (hv.continuous.dotProduct hv.continuous).sqrt.measurable hC
    (Real.rpow_pos_of_pos hr0 (-(1 / 3)))
    (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num))
  rw [Real.log_rpow hr0] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hκ
  have h3 : 0 ≤ Real.log r := Real.log_nonneg hr
  have h4 : 0 ≤ κ * (1 + m) * Real.log r := by positivity
  have h5 : 0 ≤ κ * C * Real.log r := by positivity
  have h6 : 0 ≤ κ * C := by positivity
  linarith

end SeibergWitten.LargeField

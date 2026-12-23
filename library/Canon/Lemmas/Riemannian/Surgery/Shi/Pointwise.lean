/-
The local Bernstein estimate at a point.
-/
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.PositiveRicci.DerivCombination

/-!
# The local Bernstein combination at a maximum

With `F` in the place of `|∇ᵏRm|²`, `H ≤ B` one order lower and `Λ = 8 B + 1`, the product
`G = (Λ + H) F` satisfies `(∂ - Δ) G ≤ -δ G² + C`. With a cutoff `χ` for which `|dχ|² ≤ A χ` and
`(∂ - Δ) χ ≤ A` this bounds `s χ G` at its maximum in time and space.

* `Riemannian.Shi.heat_product_le`, `Riemannian.Shi.weight_mul_le_of_heat`: the two steps between
  real numbers.
* `Riemannian.Coord.exists_weighted_bound`: the bound at a point of a chart.
-/

open scoped ContDiff Topology
open Set Filter

namespace Riemannian

namespace Shi

/-- The heat operator of `(Λ + H) F` from those of the factors: `G' ≤ -G²/(2(Λ+B)²) + C`. -/
theorem heat_product_le {B c F H e f' h' w : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hH : 0 ≤ H) (hHB : H ≤ B) (he : 0 ≤ e) (hf' : f' ≤ -2 * e + c * (F + 1))
    (hh' : h' ≤ -2 * F + c) (hw : w ^ 2 ≤ 16 * H * e * F ^ 2) :
    (8 * B + 1 + H) * f' + F * h' - 2 * w ≤
      -(1 / (2 * (9 * B + 1) ^ 2)) * ((8 * B + 1 + H) * F) ^ 2 +
        (((9 * B + 1) * c + c) ^ 2 / 2 + (9 * B + 1) * c) := by
  have hcross : -2 * w ≤ 2 * (8 * B + 1) * e + F ^ 2 := by
    have h0 : 0 ≤ 2 * (8 * B + 1) * e + F ^ 2 := by positivity
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ h0)
    nlinarith [sq_nonneg (2 * (8 * B + 1) * e - F ^ 2), mul_nonneg (mul_nonneg he (sq_nonneg F))
      (show (0 : ℝ) ≤ 8 * B + 1 - 8 * H by linarith)]
  have hf2 : (8 * B + 1 + H) * f' ≤ (8 * B + 1 + H) * (-2 * e) + (9 * B + 1) * c * (F + 1) := by
    refine (mul_le_mul_of_nonneg_left hf' (by linarith)).trans ?_
    rw [mul_add]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 hHB) hc) (show (0 : ℝ) ≤ F + 1 by linarith)
    linarith
  have hh2 := mul_le_mul_of_nonneg_left hh' hF
  have hG : 1 / (2 * (9 * B + 1) ^ 2) * ((8 * B + 1 + H) * F) ^ 2 ≤ F ^ 2 / 2 := by
    have hle : ((8 * B + 1 + H) * F) ^ 2 ≤ ((9 * B + 1) * F) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hF) 2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [sq_nonneg (F - ((9 * B + 1) * c + c)), mul_nonneg hH he]

/-- At a maximum of `s χ G` with `G' ≤ -δ G² + C`, where `χ' ≤ A` and `|dχ|² ≤ A χ`, the product
`s χ G` is bounded. -/
theorem weight_mul_le_of_heat {δ C A τ s χ G G' χ' q w : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hsτ : s ≤ τ) (hχ : 0 < χ) (hχ1 : χ ≤ 1) (hG : 0 ≤ G)
    (hG' : G' ≤ -δ * G ^ 2 + C) (hχ' : χ' ≤ A) (hq : q ≤ A * χ) (hw : χ * w = -(G * q))
    (hmax : 0 ≤ χ * G + s * (χ * G' + G * χ' - 2 * w)) :
    s * (χ * G) ≤ 1 + (1 + 3 * A * τ + C * τ ^ 2) / δ := by
  have hτ : 0 ≤ τ := hs.trans hsτ
  have hpos : 0 ≤ (1 + 3 * A * τ + C * τ ^ 2) / δ := by positivity
  rcases le_total (s * (χ * G)) 1 with h | h
  · linarith
  have h1 : -2 * (χ * w) ≤ 2 * A * (χ * G) := by
    rw [hw]
    nlinarith [mul_le_mul_of_nonneg_left hq hG]
  have h2 : 0 ≤ χ * G * χ + s * (χ ^ 2 * (-δ * G ^ 2 + C) + A * (χ * G) + 2 * A * (χ * G)) := by
    have a1 := mul_le_mul_of_nonneg_left hG' (sq_nonneg χ)
    have a2 := mul_le_mul_of_nonneg_left hχ' (mul_nonneg hχ.le hG)
    nlinarith [mul_nonneg hχ.le hmax, mul_le_mul_of_nonneg_left
      (show χ ^ 2 * G' + χ * G * χ' - 2 * (χ * w) ≤
        χ ^ 2 * (-δ * G ^ 2 + C) + A * (χ * G) + 2 * A * (χ * G) by linarith) hs]
  set W := s * (χ * G) with hW
  have hW0 : 0 ≤ W := zero_le_one.trans h
  have h3 : δ * W ^ 2 ≤ W * (χ + 3 * A * s) + C * (s * χ) ^ 2 := by
    have := mul_nonneg hs h2
    simp only [hW]
    nlinarith
  have h4 : W * (χ + 3 * A * s) ≤ W * (1 + 3 * A * τ) :=
    mul_le_mul_of_nonneg_left (add_le_add hχ1 (mul_le_mul_of_nonneg_left hsτ (by positivity))) hW0
  have h5 : C * (s * χ) ^ 2 ≤ W * (C * τ ^ 2) := by
    have : (s * χ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hs hχ1 |>.trans hsτ) 2
    nlinarith [mul_le_mul_of_nonneg_left this hC, mul_le_mul_of_nonneg_right h (mul_nonneg hC (sq_nonneg τ))]
  have h6 : δ * W ≤ 1 + 3 * A * τ + C * τ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le h)
    linarith
  have := (le_div_iff₀' hδ).2 h6
  linarith

end Shi

namespace Coord

variable {n : ℕ}

/-- **The local Bernstein estimate at a point.** For `H ≤ B`, the weighted product
`s χ (8 B + 1 + H) F` is bounded where it is largest in space and not decreasing in time, by a
bound affine in the constant `A` of the cutoff. -/
theorem exists_weighted_bound {B c τ : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    ∃ C, 0 ≤ C ∧ ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)) (y : Space n)
      (χ F H : Space n → ℝ) (χ' f' h' e s A : ℝ),
      0 ≤ A → IsMetricOn g U → y ∈ U →
      ContDiffOn ℝ ∞ χ U → ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ H U →
      0 ≤ F y → 0 ≤ H y → H y ≤ B → 0 ≤ e →
      gradInner g F F y ≤ 4 * F y * e → gradInner g H H y ≤ 4 * H y * F y →
      f' - lap g F y ≤ -2 * e + c * (F y + 1) → h' - lap g H y ≤ -2 * F y + c →
      0 < χ y → χ y ≤ 1 → gradInner g χ χ y ≤ A * χ y → χ' - lap g χ y ≤ A →
      0 ≤ s → s ≤ τ →
      IsLocalMax (fun z => χ z * ((8 * B + 1 + H z) * F z)) y →
      0 ≤ χ y * ((8 * B + 1 + H y) * F y) + s * (χ' * ((8 * B + 1 + H y) * F y) +
        χ y * (h' * F y + (8 * B + 1 + H y) * f')) →
      s * (χ y * ((8 * B + 1 + H y) * F y)) ≤ C * (1 + A) := by
  refine ⟨1 + (1 + 3 * τ + (((9 * B + 1) * c + c) ^ 2 / 2 + (9 * B + 1) * c) * τ ^ 2) /
    (1 / (2 * (9 * B + 1) ^ 2)), by positivity, ?_⟩
  intro g U y χ F H χ' f' h' e s A hA hg hy hχs hFs hHs hF0 hH0 hHB he hgF hgH hf' hh' hχ0 hχ1
    hgχ hχ' hs hsτ hmax hrate
  have hU := hg.isOpen
  set L : Space n → ℝ := (fun _ => 8 * B + 1) + H with hL
  set P : Space n → ℝ := L * F with hP
  have hLs : ContDiffOn ℝ ∞ L U := contDiffOn_const.add hHs
  have hPs : ContDiffOn ℝ ∞ P U := hLs.mul hFs
  have hQs : ContDiffOn ℝ ∞ (χ * P) U := hχs.mul hPs
  have hdH := differentiableAt_of_contDiffOn hU hHs hy
  have hdχ := differentiableAt_of_contDiffOn hU hχs hy
  have hdP := differentiableAt_of_contDiffOn hU hPs hy
  have hle : lap g (χ * P) y ≤ 0 := by
    have h2 : ContDiffAt ℝ 2 (χ * P) y :=
      (hQs.contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
    have hm : IsLocalMin (fun z => (-1 : ℝ) • (χ * P) z) y := by
      have := hmax.neg
      simpa [hP, hL] using this
    have h := lap_nonneg_of_isLocalMin hg hy (h2.const_smul (-1 : ℝ)) hm
    rw [show (fun z => (-1 : ℝ) • (χ * P) z) = (-1 : ℝ) • (χ * P) from rfl,
      lap_const_smul hU hQs hy] at h
    linarith
  have hcrit : χ y * gradInner g χ P y = -(P y * gradInner g χ χ y) := by
    have h0 : ∀ i, pd i (χ * P) y = 0 := fun i => by
      have hm : IsLocalMax (χ * P) y := by simpa [IsLocalMax, IsMaxFilter, hP, hL] using hmax
      simp [pd, hm.fderiv_eq_zero]
    have h1 : gradInner g χ (χ * P) y = 0 := by simp [gradInner, h0]
    rw [gradInner_mul_right hdχ hdP] at h1
    linarith
  have eL : lap g L y = lap g H y := by
    rw [hL, lap_add hU contDiffOn_const hHs hy, lap_const, zero_add]
  have eLg : gradInner g L F y = gradInner g H F y := by
    rw [gradInner_comm hg, hL, gradInner_add_right (differentiableAt_const _) hdH,
      gradInner_const_right, zero_add, gradInner_comm hg]
  have hw : gradInner g H F y ^ 2 ≤ 16 * H y * e * F y ^ 2 := by
    refine (sq_gradInner_le hg hy H F).trans ?_
    calc gradInner g H H y * gradInner g F F y ≤ (4 * H y * F y) * (4 * F y * e) :=
          mul_le_mul hgH hgF (gradInner_self_nonneg hg hy _) (by positivity)
      _ = _ := by ring
  have key := Shi.heat_product_le hB hc hF0 hH0 hHB he hf' hh' hw
  have eP : P y = (8 * B + 1 + H y) * F y := rfl
  rw [← eP] at hrate ⊢
  refine (Shi.weight_mul_le_of_heat (q := gradInner g χ χ y) (w := gradInner g χ P y) (by positivity)
    (by positivity) hA hs hsτ hχ0 hχ1 (eP ▸ by positivity) (eP ▸ key) hχ' hgχ hcrit ?_).trans ?_
  · have hlap : lap g χ y * P y + χ y * (lap g H y * F y + (8 * B + 1 + H y) * lap g F y
        + 2 * gradInner g H F y) + 2 * gradInner g χ P y ≤ 0 := by
      rw [lap_mul hg hχs hPs hy, hP, lap_mul hg hLs hFs hy, eL, eLg] at hle
      exact hle
    have := mul_nonneg hs (neg_nonneg.2 hlap)
    rw [eP] at hrate this ⊢
    linarith
  · set D := ((9 * B + 1) * c + c) ^ 2 / 2 + (9 * B + 1) * c with hD
    have hD0 : 0 ≤ D := by positivity
    set d := 1 / (2 * (9 * B + 1) ^ 2) with hd
    have hd0 : 0 < d := by positivity
    have h := (div_le_div_iff_of_pos_right hd0).2 (show
      1 + 3 * A * τ + D * τ ^ 2 ≤ (1 + 3 * τ + D * τ ^ 2) * (1 + A) by
        nlinarith [mul_nonneg hA (mul_nonneg hD0 (sq_nonneg τ)), hA, hτ])
    rw [mul_div_right_comm (1 + 3 * τ + D * τ ^ 2) (1 + A) d] at h
    linarith

end Coord

end Riemannian

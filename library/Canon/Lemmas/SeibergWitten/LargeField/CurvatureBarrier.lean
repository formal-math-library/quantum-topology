/-
The excess of the curvature of a solution with a large perturbation on a cylinder.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureExcess
import Canon.Lemmas.SeibergWitten.LargeField.MeanValue
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.Metric

/-!
# The barrier for the excess of the curvature

Let `(a, φ)` be a solution on a cylinder with the perturbation `r v - b` for large `r`.  A bound `M`
of the excess of its curvature gives a small bound where `|α|` is close to one.  If the integral of
`r (1 - |α|²)` is bounded, the mean value inequality then improves the bound `M`.

Both hold near a single time: the excess only has to be at most `M` where a function of the time is
small.

## Main results

* `SeibergWitten.LargeField.exists_curvatureExcess_le_barrier`: the barrier.
* `SeibergWitten.LargeField.exists_curvatureExcess_le_eighth`: the improved bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the barrier: `P`, `m`, `s` are the lengths of the spinor and of its parts,
`A`, `B` those of the derivatives, `w` is the excess, `L₀`, `L₁`, `L₂` are the Laplacians and `D`
that of the function `x` of the time. -/
theorem one_le_of_barrier {C K c r M w m s P A B L₀ L₁ L₂ x D : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hr : 1 ≤ r) (hCr : 4 * C ≤ r) (hM : 0 ≤ M) (hc : 4 * (C + 4 * K + K ^ 2) ≤ c)
    (hP : 0 ≤ P) (hm : 1 / 2 ≤ m ^ 2) (h : P ^ 2 = m ^ 2 + s ^ 2) (hP2 : P ^ 2 ≤ 1 + c / r)
    (hP3 : P ^ 2 ≤ 2)
    (h0 : r * m ^ 2 * w - C * (|w| + r) ≤ L₀)
    (h1 : |L₁ - (2 * A ^ 2 + r * (P ^ 2 - 1) * m ^ 2)| ≤ K * m * (P + B))
    (h2 : |L₂ - (2 * B ^ 2 + r * (P ^ 2 + 1) * s ^ 2)| ≤ K * s * (P + A + B))
    (hx : 0 ≤ x) (hD : D ≤ r / 4 * x) (hw : 3 * M * (1 - P ^ 2 + c / r) + (4 * C + 4 + x) < w) :
    1 ≤ L₀ + 3 * M * (L₁ + L₂) - D := by
  have hr0 : 0 < r := by linarith
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hw0 : 0 < w := by
    have : 0 ≤ 3 * M * (1 - P ^ 2 + c / r) := mul_nonneg (by positivity) (by linarith)
    linarith
  rw [abs_of_pos hw0] at h0
  have hPm : m ≤ P := abs_le_of_sq_le_sq' (by linarith [sq_nonneg s]) hP |>.2
  have hPs : s ≤ P := abs_le_of_sq_le_sq' (by linarith [sq_nonneg m]) hP |>.2
  have mP : K * (m * P) ≤ K * 2 := by
    gcongr
    linarith [mul_le_mul_of_nonneg_right hPm hP]
  have sP : K * (s * P) ≤ K * 2 := by
    gcongr
    linarith [mul_le_mul_of_nonneg_right hPs hP]
  have e1 : -(r * m ^ 2 * (1 - P ^ 2)) - (4 * K + K ^ 2) ≤ L₁ + L₂ := by
    have a1 := (abs_le.1 h1).1
    have a2 := (abs_le.1 h2).1
    have a3 := sq_nonneg (B - K * m / 2)
    have a4 := sq_nonneg (B - K * s / 2)
    have a5 := sq_nonneg (A - K * s / 2)
    have a6 : K ^ 2 * (m ^ 2 + s ^ 2) ≤ K ^ 2 * 2 := by
      gcongr
      linarith
    have a7 : 0 ≤ r * (P ^ 2 + 1) * s ^ 2 := by positivity
    have a8 : 0 ≤ K ^ 2 * m ^ 2 := by positivity
    linarith [sq_nonneg A]
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 3 * M)
  have hk : r / 4 ≤ r * m ^ 2 - C := by
    have : r * (1 / 2) ≤ r * m ^ 2 := by gcongr
    linarith
  have e3 := mul_le_mul_of_nonneg_left hw.le (by linarith : 0 ≤ r * m ^ 2 - C)
  have e4 : c / 4 ≤ (r * m ^ 2 - C) * (c / r) := by
    have : r / 4 * (c / r) ≤ (r * m ^ 2 - C) * (c / r) := by gcongr
    have e : r / 4 * (c / r) = c / 4 := by field_simp
    exact e.ge.trans this
  have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 3 * M)
  have e6 : r / 4 * (4 * C + 4) ≤ (r * m ^ 2 - C) * (4 * C + 4) := by gcongr
  have e9 : r / 4 * x ≤ (r * m ^ 2 - C) * x := by gcongr
  have e7 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3 * M / 4)
  have e8 : 0 ≤ M * (C * P ^ 2) := by positivity
  linarith

/-- The inequality for the smooth positive part of the excess. -/
theorem le_of_smoothPositivePart_bounds {C k r m w L L' : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hr : 1 ≤ r)
    (hm : m ^ 2 ≤ 2) (h : r * m ^ 2 * w - C * (|w| + r) ≤ L)
    (h' : (1 + r * (w - k) / √(1 + (r * (w - k)) ^ 2)) * (r * L) ≤ L') :
    -((2 * C * k + 3 * C + 2) * r ^ 2) - C * smoothPositivePart (r * (w - k)) ≤ L' := by
  have hr0 : 0 ≤ r := by linarith
  have hrr : r ≤ r ^ 2 := by nlinarith
  set g := r * (w - k)
  set S := √(1 + g ^ 2)
  have hS2 : S ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hS : |g| < S := abs_lt_sqrt_one_add_sq g
  have hS0 : 0 < S := (abs_nonneg _).trans_lt hS
  have hS1 : 1 ≤ S := by nlinarith [sq_nonneg g]
  have hg := abs_le.1 hS.le
  set θ := 1 + g / S
  have hθ : θ * S = S + g := by simp only [θ]; field_simp
  have hθ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left (by rw [hθ]; linarith) hS0
  have hθ2 : θ ≤ 2 := le_of_mul_le_mul_right (by rw [hθ]; linarith) hS0
  have hu := two_mul_le_smoothPositivePart g
  have hu0 := smoothPositivePart_pos g
  have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr0) hθ0
  have e2 : r * k * (2 * C) ≤ r ^ 2 * k * (2 * C) := by gcongr
  have e3 : C ≤ C * r ^ 2 := le_mul_of_one_le_right hC (by linarith)
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw] at e1
    have e4 : θ * (r * (C * (w + r))) ≤ 2 * (r * (C * (w + r))) := by gcongr
    have e5 : 0 ≤ θ * (r * (r * m ^ 2 * w)) := by positivity
    have e6 : r * w = g + r * k := by simp only [g]; ring
    have e7 : r * (C * (w + r)) = C * (g + r * k) + C * r ^ 2 := by rw [← e6]; ring
    have e8 := mul_le_mul_of_nonneg_left hu hC
    have e9 : 0 ≤ C * r ^ 2 := by positivity
    linarith
  · rw [abs_of_nonpos hw] at e1
    have e4 : θ * (r * -w) ≤ 1 := by
      have a1 : θ * -g * S ≤ 1 * S := by
        have a2 : θ * -g * S = (S + g) * -g := by rw [← hθ]; ring
        have a3 : (S + g) * -g ≤ (S + g) * (S - g) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have a4 : (S + g) * (S - g) = 1 := by linarith
        rw [a2]
        linarith
      have a5 : θ * (r * -w) ≤ θ * -g := by
        refine mul_le_mul_of_nonneg_left ?_ hθ0
        simp only [g]
        linarith [mul_nonneg hr0 hk]
      exact a5.trans (le_of_mul_le_mul_right a1 hS0)
    have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ r * m ^ 2)
    have e6 := mul_le_mul_of_nonneg_left e4 hC
    have e7 : r * m ^ 2 ≤ r * 2 := by gcongr
    have e8 : θ * (C * r ^ 2) ≤ 2 * (C * r ^ 2) := by gcongr
    have e9 : 0 ≤ C * smoothPositivePart g := by positivity
    have e10 : 0 ≤ C * k * r ^ 2 := by positivity
    linarith

/-- The numbers behind the bound of the excess: the mean value inequality on a piece of length
comparable to the fourth root of `1 / r` improves the bound `M` of the excess. -/
theorem le_eighth_of_mean_value {C D k E V M B l ρ r w : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hE : 0 ≤ E)
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hr : 1 ≤ r) (hl : l = 48 * C * E + 1) (hDr : 48 * C * E * D ^ 2 ≤ r)
    (hρ : ρ ^ 2 * √r = l)
    (h : 2 * (r * (w - k)) ≤
      C * (((ρ ^ 4)⁻¹ + D ^ 2) * (6 * M * E + V) + ρ ^ 2 * (B * r ^ 2))) :
    w ≤ M / 8 + (k + C * (1 + D ^ 2) * V + C * l * |B|) * √r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hq1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  set q := √r
  have hCE : 0 ≤ 48 * C * E := by positivity
  have hl1 : 1 ≤ l := (le_add_of_nonneg_left hCE).trans_eq hl.symm
  have hl2 : l ≤ l ^ 2 := by nlinarith
  have hl0 : 0 < l ^ 2 := by positivity
  have h4 : (ρ ^ 4)⁻¹ = r / l ^ 2 := by
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      norm_num at hρ
      linarith
    rw [← hρ, ← hq]
    have : q ≠ 0 := by positivity
    field_simp
  have e1 : r / l ^ 2 * (48 * C * E) ≤ r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl0]
    gcongr
    linarith
  have e2 : r / l ^ 2 ≤ r := div_le_self hr0.le (by linarith)
  have e3 := mul_le_mul_of_nonneg_right e1 hM
  have e4 := mul_le_mul_of_nonneg_right hDr hM
  have e5 : C * V * (r / l ^ 2) ≤ C * V * r := by gcongr
  have e6 : C * V * D ^ 2 ≤ C * V * D ^ 2 * r := le_mul_of_one_le_right (by positivity) hr
  have e7 : ρ ^ 2 * (B * r ^ 2) ≤ l * |B| * q * r := by
    have : ρ ^ 2 * (B * r ^ 2) = l * B * q * r := by
      rw [← hρ, ← hq]
      ring
    rw [this]
    gcongr
    exact le_abs_self B
  have e8 := mul_le_mul_of_nonneg_left e7 hC
  rw [h4] at h
  have key : r * (2 * (w - k)) ≤ r * (M / 4 + C * V * (1 + D ^ 2) + C * (l * |B| * q)) := by
    linarith
  have key2 := le_of_mul_le_mul_left key hr0
  have e9 : k + C * V * (1 + D ^ 2) ≤ (k + C * V * (1 + D ^ 2)) * q :=
    le_mul_of_one_le_right (by positivity) hq1
  have e10 : 0 ≤ C * V * (1 + D ^ 2) := by positivity
  have e11 : 0 ≤ C * (l * |B| * q) := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The barrier for the excess.**  Where the function `x` of the time is small, the excess is at
most `M`. -/
theorem exists_curvatureExcess_le_barrier : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B W M (x : ℝ → ℝ),
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → 0 ≤ M → ContDiff ℝ ∞ x → (∀ t, 0 ≤ x t) →
    (∀ t, deriv (deriv x) t ≤ r / 4 * x t) → (∀ t y, curvatureExcess he u v r z t y ≤ W) →
    (∀ t y, curvatureExcess he u v r z t y ≤ max M (x t)) → ∀ t y, curvatureExcess he u v r z t y ≤
      3 * M * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r) + κ + x t := by
  obtain ⟨C, hC, h⟩ := exists_le_metricLaplacian_curvatureExcess (he := he) hdir hn hv hv1 hb
  obtain ⟨K, hK, h'⟩ := exists_abs_metricLaplacian_sub_le (he := he) hdir hn hv hv1 hb
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨p, hp, hβ⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  set c := 4 * (C + 4 * K + K ^ 2) + l
  refine ⟨c + 4 * C + 4 + 12 * p, by positivity,
    fun r hr z B W M x hz hB hM hx hx0 hx2 hW hw t y => ?_⟩
  have hc : 0 ≤ c := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz.smooth)
  have hβs := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (he := he) hdir hv hz.smooth)
  have hws : IsSmoothFunctionFamily (curvatureExcess he u v r z) :=
    isSmoothFunctionFamily_curvatureExcess hdir hv hz.smooth
  have hφ (t : ℝ) (y : Y) := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
  have f1 : IsSmoothFunctionFamily fun t y =>
      ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 := hα.add hβs
  have f2 : IsSmoothFunctionFamily fun t y =>
      3 * M * (‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2) := f1.const_smul (3 * M)
  have f3 : IsSmoothFunctionFamily
      fun t (_ : Y) => 3 * M * (1 + c / r) + (4 * C + 4 + x t) :=
    (contDiff_const.add (contDiff_const.add hx)).contMDiff.comp contMDiff_fst
  have key := nonpos_of_le_metricLaplacian he ((hws.add f2).sub f3) (B := W + 3 * M * B ^ 2)
    (fun t y => ?_) one_pos (fun t y h0 => ?_) t y
  · have h1 : c / r ≤ (c + 4 * C + 4 + 12 * p) / r := by
      gcongr
      linarith
    have h2 : 3 * M * (1 - (‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2) + c / r) ≤
        3 * M * (1 - ‖alphaPath he u v z t y‖ ^ 2 + (c + 4 * C + 4 + 12 * p) / r) := by
      gcongr
      linarith [sq_nonneg ‖betaPath he u v z t y‖]
    linarith
  · have h1 : 3 * M * (‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2) ≤
        3 * M * B ^ 2 := by
      rw [← hφ]
      gcongr
      exact hB t y
    have h2 : 0 ≤ 3 * M * (1 + c / r) := by positivity
    linarith [hW t y, hx0 t]
  · rw [metricLaplacian_sub he (hws.add f2) f3, metricLaplacian_add he hws f2,
      metricLaplacian_const_mul he f1, metricLaplacian_add he hα hβs, metricLaplacian_time,
      deriv_const_add', deriv_const_add']
    have hN' := hN r hr0 z B hz hB t y
    have h1 : l / r ≤ c / r := by
      gcongr
      simp only [c]
      have : 0 ≤ 4 * (C + 4 * K + K ^ 2) := by positivity
      linarith
    have h2 : c / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    refine one_le_of_barrier hC.le hK hr1 (by linarith) hM (c := c) (by simp only [c]; linarith)
      (norm_nonneg ((z t).2 y)) ?_ (hφ t y) (by linarith) (by linarith)
      (h r (by linarith) z t y (hz.isPathAt t y) (by linarith))
      (h' r z t y (hz.isPathAt t y)).1 (h' r z t y (hz.isPathAt t y)).2 (hx0 t) (hx2 t) ?_
    · by_contra hm
      have h3 := hβ r (by linarith) z B hz hB t y
      have h4 : p / r ≤ 1 := (div_le_one hr0).2 (by linarith)
      have h5 : p * (1 - ‖alphaPath he u v z t y‖ ^ 2 + p / r) ≤ p * 2 := by
        gcongr
        linarith [sq_nonneg ‖alphaPath he u v z t y‖]
      have h6 : ‖betaPath he u v z t y‖ ^ 2 ≤ 1 / 6 :=
        le_of_mul_le_mul_left (by linarith) hr0
      have h7 : 3 * M * (‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2) ≤
          3 * M * (2 / 3) := by
        gcongr
        linarith
      have h8 : 0 ≤ 3 * M * (c / r) := by positivity
      rcases le_max_iff.1 (hw t y) with h9 | h9 <;> linarith [hx0 t]
    · rw [hφ]
      linarith

variable [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hv hv1 hb in
/-- **The bound `M` of the excess is improved** by the mean value inequality, near a time where the
function `x` is small. -/
theorem exists_curvatureExcess_le_eighth (E : ℝ) : ∃ κ L, 0 < κ ∧ 0 < L ∧ ∀ r, κ ≤ r →
    √(L / √r) ≤ 1 / 2 ∧ ∀ z B W M (x : ℝ → ℝ), IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    0 ≤ M → ContDiff ℝ ∞ x → (∀ t, 0 ≤ x t) → (∀ t, deriv (deriv x) t ≤ r / 4 * x t) →
    (∀ t y, curvatureExcess he u v r z t y ≤ W) →
    (∀ t y, curvatureExcess he u v r z t y ≤ max M (x t)) →
    ∀ t, (∀ s ∈ Icc (t - √(L / √r)) (t + √(L / √r)), x s ≤ 1) →
    ∫ s in (t - √(L / √r))..(t + √(L / √r)), ∫ y, r * (1 - ‖alphaPath he u v z s y‖ ^ 2)
      ∂frameVolume e ≤ E → ∀ y, curvatureExcess he u v r z t y ≤ M / 8 + κ * √r := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨k₁, hk₁, hb'⟩ := exists_curvatureExcess_le_barrier (he := he) hdir hn hv hv1 hb
  obtain ⟨D, hD, h⟩ := exists_le_metricLaplacian_curvatureExcess (he := he) hdir hn hv hv1 hb
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_mean_value he
  set k := k₁ + l + 1
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hk : 0 < k := by positivity
  set E' := |E| + k * V
  have hE' : 0 ≤ E' := by positivity
  set L := 48 * C * E' + 1
  have hL : 1 ≤ L := by
    have : 0 ≤ 48 * C * E' := by positivity
    linarith
  set P := 2 * D * k + 3 * D + 2
  refine ⟨k + C * (1 + D ^ 2) * V + C * L * |P| + l + D + 48 * C * E' * D ^ 2 + 2 +
    (L / ρ₀ ^ 2 + 4 * L) ^ 2, L, by positivity, by positivity, fun r hr => ?_⟩
  have p1 : 0 ≤ C * (1 + D ^ 2) * V := by positivity
  have p2 : 0 ≤ C * L * |P| := by positivity
  have p3 : 0 ≤ 48 * C * E' * D ^ 2 := by positivity
  have p4 : 0 ≤ (L / ρ₀ ^ 2 + 4 * L) ^ 2 := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hrL : L / ρ₀ ^ 2 + 4 * L ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hρ0 : 0 < L / √r := by positivity
  have hρ2 : √(L / √r) ^ 2 * √r = L := by
    rw [Real.sq_sqrt hρ0.le, div_mul_cancel₀ _ hq0.ne']
  have hρ1 : √(L / √r) ≤ ρ₀ := Real.sqrt_le_iff.2 ⟨hρ₀.le, by
    rw [div_le_iff₀ hq0, ← div_le_iff₀' (by positivity)]
    linarith⟩
  have hρ3 : √(L / √r) ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by
    rw [div_le_iff₀ hq0]
    linarith [show 0 ≤ L / ρ₀ ^ 2 by positivity]⟩
  refine ⟨hρ3, fun z B W M x hz hB hM hx hx0 hx2 hW hw t hxt hE y => ?_⟩
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz.smooth)
  have hws : IsSmoothFunctionFamily (curvatureExcess he u v r z) :=
    isSmoothFunctionFamily_curvatureExcess hdir hv hz.smooth
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k := contMDiff_const
  have hg : IsSmoothFunctionFamily fun t y => r * (curvatureExcess he u v r z t y - k) :=
    (hws.sub hc).const_smul r
  have hu : IsSmoothFunctionFamily fun t y =>
      smoothPositivePart (r * (curvatureExcess he u v r z t y - k)) :=
    (isSmoothFunctionFamily_sqrt_one_add_sq hg).add hg
  have hα1 (t : ℝ) (y : Y) : ‖alphaPath he u v z t y‖ ^ 2 ≤ 1 + l / r := by
    have h1 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
    linarith [hN r hr0 z B hz hB t y, sq_nonneg ‖betaPath he u v z t y‖]
  have hle (t' : ℝ) (ht' : t' ∈ Icc (t - √(L / √r)) (t + √(L / √r))) (y : Y) :
      smoothPositivePart (r * (curvatureExcess he u v r z t' y - k)) ≤
      6 * M * (r * (1 - ‖alphaPath he u v z t' y‖ ^ 2)) + (6 * M * k + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (hα1 t' y) hr0.le
    have h2 : r * (1 + l / r) = r + l := by field_simp
    have h3 : 0 ≤ r * (1 - ‖alphaPath he u v z t' y‖ ^ 2) + k := by linarith
    have h4 := mul_le_mul_of_nonneg_left ((hb' r (by linarith) z B W M x hz hB hM hx hx0 hx2
      hW hw t' y).trans (add_le_add le_rfl (hxt t' ht'))) hr0.le
    have h5 : r * (3 * M * (1 - ‖alphaPath he u v z t' y‖ ^ 2 + k₁ / r) + k₁ + 1) =
        3 * M * (r * (1 - ‖alphaPath he u v z t' y‖ ^ 2) + k₁) + r * (k₁ + 1) := by
      field_simp
      ring
    have h6 := smoothPositivePart_le (x := r * (curvatureExcess he u v r z t' y - k))
      (y := 3 * M * (r * (1 - ‖alphaPath he u v z t' y‖ ^ 2) + k)) (by positivity) (by
        have h7 : 0 ≤ 3 * M * l := by positivity
        have h8 : 0 ≤ r * l := by positivity
        have h9 : k = k₁ + l + 1 := rfl
        rw [h9]
        linarith)
    linarith
  have hI := integral_le_of_le_mul_add he hu.continuous
    (f := fun t y => r * (1 - ‖alphaPath he u v z t y‖ ^ 2))
    (continuous_const.mul (continuous_const.sub hα.continuous))
    (by linarith [Real.sqrt_nonneg (L / √r)]) (by linarith) (by positivity) (by positivity) hle hE
  have hL' (s : ℝ) (x : Y) : -(P * r ^ 2) -
      D * smoothPositivePart (r * (curvatureExcess he u v r z s x - k)) ≤ metricLaplacian he
        (fun t y => smoothPositivePart (r * (curvatureExcess he u v r z t y - k))) s x := by
    have h1 : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    refine le_of_smoothPositivePart_bounds hD.le hk.le hr1 ?_ (h r (by linarith) z s x
      (hz.isPathAt s x) (by linarith [hN r hr0 z B hz hB s x])) ?_
    · linarith [hα1 s x]
    · have h1 := mul_metricLaplacian_le_smoothPositivePart he hg s x
      rwa [metricLaplacian_const_mul he (hws.sub hc), metricLaplacian_sub he hws hc,
        metricLaplacian_const, sub_zero] at h1
  have key := H _ hu (fun t y => (smoothPositivePart_pos _).le) t (P * r ^ 2) D (√(L / √r))
    (by positivity) hD.le (by positivity) hρ1 (fun s _ x => hL' s x) y
  have h1 : 6 * M * E + (6 * M * k + 1) * V ≤ 6 * M * E' + V := by
    have : 6 * M * E ≤ 6 * M * |E| := by gcongr; exact le_abs_self E
    simp only [E']
    linarith
  have h2 : C * (((√(L / √r) ^ 4)⁻¹ + D ^ 2) * (∫ t in (t - √(L / √r))..(t + √(L / √r)), ∫ y,
      smoothPositivePart (r * (curvatureExcess he u v r z t y - k)) ∂frameVolume e) +
        √(L / √r) ^ 2 * (P * r ^ 2)) ≤ C * (((√(L / √r) ^ 4)⁻¹ + D ^ 2) * (6 * M * E' + V) +
          √(L / √r) ^ 2 * (P * r ^ 2)) := by
    gcongr
    exact hI.trans h1
  refine (le_eighth_of_mean_value hC.le hk.le hE' hV hM hr1 rfl (by linarith) hρ2
    ((two_mul_le_smoothPositivePart _).trans (key.trans h2))).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hq0.le)

end SeibergWitten.LargeField

/-
The shear of the plane which straightens two graphs near the lines `x₁ = 1` and `x₁ = -1`.
-/
import Canon.Lemmas.Skein.Fibred.AmbientPush
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The shear which straightens two graphs

Let `G₁`, `G₂` be smooth functions on the line with `G₁ 0 = 1` and `G₂ 0 = -1`.  After the
scaling `x₀ ↦ x₀ / μ` of the plane the graphs `x₁ = Gᵢ x₀` become the graphs `x₁ = Gᵢ (μ x₀)`,
which for small `μ` are close to the lines `x₁ = 1` and `x₁ = -1` over `|x₀| ≤ 6`.  The shear
`v ↦ v + Skein.KRel.exchangeShear G₁ G₂ μ v` moves the points along the lines `x₀ = const`,
by `-(Gᵢ (μ x₀) ∓ 1)` near the `i`-th line over `|x₀| ≤ 5`, and not at all outside a compact
set: it maps the two graphs over `|x₀| ≤ 5` to the two lines.  For small `μ` its displacement
has a small Lipschitz constant.

## Main definitions

* `Skein.KRel.exchangeShear G₁ G₂ μ`: the displacement of the shear.

## Main results

* `Skein.KRel.exists_pos_forall_lipschitzWith_exchangeShear`: for small `μ` the displacement
  has Lipschitz constant `1/2`.
* `Skein.KRel.exchangeShear_apply_one_of_abs_le`, `Skein.KRel.exchangeShear_apply_one_of_abs_le'`:
  the displacement near the two lines.
* `Skein.KRel.abs_exchangeShear_apply_one_le`: the displacement is at most `1/2` as soon as the
  graphs are within `1/2` of the lines over `|x₀| ≤ 6`.
-/

open scoped ContDiff NNReal
open Set Metric

noncomputable section

namespace Skein.KRel

/-- A bump function on the line, equal to `1` on `[-5, 5]` and to `0` outside `(-6, 6)`. -/
def exchangeBumpAlong : ContDiffBump (0 : ℝ) :=
  ⟨5, 6, by norm_num, by norm_num⟩

/-- A bump function on the line, equal to `1` within `1/2` of `y` and to `0` at distance at
least `3/4` from `y`. -/
def exchangeBumpAcross (y : ℝ) : ContDiffBump y :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The bump along the wall is `1` on `[-5, 5]`. -/
theorem exchangeBumpAlong_eq_one {x : ℝ} (hx : |x| ≤ 5) : exchangeBumpAlong x = 1 :=
  exchangeBumpAlong.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    exact hx)

/-- The bump along the wall is `0` outside `(-6, 6)`. -/
theorem exchangeBumpAlong_eq_zero {x : ℝ} (hx : 6 ≤ |x|) : exchangeBumpAlong x = 0 :=
  exchangeBumpAlong.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]
    exact hx)

/-- The bump across is `1` within `1/2` of its centre. -/
theorem exchangeBumpAcross_eq_one {y x : ℝ} (hx : |x - y| ≤ 1 / 2) :
    exchangeBumpAcross y x = 1 :=
  (exchangeBumpAcross y).one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq]
    exact hx)

/-- The bump across is `0` at distance at least `3/4` from its centre. -/
theorem exchangeBumpAcross_eq_zero {y x : ℝ} (hx : 3 / 4 ≤ |x - y|) :
    exchangeBumpAcross y x = 0 :=
  (exchangeBumpAcross y).zero_of_le_dist (by
    rw [Real.dist_eq]
    exact hx)

/-- The displacement of the shear of the plane which straightens the graphs of `G₁ (μ ·)` near
the line `x₁ = 1` and of `G₂ (μ ·)` near the line `x₁ = -1`, over `|x₀| ≤ 5`. -/
def exchangeShear (G₁ G₂ : ℝ → ℝ) (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[0, -(exchangeBumpAcross 1 (v 1) * exchangeBumpAlong (v 0) * (G₁ (μ * v 0) - 1) +
    exchangeBumpAcross (-1) (v 1) * exchangeBumpAlong (v 0) * (G₂ (μ * v 0) + 1))]

variable {G₁ G₂ : ℝ → ℝ}

/-- The shear does not change the first coordinate. -/
@[simp]
theorem exchangeShear_apply_zero (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    exchangeShear G₁ G₂ μ v 0 = 0 := by
  simp [exchangeShear]

/-- The second coordinate of the displacement. -/
theorem exchangeShear_apply_one (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    exchangeShear G₁ G₂ μ v 1 =
      -(exchangeBumpAcross 1 (v 1) * exchangeBumpAlong (v 0) * (G₁ (μ * v 0) - 1) +
        exchangeBumpAcross (-1) (v 1) * exchangeBumpAlong (v 0) * (G₂ (μ * v 0) + 1)) := by
  simp [exchangeShear]

/-- Near the line `x₁ = 1`, over `|x₀| ≤ 5`, the displacement is `-(G₁ (μ x₀) - 1)`. -/
theorem exchangeShear_apply_one_of_abs_le {μ : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : |v 0| ≤ 5) (h1 : |v 1 - 1| ≤ 1 / 2) :
    exchangeShear G₁ G₂ μ v 1 = -(G₁ (μ * v 0) - 1) := by
  have h2 : (3 / 4 : ℝ) ≤ |v 1 - -1| := by
    rw [abs_le] at h1
    rw [le_abs]
    left
    linarith [h1.1]
  rw [exchangeShear_apply_one, exchangeBumpAcross_eq_one h1, exchangeBumpAlong_eq_one h0,
    exchangeBumpAcross_eq_zero h2]
  ring

/-- Near the line `x₁ = -1`, over `|x₀| ≤ 5`, the displacement is `-(G₂ (μ x₀) + 1)`. -/
theorem exchangeShear_apply_one_of_abs_le' {μ : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : |v 0| ≤ 5) (h1 : |v 1 - -1| ≤ 1 / 2) :
    exchangeShear G₁ G₂ μ v 1 = -(G₂ (μ * v 0) + 1) := by
  have h2 : (3 / 4 : ℝ) ≤ |v 1 - 1| := by
    rw [abs_le] at h1
    rw [le_abs]
    right
    linarith [h1.2]
  rw [exchangeShear_apply_one, exchangeBumpAcross_eq_one h1, exchangeBumpAlong_eq_one h0,
    exchangeBumpAcross_eq_zero h2]
  ring

/-- The displacement is at most `1/2` when the two graphs are within `1/2` of the two lines
over `|x₀| ≤ 6`. -/
theorem abs_exchangeShear_apply_one_le {μ : ℝ}
    (hG : ∀ x : ℝ, |x| ≤ 6 → |G₁ (μ * x) - 1| ≤ 1 / 2 ∧ |G₂ (μ * x) + 1| ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin 2)) : |exchangeShear G₁ G₂ μ v 1| ≤ 1 / 2 := by
  rw [exchangeShear_apply_one, abs_neg]
  rcases lt_or_ge 6 |v 0| with h6 | h6
  · rw [exchangeBumpAlong_eq_zero h6.le]
    simp
  · obtain ⟨hg1, hg2⟩ := hG (v 0) h6
    have hr0 : 0 ≤ exchangeBumpAlong (v 0) := exchangeBumpAlong.nonneg
    have hr1 : exchangeBumpAlong (v 0) ≤ 1 := exchangeBumpAlong.le_one
    rcases le_or_gt 0 (v 1) with h1 | h1
    · have h2 : (3 / 4 : ℝ) ≤ |v 1 - -1| := by
        rw [le_abs]
        left
        linarith
      rw [exchangeBumpAcross_eq_zero h2, zero_mul, zero_mul, add_zero, abs_mul, abs_mul,
        abs_of_nonneg (exchangeBumpAcross 1).nonneg, abs_of_nonneg hr0]
      have hm1 : exchangeBumpAcross 1 (v 1) ≤ 1 := (exchangeBumpAcross 1).le_one
      have hm0 : 0 ≤ exchangeBumpAcross 1 (v 1) := (exchangeBumpAcross 1).nonneg
      calc exchangeBumpAcross 1 (v 1) * exchangeBumpAlong (v 0) * |G₁ (μ * v 0) - 1|
          ≤ 1 * 1 * (1 / 2) := by
            apply mul_le_mul (mul_le_mul hm1 hr1 hr0 zero_le_one) hg1 (abs_nonneg _)
            norm_num
        _ = 1 / 2 := by norm_num
    · have h2 : (3 / 4 : ℝ) ≤ |v 1 - 1| := by
        rw [le_abs]
        right
        linarith
      rw [exchangeBumpAcross_eq_zero h2, zero_mul, zero_mul, zero_add, abs_mul, abs_mul,
        abs_of_nonneg (exchangeBumpAcross (-1)).nonneg, abs_of_nonneg hr0]
      have hm1 : exchangeBumpAcross (-1) (v 1) ≤ 1 := (exchangeBumpAcross (-1)).le_one
      have hm0 : 0 ≤ exchangeBumpAcross (-1) (v 1) := (exchangeBumpAcross (-1)).nonneg
      calc exchangeBumpAcross (-1) (v 1) * exchangeBumpAlong (v 0) * |G₂ (μ * v 0) + 1|
          ≤ 1 * 1 * (1 / 2) := by
            apply mul_le_mul (mul_le_mul hm1 hr1 hr0 zero_le_one) hg2 (abs_nonneg _)
            norm_num
        _ = 1 / 2 := by norm_num

/-- The displacement is smooth in the scale and the point. -/
theorem contDiff_exchangeShear (hG₁ : ContDiff ℝ ∞ G₁) (hG₂ : ContDiff ℝ ∞ G₂) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => exchangeShear G₁ G₂ p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 := by fun_prop
  have hμ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 * p.2 0 :=
    contDiff_fst.mul h0
  have hr : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => exchangeBumpAlong (p.2 0) :=
    exchangeBumpAlong.contDiff.comp h0
  have hm : ∀ y : ℝ, ContDiff ℝ ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => exchangeBumpAcross y (p.2 1) :=
    fun y => (exchangeBumpAcross y).contDiff.comp h1
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [exchangeShear] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × EuclideanSpace ℝ (Fin 2) => (0 : ℝ))
  · have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        -(exchangeBumpAcross 1 (p.2 1) * exchangeBumpAlong (p.2 0) * (G₁ (p.1 * p.2 0) - 1) +
          exchangeBumpAcross (-1) (p.2 1) * exchangeBumpAlong (p.2 0) *
            (G₂ (p.1 * p.2 0) + 1)) :=
      ((((hm 1).mul hr).mul ((hG₁.comp hμ).sub contDiff_const)).add
        (((hm (-1)).mul hr).mul ((hG₂.comp hμ).add contDiff_const))).neg
    simpa [exchangeShear] using h

/-- The displacement is smooth, for every scale. -/
theorem contDiff_exchangeShear_right (hG₁ : ContDiff ℝ ∞ G₁) (hG₂ : ContDiff ℝ ∞ G₂) (μ : ℝ) :
    ContDiff ℝ ∞ (exchangeShear G₁ G₂ μ) := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => exchangeShear G₁ G₂ p.1 p.2) (μ, v) :=
    (contDiff_exchangeShear hG₁ hG₂).comp (contDiff_prodMk_right μ)
  exact h

/-- **For small scales the displacement of the shear has Lipschitz constant `1/2`.** -/
theorem exists_pos_forall_lipschitzWith_exchangeShear (hG₁ : ContDiff ℝ ∞ G₁)
    (hG₂ : ContDiff ℝ ∞ G₂) (h1 : G₁ 0 = 1) (h2 : G₂ 0 = -1) :
    ∃ ε > 0, ∀ μ : ℝ, |μ| < ε → LipschitzWith (1 / 2) (exchangeShear G₁ G₂ μ) := by
  have hK : IsCompact ((fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Icc (-6 : ℝ) 6 ×ˢ Icc (-2 : ℝ) 2)) := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    have : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using (contDiff_fst : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1)
      · simpa using (contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2)
    exact this.continuous
  have hsupp : ∀ (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      v ∉ (fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Icc (-6 : ℝ) 6 ×ˢ Icc (-2 : ℝ) 2) → exchangeShear G₁ G₂ μ v = 0 := by
    intro μ v hv
    -- outside the box the bumps vanish
    have hbox : ¬(|v 0| ≤ 6 ∧ |v 1| ≤ 2) := by
      rintro ⟨h0, h1⟩
      refine hv ⟨(v 0, v 1), ⟨abs_le.1 h0, abs_le.1 h1⟩, ?_⟩
      ext i
      fin_cases i <;> simp
    ext i
    fin_cases i
    · simp
    · change exchangeShear G₁ G₂ μ v 1 = 0
      rw [exchangeShear_apply_one]
      by_cases h0 : |v 0| ≤ 6
      · have h1 : 2 < |v 1| := not_le.1 fun h1 => hbox ⟨h0, h1⟩
        have h3 : (3 / 4 : ℝ) ≤ |v 1 - 1| := by
          rw [le_abs]
          rcases lt_abs.1 h1 with h | h
          · left
            linarith
          · right
            linarith
        have h4 : (3 / 4 : ℝ) ≤ |v 1 - -1| := by
          rw [le_abs]
          rcases lt_abs.1 h1 with h | h
          · left
            linarith
          · right
            linarith
        rw [exchangeBumpAcross_eq_zero h3, exchangeBumpAcross_eq_zero h4]
        simp
      · rw [exchangeBumpAlong_eq_zero (not_le.1 h0).le]
        simp
  have hzero : ∀ v : EuclideanSpace ℝ (Fin 2), exchangeShear G₁ G₂ 0 v = 0 := by
    intro v
    -- at the scale `0` the graphs are the lines
    ext i
    fin_cases i
    · simp
    · change exchangeShear G₁ G₂ 0 v 1 = 0
      rw [exchangeShear_apply_one]
      simp [h1, h2]
  obtain ⟨ε, hε, h⟩ := Fibred.exists_pos_forall_lipschitzWith
    (H := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => exchangeShear G₁ G₂ p.1 p.2)
    (contDiff_exchangeShear hG₁ hG₂) hK hsupp hzero (c := 1 / 2) (by norm_num)
  exact ⟨ε, hε, fun μ hμ => h μ (by simpa [Real.norm_eq_abs] using hμ)⟩

end Skein.KRel

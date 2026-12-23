/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CupNormDefs
import Canon.Lemmas.Skein.Wall.RibbonTube
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The straight-line homotopy of the normalisation of the cup move is a ribbon move

The straight-line homotopy `Skein.cupNormCurve X₀ X₁ Y₁` from the graph `s ↦ (X₀ s, s)` to a
curve `s ↦ (X₁ s, Y₁ s)` whose second coordinate is nondecreasing consists of graphs over the
second coordinate at the times `u < 1`.  So it is a ribbon move (`Skein.IsRibbonMove`) in the
open box as soon as the last curve is regular and injective.

## Main result

* `Skein.isRibbonMove_cupNorm`: the ribbon move.
* `Skein.isOpen_cupNormBox`: the box is open.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

variable {X₀ X₁ Y₁ M₁ : ℝ → ℝ} {ε : ℝ}

/-- The box of the normalisation of the cup move is open. -/
theorem isOpen_cupNormBox : IsOpen cupNormBox := by
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | ∀ k, |p.1 k| < 3} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt
      (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst))
      continuous_const
  exact h1.inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

/-- The straight-line homotopy of the curves is smooth in the time and the parameter. -/
theorem contDiff_cupNormCurve (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁)
    (hY₁ : ContDiff ℝ ∞ Y₁) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => cupNormCurve X₀ X₁ Y₁ p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_const.sub contDiff_fst).mul (hX₀.comp contDiff_snd)).add
      (contDiff_fst.mul (hX₁.comp contDiff_snd))
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hY₁.comp contDiff_snd))

/-- The straight-line homotopy of the heights is smooth in the time and the parameter. -/
theorem contDiff_cupNormLevel (ε : ℝ) (hM₁ : ContDiff ℝ ∞ M₁) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => cupNormLevel ε M₁ p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul ((contDiff_const.mul contDiff_snd).div_const 2)).add
    (contDiff_fst.mul (hM₁.comp contDiff_snd))

/-- Before the time `1` the second coordinate of the straight-line homotopy is strictly
increasing: the curves are graphs over it. -/
theorem strictMono_cupNormCurve_one (X₀ X₁ : ℝ → ℝ) (hmono : Monotone Y₁) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) : StrictMono fun s => cupNormCurve X₀ X₁ Y₁ u s 1 := by
  intro s s' hss
  simp only [cupNormCurve_apply_one]
  have h1 : (1 - u) * s < (1 - u) * s' := mul_lt_mul_of_pos_left hss (by linarith)
  have h2 : u * Y₁ s ≤ u * Y₁ s' := mul_le_mul_of_nonneg_left (hmono hss.le) hu0
  linarith

/-- The curves of the straight-line homotopy are injective at the times of `[0, 1]`. -/
theorem injective_cupNormCurve (X₀ : ℝ → ℝ) (hmono : Monotone Y₁)
    (hinj : ∀ s s', X₁ s = X₁ s' → Y₁ s = Y₁ s' → s = s') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective (cupNormCurve X₀ X₁ Y₁ u) := by
  intro s s' h
  rcases hu.2.eq_or_lt with rfl | hlt
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp only [cupNormCurve_apply_zero, cupNormCurve_apply_one, sub_self, zero_mul, zero_add,
      one_mul] at h0 h1
    exact hinj s s' h0 h1
  · exact (strictMono_cupNormCurve_one X₀ X₁ hmono hu.1 hlt).injective
      (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h)

/-- The curves of the straight-line homotopy are regular at the times of `[0, 1]`. -/
theorem deriv_cupNormCurve_ne_zero (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁)
    (hY₁ : ContDiff ℝ ∞ Y₁) (hmono : Monotone Y₁)
    (hreg : ∀ s, deriv X₁ s ≠ 0 ∨ 0 < deriv Y₁ s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    deriv (cupNormCurve X₀ X₁ Y₁ u) s ≠ 0 := by
  intro h0
  have hdiff : DifferentiableAt ℝ (cupNormCurve X₀ X₁ Y₁ u) s :=
    ((contDiff_cupNormCurve hX₀ hX₁ hY₁).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) s
  have hd := hdiff.hasDerivAt
  rw [h0] at hd
  have hcoord : ∀ k : Fin 2, HasDerivAt (fun s => cupNormCurve X₀ X₁ Y₁ u s k) 0 s := fun k => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hd
    rw [map_zero] at h1
    exact h1
  have hX₀d := (hX₀.differentiable (by simp) s).hasDerivAt
  have hX₁d := (hX₁.differentiable (by simp) s).hasDerivAt
  have hY₁d := (hY₁.differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun s => cupNormCurve X₀ X₁ Y₁ u s 1)
      ((1 - u) * 1 + u * deriv Y₁ s) s :=
    ((hasDerivAt_id s).const_mul (1 - u)).add (hY₁d.const_mul u)
  have h0' : HasDerivAt (fun s => cupNormCurve X₀ X₁ Y₁ u s 0)
      ((1 - u) * deriv X₀ s + u * deriv X₁ s) s :=
    (hX₀d.const_mul (1 - u)).add (hX₁d.const_mul u)
  have e1 := h1.unique (hcoord 1)
  have e0 := h0'.unique (hcoord 0)
  have hY' : 0 ≤ deriv Y₁ s := hmono.deriv_nonneg
  rcases hu.2.eq_or_lt with rfl | hlt
  · simp only [sub_self, zero_mul, zero_add, one_mul] at e0 e1
    rcases hreg s with h | h
    · exact h e0
    · exact absurd e1 h.ne'
  · nlinarith [hu.1, hY', mul_nonneg hu.1 hY']

/-- The straight-line homotopy from the graph `s ↦ (X₀ s, s)` at the height `ε s / 2`
to a curve `(X₁, Y₁)` with `Y₁` nondecreasing, at the height `M₁`, which is the graph where
`s² ≥ 5`, is a ribbon move in the open box: for `u < 1` the curves are graphs over `x₁`. -/
theorem isRibbonMove_cupNorm {X₀ X₁ Y₁ M₁ : ℝ → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁) (hY₁ : ContDiff ℝ ∞ Y₁)
    (hM₁ : ContDiff ℝ ∞ M₁)
    (hout : ∀ s, 5 ≤ s ^ 2 → X₁ s = X₀ s ∧ Y₁ s = s ∧ M₁ s = ε * s / 2)
    (hmono : Monotone Y₁) (hreg : ∀ s, deriv X₁ s ≠ 0 ∨ 0 < deriv Y₁ s)
    (hinj : ∀ s s', X₁ s = X₁ s' → Y₁ s = Y₁ s' → s = s')
    (hX₀b : ∀ s, |X₀ s| ≤ 1) (hX₁b : ∀ s, |X₁ s| ≤ 1)
    (hY₁b : ∀ s, |Y₁ s| ≤ max (1 / 8) |s|)
    (hM₁b : ∀ s, |s| ≤ 3 → |M₁ s| ≤ 3 / 2) :
    IsRibbonMove cupNormBox (cupNormCurve X₀ X₁ Y₁) (cupNormLevel ε M₁) (-3) (-(5 / 2)) (5 / 2)
      3 where
  isOpen := isOpen_cupNormBox
  contDiff_curve := contDiff_cupNormCurve hX₀ hX₁ hY₁
  contDiff_height := contDiff_cupNormLevel ε hM₁
  le := by norm_num
  eq_zero := by
    intro u τ hτ
    have h5 : 5 ≤ τ ^ 2 := by
      by_contra hlt
      exact hτ ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hx, hy, hm⟩ := hout τ h5
    constructor
    · have e1 : (1 - u) * X₀ τ + u * X₁ τ = (1 - 0) * X₀ τ + 0 * X₁ τ := by
        rw [hx]
        ring
      have e2 : (1 - u) * τ + u * Y₁ τ = (1 - 0) * τ + 0 * Y₁ τ := by
        rw [hy]
        ring
      simp only [cupNormCurve, e1, e2]
    · simp only [cupNormLevel, hm]
      ring
  deriv_ne_zero := fun u hu τ _ => deriv_cupNormCurve_ne_zero hX₀ hX₁ hY₁ hmono hreg hu τ
  injOn := fun u hu => (injective_cupNormCurve X₀ hmono hinj hu).injOn
  mem := by
    intro u hu τ hτ σ hσ
    have hτa : |τ| ≤ 5 / 2 := abs_le.2 ⟨hτ.1, hτ.2⟩
    have hεa : |ε| = 1 := by
      rcases hε with rfl | rfl <;> simp
    have hu0 := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · change |(1 - u) * X₀ τ + u * X₁ τ| < 3
        have h1 := abs_le.1 (hX₀b τ)
        have h2 := abs_le.1 (hX₁b τ)
        rw [abs_lt]
        constructor <;> nlinarith
      · change |(1 - u) * τ + u * Y₁ τ| < 3
        have h1 := abs_le.1 hτa
        have h2 : |Y₁ τ| ≤ 5 / 2 := (hY₁b τ).trans (max_le (by norm_num) hτa)
        have h3 := abs_le.1 h2
        rw [abs_lt]
        constructor <;> nlinarith
    · change |(1 - u) * (ε * τ / 2) + u * M₁ τ + σ / 4| < 3
      have h1 : |ε * τ / 2| ≤ 5 / 4 := by
        rw [abs_div, abs_mul, hεa, one_mul, abs_two]
        linarith
      have h1' := abs_le.1 h1
      have h2 := abs_le.1 (hM₁b τ (hτa.trans (by norm_num)))
      rw [abs_lt]
      constructor <;> nlinarith [hσ.1, hσ.2]
  param_mem := by
    intro τ σ _ hmem
    have h1 : |cupNormCurve X₀ X₁ Y₁ 0 τ 1| < 3 := hmem.1 1
    rw [cupNormCurve_apply_one] at h1
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
    exact ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩

end Skein

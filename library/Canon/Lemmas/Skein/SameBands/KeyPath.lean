/-
The key path across the strip and its image under a strip immersion.
-/
import Canon.Lemmas.Skein.SameBands.StripImmersion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The key path across the strip

To compare the cores of two parametrisations of a Möbius band one needs a path across the strip
`ℝ × [-1, 1]` whose image under the change of parameters `ψ` (a strip immersion,
`Skein.IsStripImmersion`) is still under control.  The path is

`Skein.keyPath η x = (2πx, (1 - η) cos (πx) + √η sin (πx))`.

It commutes with the glide `(s, u) ↦ (s + 2π, -u)` (`Skein.keyPath_add_one`), stays in the open
strip (`Skein.abs_keyPath_snd_lt`), starts at height `1 - η` near the upper edge and after one
period arrives at height `-(1 - η)` near the lower edge, which it approaches steeply, with slope
`-π√η`, while its height above the edge is only `η`.

The **key lemma** `Skein.IsStripImmersion.exists_keyPath` says that for a suitable small `η` there
is a `δ` such that the second coordinate of `x ↦ ψ (keyPath η x)` has negative derivative on
`[1 - δ, 1]` and is greater on `[0, 1 - δ)` than at `1 - δ`: the image path ends with a descent
below everything that came before.  The proof uses the three estimates of a strip immersion near
and away from the lower edge: near the edge `∂ψ₂/∂u ≥ c > 0` and `|∂ψ₂/∂s| ≤ C (1 + u)`, so the
steep descent of the path wins against the horizontal motion; away from the edge `ψ₂ ≥ -1 + m`,
while the path ends at a point where `ψ₂` is less than `-1 + m`.

## Main definitions

* `Skein.keyPath η x`: the key path.

## Main results

* `Skein.keyPath_add_one`, `Skein.abs_keyPath_snd_lt`, `Skein.hasDerivAt_keyPath`,
  `Skein.contDiff_keyPath`: the key path commutes with the glide, stays in the open strip and is
  smooth, with the expected derivative.
* `Skein.IsStripImmersion.contDiff_comp_keyPath`: the image of the key path under a strip
  immersion is a smooth path.
* `Skein.IsStripImmersion.exists_keyPath`: the key lemma.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Skein

/-- The *key path* across the strip: `x ↦ (2πx, (1 - η) cos (πx) + √η sin (πx))`. -/
def keyPath (η x : ℝ) : ℝ × ℝ :=
  (2 * Real.pi * x, (1 - η) * Real.cos (Real.pi * x) + √η * Real.sin (Real.pi * x))

/-- The key path commutes with the glide `(s, u) ↦ (s + 2π, -u)`. -/
theorem keyPath_add_one (η x : ℝ) :
    keyPath η (x + 1) = ((keyPath η x).1 + 2 * Real.pi, -(keyPath η x).2) := by
  unfold keyPath
  ext
  · simp only
    ring
  · simp only [mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
    ring

/-- The key path stays in the open strip. -/
theorem abs_keyPath_snd_lt {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (x : ℝ) :
    |(keyPath η x).2| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  show ((1 - η) * Real.cos (Real.pi * x) + √η * Real.sin (Real.pi * x)) ^ 2 < 1
  have hc := Real.mul_self_sqrt h0.le
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * x)
  nlinarith [sq_nonneg ((1 - η) * Real.sin (Real.pi * x) - √η * Real.cos (Real.pi * x)),
    mul_pos h0 (sub_pos.2 h1)]

/-- The derivative of the key path. -/
theorem hasDerivAt_keyPath (η x : ℝ) :
    HasDerivAt (keyPath η) (2 * Real.pi, Real.pi *
      (-(1 - η) * Real.sin (Real.pi * x) + √η * Real.cos (Real.pi * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h3 := (h2.cos.const_mul (1 - η)).add (h2.sin.const_mul (√η))
  refine HasDerivAt.congr_deriv (HasDerivAt.prodMk h1 h3) ?_
  ext
  · rfl
  · simp only
    ring

/-- The key path is smooth. -/
theorem contDiff_keyPath (η : ℝ) : ContDiff ℝ ∞ (keyPath η) := by
  unfold keyPath
  fun_prop

/-! ### The arithmetic of the key lemma -/

/-- In the second quadrant, the cosine is at most `-(1 - sin)`. -/
private theorem cos_le_of_sq_add_sq {S C : ℝ} (hsq : S ^ 2 + C ^ 2 = 1) (hC : C ≤ 0)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) : C ≤ -(1 - S) := by
  by_contra h
  have h1 : 0 < 1 - S + C := by linarith [not_le.1 h]
  have h2 : 0 < 1 - S - C := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg hS0 (sub_nonneg.2 hS1)]

/-- The height of the key path above the lower edge, in terms of the sine of the angle. -/
private theorem height_le {η S C : ℝ} (hsq : S ^ 2 + C ^ 2 = 1) (hC0 : C ≤ 0) (hC1 : -1 ≤ C)
    (hη : 0 ≤ η) : 1 + (1 - η) * C ≤ η + S ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + C) (by linarith : (0 : ℝ) ≤ η - C)]

/-- The slope of the key path near the lower edge. -/
private theorem slope_le {η c S C : ℝ} (hη : η ≤ 1 / 2) (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 2)
    (hc : 0 ≤ c) (hC : C ≤ -(1 - S)) : -(1 - η) * S + c * C ≤ -(S + c) / 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - η) hS0,
    mul_nonneg hc (by linarith : (0 : ℝ) ≤ -(1 - S) - C),
    mul_nonneg hc (by linarith : (0 : ℝ) ≤ 1 / 2 - S)]

namespace IsStripImmersion

variable {ψ : ℝ × ℝ → ℝ × ℝ}

/-- The image of the key path under a strip immersion is a smooth path. -/
theorem contDiff_comp_keyPath (hψ : IsStripImmersion ψ) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ContDiff ℝ ∞ fun x => ψ (keyPath η x) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (hψ.contDiffAt (abs_keyPath_snd_lt h0 h1 x)).comp x (contDiff_keyPath η).contDiffAt

/-- **The key lemma.**  For a strip immersion `ψ` there are a small `η` and a `δ` such that along
the image `x ↦ ψ (keyPath η x)` of the key path the second coordinate has negative derivative on
`[1 - δ, 1]`, and is greater at every point of `[0, 1 - δ)` than at `1 - δ`. -/
theorem exists_keyPath (hψ : IsStripImmersion ψ) :
    ∃ η δ : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ x ∈ Icc (1 - δ) 1, deriv (fun y => (ψ (keyPath η y)).2) x < 0) ∧
      ∀ x ∈ Ico 0 (1 - δ), (ψ (keyPath η (1 - δ))).2 < (ψ (keyPath η x)).2 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  -- the estimates near the lower edge, over one period
  obtain ⟨ρ, hρ0, hρ1, c₁, hc₁, hE1⟩ := hψ.exists_collar_bot 0 (2 * Real.pi)
  obtain ⟨C₁, hC₁, hE2⟩ := hψ.exists_bound_bot 0 (2 * Real.pi)
  -- the bound for the sine of the angle, and the corresponding last stretch of the path
  set K : ℝ := c₁ / (16 * C₁) with hK
  have hK0 : 0 < K := by positivity
  have hCK : C₁ * K = c₁ / 16 := by
    rw [hK]
    field_simp
  set S₀ : ℝ := min (min (1 / 2) K) (ρ / 3) with hS₀
  have hS₀0 : 0 < S₀ := by positivity
  have hS₀a : S₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hS₀b : S₀ ≤ K := (min_le_left _ _).trans (min_le_right _ _)
  have hS₀c : S₀ ≤ ρ / 3 := min_le_right _ _
  set δ₂ : ℝ := S₀ / Real.pi with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₂S : Real.pi * δ₂ = S₀ := by
    rw [hδ₂]
    field_simp
  have hδ₂1 : δ₂ < 1 / 2 := by
    rw [hδ₂, div_lt_iff₀ hpi]
    linarith
  -- away from the lower edge
  have hcos1 : Real.cos S₀ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
    linarith
  have hcos0 : 0 ≤ Real.cos S₀ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  obtain ⟨m, hm0, hE3⟩ := hψ.exists_snd_ge 0 (2 * Real.pi)
    (u₀ := -Real.cos S₀) (by linarith)
  -- near the point of the lower edge where the path ends
  have hcont : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Icc (0 : ℝ) η₁,
      (ψ (2 * Real.pi, -1 + η)).2 < -1 + m := by
    have hpath : ContinuousOn (fun t : ℝ => (ψ (2 * Real.pi, -1 + t)).2) (Icc 0 1) :=
      (continuous_snd.comp_continuousOn hψ.continuousOn).comp
        (by fun_prop : Continuous fun t : ℝ => ((2 * Real.pi, -1 + t) : ℝ × ℝ)).continuousOn
        fun t ht => ⟨mem_univ _, by constructor <;> simp only <;> linarith [ht.1, ht.2]⟩
    have h0 : (fun t : ℝ => (ψ (2 * Real.pi, -1 + t)).2) 0 < -1 + m := by
      simp only [add_zero, hψ.snd_bot]
      linarith
    have hev := (hpath 0 (left_mem_Icc.2 zero_le_one)).eventually (gt_mem_nhds h0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (ε / 2) 1, by positivity, fun η hη => hball ⟨?_, hη.1, hη.2.trans
      (min_le_right _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hη.1]
    linarith [hη.2, min_le_left (ε / 2) 1]
  obtain ⟨η₁, hη₁0, hη₁⟩ := hcont
  -- the choice of `η`
  set η : ℝ := min (min (1 / 2) (ρ / 3)) (min (K ^ 2) η₁) with hη
  have hη0 : 0 < η := by positivity
  have hηa : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ ρ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ K ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηd : η ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hη1 : η < 1 := by linarith
  have hc0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hcK : √η ≤ K := (Real.sqrt_le_left hK0.le).2 hηc
  have hc1 : √η ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    linarith
  have hcc : √η * √η = η := Real.mul_self_sqrt hη0.le
  -- the second coordinate along the image of the path, and its derivative
  have hin : ∀ x : ℝ, |(keyPath η x).2| < 1 := abs_keyPath_snd_lt hη0 hη1
  have hgd : ∀ x : ℝ, HasDerivAt (fun y => (ψ (keyPath η y)).2)
      (2 * Real.pi * (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (keyPath η x) (1, 0)).2 +
        Real.pi * (-(1 - η) * Real.sin (Real.pi * x) + √η * Real.cos (Real.pi * x)) *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (keyPath η x) (0, 1)).2) x := by
    intro x
    have h1 := (hψ.hasFDerivAt (hin x)).comp_hasDerivAt x (hasDerivAt_keyPath η x)
    refine (hasFDerivAt_snd.comp_hasDerivAt x h1).congr_deriv ?_
    have e : ((2 * Real.pi, Real.pi * (-(1 - η) * Real.sin (Real.pi * x) +
        √η * Real.cos (Real.pi * x))) : ℝ × ℝ) = (2 * Real.pi) • ((1, 0) : ℝ × ℝ) +
        (Real.pi * (-(1 - η) * Real.sin (Real.pi * x) + √η * Real.cos (Real.pi * x))) •
          ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul]
    simp only [ContinuousLinearMap.coe_snd', Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  -- the descent on the last stretch
  have hneg : ∀ x ∈ Icc (1 - δ₂) 1, deriv (fun y => (ψ (keyPath η y)).2) x < 0 := by
    intro x hx
    rw [(hgd x).deriv]
    set S := Real.sin (Real.pi * x) with hS
    set Cc := Real.cos (Real.pi * x) with hCc
    have hpx1 : Real.pi * x ≤ Real.pi := mul_le_of_le_one_right hpi.le hx.2
    have hpx2 : Real.pi - S₀ ≤ Real.pi * x := by
      have := mul_le_mul_of_nonneg_left hx.1 hpi.le
      rwa [mul_sub, mul_one, hδ₂S] at this
    have hS0 : 0 ≤ S := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hpx1
    have hSS₀ : S ≤ S₀ := by
      have h1 : S = Real.sin (Real.pi - Real.pi * x) := (Real.sin_pi_sub _).symm
      have h2 : Real.sin (Real.pi - Real.pi * x) ≤ Real.pi - Real.pi * x :=
        Real.sin_le (by linarith)
      linarith
    have hCc0 : Cc ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have hsq : S ^ 2 + Cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hS1 : S ≤ 1 / 2 := hSS₀.trans hS₀a
    -- the cosine is close to `-1`
    have hCcS : Cc ≤ -(1 - S) := cos_le_of_sq_add_sq hsq hCc0 hS0 (by linarith)
    -- the point of the path is in the collar of the lower edge
    have hU : (keyPath η x).2 = (1 - η) * Cc + √η * S := rfl
    have hU1 : 1 + (keyPath η x).2 ≤ η + S ^ 2 + √η * S := by
      rw [hU]
      linarith [height_le hsq hCc0 (Real.neg_one_le_cos _) hη0.le]
    have hU2 : -1 ≤ (keyPath η x).2 := (abs_lt.1 (hin x)).1.le
    have hSsq : S ^ 2 ≤ S := by
      rw [sq]
      exact mul_le_of_le_one_left hS0 (by linarith)
    have hcS : √η * S ≤ S := mul_le_of_le_one_left hS0 hc1
    have hs : (keyPath η x).1 ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨mul_nonneg (by positivity) (by linarith [hx.1]),
        mul_le_of_le_one_right (by positivity) hx.2⟩
    have hB := hE1 _ hs (keyPath η x).2 ⟨hU2, by linarith⟩
    have hA := hE2 _ hs (keyPath η x).2 ⟨hU2, by linarith⟩
    rw [Prod.mk.eta] at hB hA
    set A := (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (keyPath η x) (1, 0)).2 with hAdef
    set B := (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (keyPath η x) (0, 1)).2 with hBdef
    -- the horizontal motion is small
    have hA1 : A ≤ C₁ * (η + S ^ 2 + √η * S) :=
      (le_abs_self A).trans (hA.trans (mul_le_mul_of_nonneg_left hU1 hC₁.le))
    have h1 : C₁ * η ≤ c₁ / 16 * √η :=
      calc C₁ * η = C₁ * √η * √η := by rw [mul_assoc, hcc]
        _ ≤ C₁ * K * √η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcK hC₁.le) hc0.le
        _ = c₁ / 16 * √η := by rw [hCK]
    have h2 : C₁ * S ^ 2 ≤ c₁ / 16 * S :=
      calc C₁ * S ^ 2 = C₁ * S * S := by ring
        _ ≤ C₁ * K * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSS₀.trans hS₀b) hC₁.le) hS0
        _ = c₁ / 16 * S := by rw [hCK]
    have h3 : C₁ * (√η * S) ≤ c₁ / 16 * S :=
      calc C₁ * (√η * S) = C₁ * √η * S := by ring
        _ ≤ C₁ * K * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcK hC₁.le) hS0
        _ = c₁ / 16 * S := by rw [hCK]
    -- the descent is steep
    have hw : -(1 - η) * S + √η * Cc ≤ -(S + √η) / 2 := slope_le hηa hS0 hS1 hc0.le hCcS
    have hwB : (-(1 - η) * S + √η * Cc) * B ≤ -(S + √η) / 2 * c₁ :=
      (mul_le_mul_of_nonneg_right hw (hc₁.le.trans hB)).trans
        (mul_le_mul_of_nonpos_left hB (by linarith))
    have hc₁c := mul_pos hc₁ hc0
    have hc₁S := mul_nonneg hc₁.le hS0
    have hfin : 2 * A + (-(1 - η) * S + √η * Cc) * B < 0 := by linarith
    have hmul := mul_neg_of_pos_of_neg hpi hfin
    have e : 2 * Real.pi * A + Real.pi * (-(1 - η) * S + √η * Cc) * B =
        Real.pi * (2 * A + (-(1 - η) * S + √η * Cc) * B) := by ring
    rw [e]
    exact hmul
  -- the path ends where the second coordinate is less than `-1 + m`
  have hg1 : (ψ (keyPath η 1)).2 < -1 + m := by
    have h1 : keyPath η 1 = (2 * Real.pi, -1 + η) := by
      unfold keyPath
      ext
      · simp
      · simp only [mul_one, Real.cos_pi, Real.sin_pi]
        ring
    rw [h1]
    exact hη₁ η ⟨hη0.le, hηd⟩
  -- the choice of `δ`
  obtain ⟨δ', hδ'0, hδ'⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ∀ x : ℝ, |x - 1| < δ' →
      (ψ (keyPath η x)).2 < -1 + m := by
    have hev := (hgd 1).continuousAt.eventually (gt_mem_nhds hg1)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε, hε, fun x hx => hball (by rwa [Real.dist_eq])⟩
  have hδ0 : 0 < min δ₂ (δ' / 2) := by positivity
  have hδ2 : min δ₂ (δ' / 2) ≤ δ₂ := min_le_left _ _
  have hδd : min δ₂ (δ' / 2) ≤ δ' / 2 := min_le_right _ _
  refine ⟨η, min δ₂ (δ' / 2), hη0, hη1, hδ0, by linarith,
    fun x hx => hneg x ⟨by linarith [hx.1], hx.2⟩, fun x hx => ?_⟩
  set δ := min δ₂ (δ' / 2) with hδ
  have hgδ : (ψ (keyPath η (1 - δ))).2 < -1 + m := by
    apply hδ'
    rw [show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ0]
    linarith
  by_cases hx2 : x ≤ 1 - δ₂
  · -- before the last stretch the path is away from the lower edge
    have hpx0 : 0 ≤ Real.pi * x := mul_nonneg hpi.le hx.1
    have hpx2 : Real.pi * x ≤ Real.pi - S₀ := by
      have := mul_le_mul_of_nonneg_left hx2 hpi.le
      rwa [mul_sub, mul_one, hδ₂S] at this
    have hsin : 0 ≤ Real.sin (Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpx0 (by linarith)
    have hcos : -Real.cos S₀ ≤ Real.cos (Real.pi * x) := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hpx0 (by linarith) hpx2
    have hU : -Real.cos S₀ ≤ (keyPath η x).2 := by
      show -Real.cos S₀ ≤ (1 - η) * Real.cos (Real.pi * x) + √η * Real.sin (Real.pi * x)
      have h1 : 0 ≤ √η * Real.sin (Real.pi * x) := mul_nonneg hc0.le hsin
      rcases le_or_gt 0 (Real.cos (Real.pi * x)) with h2 | h2
      · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) h2]
      · linarith [mul_nonpos_of_nonneg_of_nonpos hη0.le h2.le]
    have h1 := hE3 (keyPath η x).1
      (show 2 * Real.pi * x ∈ Icc (0 : ℝ) (2 * Real.pi) from
        ⟨mul_nonneg (by positivity) hx.1, mul_le_of_le_one_right (by positivity) (by linarith)⟩)
      (keyPath η x).2 ⟨hU, (abs_lt.1 (hin x)).2.le⟩
    rw [Prod.mk.eta] at h1
    linarith
  · -- on the last stretch the second coordinate decreases
    have hanti : StrictAntiOn (fun y => (ψ (keyPath η y)).2) (Icc (1 - δ₂) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y _ => (hgd y).continuousAt.continuousWithinAt)
        fun y hy => hneg y (interior_subset hy)
    exact hanti ⟨(not_le.1 hx2).le, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2

end IsStripImmersion

end Skein

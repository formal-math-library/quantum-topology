/-
Bands around a meridian of the torus chart which turn about their core.
-/
import Canon.Lemmas.Skein.HopfTriple

/-!
# Turning bands in the torus chart

In the periodic chart of a thickened torus (`Canon.Lemmas.Skein.TorusChart`) the band of
half-width `1/4` along the first coordinate axis closes up to a band around a meridian of the
torus.  Here this band is turned about its core: given functions `C`, `S` with `C² + S² = 1`
which are equal to `1` and `0` outside the interval `(-1, 1)`, the cross-section of the band over
the point `t` of the axis, `|t| ≤ 5`, is the segment from `-(C t, S t) / 4` to `(C t, S t) / 4`.
For `C = 1`, `S = 0` this is the flat band; for `(C, S) = (cos θ, sin θ)` with an angle `θ` which
grows from `0` to `2π` it is the band with one full twist.

## Main definitions and results

* `Skein.HopfTriple.turnCore C S`: the band before the chart.
* `Skein.HopfTriple.isBandFamily_turnBand`: it is a family of one band.
* `Skein.HopfTriple.bandSet_turnBand_inter`: its trace in the image of the cube `[-3, 3]³`.
* `Skein.HopfTriple.bandSet_turnBand_diff_eq`: two such bands agree outside the image of the cube.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- The band along the first coordinate axis whose cross-section over the point `10 τ` of the
axis is the segment from `-(C, S) / 4` to `(C, S) / 4`, the functions `C` and `S` being taken at
`10 (τ - round τ)`, so that the band has period `1` in `τ`. -/
def turnCore (C S : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[10 * p.1, p.2 / 4 * C (10 * (p.1 - round p.1)), p.2 / 4 * S (10 * (p.1 - round p.1))]

variable {C S : ℝ → ℝ}

@[simp] theorem turnCore_apply_zero (p : ℝ × ℝ) : turnCore C S p 0 = 10 * p.1 := rfl

@[simp] theorem turnCore_apply_one (p : ℝ × ℝ) :
    turnCore C S p 1 = p.2 / 4 * C (10 * (p.1 - round p.1)) := rfl

@[simp] theorem turnCore_apply_two (p : ℝ × ℝ) :
    turnCore C S p 2 = p.2 / 4 * S (10 * (p.1 - round p.1)) := rfl

/-- A function which is constant outside `(-1, 1)` is compatible with the period `10`. -/
theorem turn_compat {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t, 1 ≤ |t| → f t = c) (x : ℝ)
    (h1 : 1 / 10 ≤ x) (h2 : x ≤ 1 - 1 / 10) : f (10 * (x - 1)) = f (10 * x) := by
  rw [hf (10 * (x - 1)) (by rw [abs_of_nonpos (by linarith)]; linarith),
    hf (10 * x) (by rw [abs_of_nonneg (by linarith)]; linarith)]

/-- In the variable `t = 10 τ`, for `|t| ≤ 5`, the periodic extension is the function. -/
theorem turn_div_ten {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t, 1 ≤ |t| → f t = c) {t : ℝ} (ht : |t| ≤ 5) :
    f (10 * (t / 10 - round (t / 10))) = f t := by
  have h := Real.comp_sub_round_eq_self (fun x => f (10 * x)) (by norm_num : (1 / 10 : ℝ) < 1 / 2)
    (turn_compat hf) (x := t / 10)
    (by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]; linarith)
  rw [h, mul_div_cancel₀ t (by norm_num : (10 : ℝ) ≠ 0)]

theorem turn_add_int (f : ℝ → ℝ) (τ : ℝ) (k : ℤ) :
    f (10 * (τ + k - round (τ + k))) = f (10 * (τ - round τ)) :=
  Real.comp_sub_round_add_int (fun x => f (10 * x)) τ k

theorem contDiff_turn {f : ℝ → ℝ} {c : ℝ} (hf : ContDiff ℝ ∞ f) (hc : ∀ t, 1 ≤ |t| → f t = c) :
    ContDiff ℝ ∞ fun τ : ℝ => f (10 * (τ - round τ)) :=
  Real.contDiff_comp_sub_round (f := fun x => f (10 * x))
    (hf.comp (contDiff_const.mul contDiff_id)) (by norm_num : (1 / 10 : ℝ) < 1 / 2)
    (turn_compat hc)

theorem contDiff_turnCore (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0) :
    ContDiff ℝ ∞ (turnCore C S) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul contDiff_fst
  · exact (contDiff_snd.div_const 4).mul ((contDiff_turn hC hC1).comp contDiff_fst)
  · exact (contDiff_snd.div_const 4).mul ((contDiff_turn hS hS1).comp contDiff_fst)

theorem injective_fderiv_turnCore (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1) (hC1 : ∀ t, 1 ≤ |t| → C t = 1)
    (hS1 : ∀ t, 1 ≤ |t| → S t = 0) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (turnCore C S) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ (turnCore C S) p :=
    (contDiff_turnCore hC hS hC1 hS1).differentiable (by simp) p
  have h0 := hasDerivAt_line_apply hd v 0
  have h1 := hasDerivAt_line_apply hd v 1
  have h2 := hasDerivAt_line_apply hd v 2
  simp only [hv, turnCore_apply_zero, turnCore_apply_one, turnCore_apply_two, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.zero_apply] at h0 h1 h2
  have e0 : HasDerivAt (fun t : ℝ => 10 * (p.1 + t * v.1)) (10 * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul 10
  have a0 : v.1 = 0 := by
    have := h0.unique e0
    linarith
  simp only [a0, mul_zero, add_zero] at h1 h2
  have e1 : HasDerivAt (fun t : ℝ => (p.2 + t * v.2) / 4 * C (10 * (p.1 - round p.1)))
      (v.2 / 4 * C (10 * (p.1 - round p.1))) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).div_const 4).mul_const
      (C (10 * (p.1 - round p.1)))
  have e2 : HasDerivAt (fun t : ℝ => (p.2 + t * v.2) / 4 * S (10 * (p.1 - round p.1)))
      (v.2 / 4 * S (10 * (p.1 - round p.1))) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).div_const 4).mul_const
      (S (10 * (p.1 - round p.1)))
  have a1 := h1.unique e1
  have a2 := h2.unique e2
  have hq := hsq (10 * (p.1 - round p.1))
  have a3 : v.2 = 0 := by
    have : v.2 ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  ext <;> simp [a0, a3]

/-- The absolute value of a point of the segment from `-(C, S) / 4` to `(C, S) / 4` is at most
`1/4` in each coordinate. -/
theorem abs_turn_le (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1) {s : ℝ} (hs : |s| ≤ 1) (u : ℝ) :
    |s / 4 * C u| ≤ 1 / 4 ∧ |s / 4 * S u| ≤ 1 / 4 := by
  have hq := hsq u
  have hC : |C u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (S u)])
  have hS : |S u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (C u)])
  have h4 : |s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  constructor
  · rw [abs_mul]
    calc |s / 4| * |C u| ≤ 1 / 4 * 1 := mul_le_mul h4 hC (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _
  · rw [abs_mul]
    calc |s / 4| * |S u| ≤ 1 / 4 * 1 := mul_le_mul h4 hS (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _

theorem torusChart_turnCore_eq (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1) {τ s τ' s' : ℝ}
    (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : torusChart (turnCore C S (τ, s)) = torusChart (turnCore C S (τ', s'))) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
  simp only [turnCore_apply_zero, turnCore_apply_one, turnCore_apply_two] at hm hn h2
  have hτ : τ' = τ + m := by linarith
  have b1 := (abs_le.1 (abs_turn_le hsq hs (10 * (τ - round τ))).1)
  have b2 := (abs_le.1 (abs_turn_le hsq hs' (10 * (τ' - round τ'))).1)
  have hn0 : n = 0 := int_eq_zero (by linarith) (by linarith)
  rw [hn0] at hn
  subst hτ
  rw [turn_add_int C τ m] at hn
  rw [turn_add_int S τ m] at h2
  have hq := hsq (10 * (τ - round τ))
  refine ⟨?_, m, rfl⟩
  have : (s - s') ^ 2 = 0 := by
    simp only [Int.cast_zero, mul_zero, add_zero] at hn
    nlinarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

/-- The turning band is a family of one band in `ℝ³`. -/
theorem isBandFamily_turnBand (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1) (hC1 : ∀ t, 1 ≤ |t| → C t = 1)
    (hS1 : ∀ t, 1 ≤ |t| → S t = 0) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun _ : Fin 1 => torusChart ∘ turnCore C S := by
  refine isBandFamily_torusChart_comp (fun _ => turnCore C S)
    (fun _ => contDiff_turnCore hC hS hC1 hS1) (fun _ τ s => ?_)
    (fun _ τ s => injective_fderiv_turnCore hC hS hsq hC1 hS1 _)
    (fun i j τ s τ' s' hs hs' h => ?_)
  · refine torusChart_eq_of_lattice (m := 1) (n := 0) ?_ ?_ ?_
    · simp
      ring
    · have := turn_add_int C τ 1
      simp only [Int.cast_one] at this
      simp only [turnCore_apply_one, this, Int.cast_zero, mul_zero, add_zero]
    · have := turn_add_int S τ 1
      simp only [Int.cast_one] at this
      simp only [turnCore_apply_two, this]
  · obtain ⟨h1, h2⟩ := torusChart_turnCore_eq hsq hs hs' h
    exact ⟨Subsingleton.elim _ _, h1, h2⟩

/-- In the cell `[-5, 5] × [-5, 5] × ℝ` the turning band consists of the segments from
`-(C, S) / 4` to `(C, S) / 4` over the points of the first coordinate axis. -/
theorem torusChart_mem_turnBand_iff (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1)
    (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5) (h1 : |q 1| ≤ 5) :
    torusChart q ∈ bandSet (fun _ : Fin 1 => torusChart ∘ turnCore C S) ↔
      ∃ s : ℝ, |s| ≤ 1 ∧ q 1 = s / 4 * C (q 0) ∧ q 2 = s / 4 * S (q 0) := by
  constructor
  · rintro ⟨i, τ, s, hs, h⟩
    replace h : torusChart (turnCore C S (τ, s)) = torusChart q := h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
    simp only [turnCore_apply_zero, turnCore_apply_one, turnCore_apply_two] at hm hn h2
    have b1 := (abs_le.1 (abs_turn_le hsq hs (10 * (τ - round τ))).1)
    rw [abs_le] at h1
    have hn0 : n = 0 := int_eq_zero (by linarith) (by linarith)
    have hq0 : q 0 / 10 = τ + m := by linarith
    have eC : C (q 0) = C (10 * (τ - round τ)) := by
      rw [← turn_div_ten hC1 h0, hq0, turn_add_int C τ m]
    have eS : S (q 0) = S (10 * (τ - round τ)) := by
      rw [← turn_div_ten hS1 h0, hq0, turn_add_int S τ m]
    refine ⟨s, hs, ?_, ?_⟩
    · rw [hn, hn0, eC]
      simp
    · rw [h2, eS]
  · rintro ⟨s, hs, e1, e2⟩
    refine ⟨0, q 0 / 10, s, hs, ?_⟩
    change torusChart (turnCore C S (q 0 / 10, s)) = torusChart q
    congr 1
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, turnCore_apply_zero]
      rw [mul_div_cancel₀ (q 0) (by norm_num : (10 : ℝ) ≠ 0)]
    · simp only [Fin.mk_one, Fin.isValue, turnCore_apply_one]
      rw [turn_div_ten hC1 h0, e1]
    · simp only [Fin.reduceFinMk, Fin.isValue, turnCore_apply_two]
      rw [turn_div_ten hS1 h0, e2]

/-- Inside the image of the cube `[-3, 3]³` the turning band is the image of the segments from
`-(C, S) / 4` to `(C, S) / 4` over the points of the first coordinate axis. -/
theorem bandSet_turnBand_inter (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1)
    (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0) :
    bandSet (fun _ : Fin 1 => torusChart ∘ turnCore C S) ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' ({p | ∃ s : ℝ, |s| ≤ 1 ∧ p 1 = s / 4 * C (p 0) ∧ p 2 = s / 4 * S (p 0)} ∩
        {p | ∀ k, |p k| ≤ 3}) := by
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    exact ⟨c, ⟨(torusChart_mem_turnBand_iff hsq hC1 hS1 (by linarith) (by linarith)).1 hx, hc⟩,
      rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    exact ⟨(torusChart_mem_turnBand_iff hsq hC1 hS1 (by linarith) (by linarith)).2 hc', c, hc,
      rfl⟩

theorem bandSet_turnBand_subset_range :
    bandSet (fun _ : Fin 1 => torusChart ∘ turnCore C S) ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨turnCore C S (s, t), rfl⟩

/-- Two turning bands agree outside the image of the cube `[-3, 3]³`: there both are the flat
band. -/
theorem bandSet_turnBand_diff_eq {C' S' : ℝ → ℝ} (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1)
    (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0)
    (hsq' : ∀ t, C' t ^ 2 + S' t ^ 2 = 1) (hC1' : ∀ t, 1 ≤ |t| → C' t = 1)
    (hS1' : ∀ t, 1 ≤ |t| → S' t = 0) :
    bandSet (fun _ : Fin 1 => torusChart ∘ turnCore C S) \ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      bandSet (fun _ : Fin 1 => torusChart ∘ turnCore C' S') \
        torusChart '' {p | ∀ k, |p k| ≤ 3} := by
  refine diff_image_cube_eq bandSet_turnBand_subset_range bandSet_turnBand_subset_range
    fun q h0 h1 hq => ?_
  rw [torusChart_mem_turnBand_iff hsq hC1 hS1 h0 h1,
    torusChart_mem_turnBand_iff hsq' hC1' hS1' h0 h1]
  rcases le_or_gt 1 |q 0| with h | h
  · rw [hC1 _ h, hS1 _ h, hC1' _ h, hS1' _ h]
  · refine iff_of_false ?_ ?_
    · rintro ⟨s, hs, e1, e2⟩
      refine hq (forall_abs_le_iff.2 ⟨by linarith, ?_, ?_⟩)
      · rw [e1]
        exact (abs_turn_le hsq hs _).1.trans (by norm_num)
      · rw [e2]
        exact (abs_turn_le hsq hs _).2.trans (by norm_num)
    · rintro ⟨s, hs, e1, e2⟩
      refine hq (forall_abs_le_iff.2 ⟨by linarith, ?_, ?_⟩)
      · rw [e1]
        exact (abs_turn_le hsq' hs _).1.trans (by norm_num)
      · rw [e2]
        exact (abs_turn_le hsq' hs _).2.trans (by norm_num)

/-- Inside the image of the cube `[-3, 3]³` the turning band is run through by the strip
`(t, s) ↦ (t, s / 4 · C t, s / 4 · S t)`. -/
theorem turnBand_apply (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0) {t : ℝ}
    (ht : |t| ≤ 5) (s : ℝ) :
    torusChart (turnCore C S (t / 10, s)) = torusChart !₂[t, s / 4 * C t, s / 4 * S t] := by
  rw [turnCore, turn_div_ten hC1 ht, turn_div_ten hS1 ht,
    mul_div_cancel₀ t (by norm_num : (10 : ℝ) ≠ 0)]

end Skein.HopfTriple

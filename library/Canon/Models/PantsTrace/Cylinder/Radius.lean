import Canon.Models.PantsTrace.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Abs

open Set Real
open scoped ContDiff

noncomputable section

namespace PantsTrace

/-- `smax 0 f g = max f g`. -/
theorem smax_zero (f g : ℝ) : smax 0 f g = max f g := by
  unfold smax
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, sqrt_sq_eq_abs]
  rcases le_total f g with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- `smax` depends on `ε` through `|ε|`, monotonically. -/
theorem smax_mono {ε ε' : ℝ} (h : |ε| ≤ |ε'|) (f g : ℝ) : smax ε f g ≤ smax ε' f g := by
  unfold smax
  have : ε ^ 2 ≤ ε' ^ 2 := sq_le_sq.2 h
  have := Real.sqrt_le_sqrt (show ((f - g) / 2) ^ 2 + ε ^ 2 ≤ ((f - g) / 2) ^ 2 + ε' ^ 2 by
    linarith)
  linarith

/-- `smax` is never below `max`. -/
theorem le_smax (ε f g : ℝ) : max f g ≤ smax ε f g := by
  rw [← smax_zero]; exact smax_mono (by rw [abs_zero]; exact abs_nonneg ε) f g

/-- `smax` exceeds `max` by at most `|ε|`. -/
theorem smax_le (ε f g : ℝ) : smax ε f g ≤ max f g + |ε| := by
  rw [← smax_zero]
  unfold smax
  have h1 : √(((f - g) / 2) ^ 2 + ε ^ 2) ≤ √(((f - g) / 2) ^ 2 + 0 ^ 2) + |ε| := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 0 ≤ √(((f - g) / 2) ^ 2 + 0 ^ 2) := Real.sqrt_nonneg _
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ ((f - g) / 2) ^ 2 + 0 ^ 2 by positivity)
    nlinarith [sq_abs ε, abs_nonneg ε]
  linarith

/-- The radicand of `smax` is positive off the corner. -/
theorem smax_radicand_pos {ε f g : ℝ} (h : f ≠ g ∨ ε ≠ 0) : 0 < ((f - g) / 2) ^ 2 + ε ^ 2 := by
  rcases h with h | h
  · have : (f - g) / 2 ≠ 0 := fun h' => h (by linarith)
    have : 0 < ((f - g) / 2) ^ 2 := by positivity
    positivity
  · have : 0 < ε ^ 2 := by positivity
    positivity

/-- `smax` is jointly smooth off the corner `f = g, ε = 0`. -/
theorem contDiffAt_smax {ε f g : ℝ} (h : f ≠ g ∨ ε ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ × ℝ => smax p.1 p.2.1 p.2.2) (ε, f, g) := by
  unfold smax
  exact ContDiffAt.add (by fun_prop) (ContDiffAt.sqrt (by fun_prop) (smax_radicand_pos h).ne')

/-- The derivative of `smax` along a curve: `λ f' + (1 - λ) g' + μ ε'`, with
`λ = 1/2 + (f - g)/(4 s)`, `μ = ε / s`, `s = √(((f - g)/2)² + ε²)`. -/
theorem hasDerivAt_smax {ε f g : ℝ → ℝ} {ε' f' g' x : ℝ} (hε : HasDerivAt ε ε' x)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : f x ≠ g x ∨ ε x ≠ 0) :
    HasDerivAt (fun y => smax (ε y) (f y) (g y))
      ((1 / 2 + (f x - g x) / (4 * √(((f x - g x) / 2) ^ 2 + ε x ^ 2))) * f' +
        (1 / 2 - (f x - g x) / (4 * √(((f x - g x) / 2) ^ 2 + ε x ^ 2))) * g' +
        ε x / √(((f x - g x) / 2) ^ 2 + ε x ^ 2) * ε') x := by
  have hp := smax_radicand_pos h
  have hr : HasDerivAt (fun y => ((f y - g y) / 2) ^ 2 + ε y ^ 2)
      (2 * ((f x - g x) / 2) * ((f' - g') / 2) + 2 * ε x * ε') x :=
    ((((hf.sub hg).div_const 2).pow 2).add (hε.pow 2)).congr_deriv
      (by simp only [Pi.sub_apply]; push_cast; ring)
  have hq : HasDerivAt (fun y => smax (ε y) (f y) (g y)) ((f' + g') / 2 +
      (2 * ((f x - g x) / 2) * ((f' - g') / 2) + 2 * ε x * ε') /
        (2 * √(((f x - g x) / 2) ^ 2 + ε x ^ 2))) x :=
    ((hf.add hg).div_const 2).add (hr.sqrt hp.ne')
  refine hq.congr_deriv ?_
  have hs : 0 < √(((f x - g x) / 2) ^ 2 + ε x ^ 2) := Real.sqrt_pos.2 hp
  generalize √(((f x - g x) / 2) ^ 2 + ε x ^ 2) = s at hs ⊢
  field_simp
  ring

/-- The weight of `f'` in `hasDerivAt_smax` lies in `[0, 1]`. -/
theorem smax_weight_mem (ε f g : ℝ) (h : f ≠ g ∨ ε ≠ 0) :
    0 ≤ 1 / 2 + (f - g) / (4 * √(((f - g) / 2) ^ 2 + ε ^ 2)) ∧
      1 / 2 + (f - g) / (4 * √(((f - g) / 2) ^ 2 + ε ^ 2)) ≤ 1 := by
  have hs : 0 < √(((f - g) / 2) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (smax_radicand_pos h)
  have hab : |(f - g) / 2| ≤ √(((f - g) / 2) ^ 2 + ε ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])
  obtain ⟨h1, h2⟩ := abs_le.1 hab
  generalize √(((f - g) / 2) ^ 2 + ε ^ 2) = s at hs h1 h2 ⊢
  have e1 : 1 / 2 + (f - g) / (4 * s) = (2 * s + (f - g)) / (4 * s) := by
    field_simp; ring
  have e2 : 1 - (1 / 2 + (f - g) / (4 * s)) = (2 * s - (f - g)) / (4 * s) := by
    field_simp; ring
  constructor
  · rw [e1]; exact div_nonneg (by linarith) (by positivity)
  · rw [← sub_nonneg, e2]; exact div_nonneg (by linarith) (by positivity)

/-- The weight of `ε'` in `hasDerivAt_smax` has size at most `1`. -/
theorem smax_weight_eps (ε f g : ℝ) (h : f ≠ g ∨ ε ≠ 0) :
    |ε / √(((f - g) / 2) ^ 2 + ε ^ 2)| ≤ 1 := by
  have hs : 0 < √(((f - g) / 2) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (smax_radicand_pos h)
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((f - g) / 2)])

/-- The radius `(1 - t) R + t ρ` at time `t`. -/
def radF (ρ t : ℝ) : ℝ := (1 - t) * R + t * ρ

/-- The radius is strictly antitone in `t` when `ρ(t)` is antitone and below `R`. -/
theorem radF_strictAntiOn {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Icc 0 1))
    (hlt : ∀ t ∈ Icc (0 : ℝ) 1, ρ t < R) : StrictAntiOn (fun t => radF (ρ t) t) (Icc 0 1) := by
  intro t ht t' ht' htt'
  have h1 := hanti ht ht' htt'.le
  have h2 := hlt t' ht'
  simp only [radF]
  nlinarith [ht.1]

/-- The radius sweeps `[ρ 1, R]` exactly. -/
theorem radF_image {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Icc 0 1))
    (hlt : ∀ t ∈ Icc (0 : ℝ) 1, ρ t < R) (hc : ContinuousOn ρ (Icc 0 1)) :
    (fun t => radF (ρ t) t) '' Icc 0 1 = Icc (ρ 1) R := by
  have hmono := radF_strictAntiOn hanti hlt
  have e0 : radF (ρ 0) 0 = R := by simp only [radF]; ring
  have e1 : radF (ρ 1) 1 = ρ 1 := by simp only [radF]; ring
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← e1]; exact hmono.antitoneOn ht h1 ht.2
    · rw [← e0]; exact hmono.antitoneOn h0 ht ht.1
  · have hF : ContinuousOn (fun t => radF (ρ t) t) (Icc 0 1) := by
      simp only [radF]; fun_prop
    have := intermediate_value_Icc' zero_le_one hF
    rwa [e0, e1] at this

/-- Numerics: `cos 1 ∈ [1/2 - 5/96, 5/9]`. -/
theorem cos_one_mem : 1 / 2 - 5 / 96 ≤ Real.cos 1 ∧ Real.cos 1 ≤ 5 / 9 := by
  have h := Real.cos_bound (x := 1) (by norm_num)
  rw [abs_le] at h
  norm_num at h
  exact ⟨by linarith [h.1], Real.cos_one_le⟩

/-- The radial function of `K` is at most `a + 1`. -/
theorem ρK_le (φ : ℝ) : ρK φ ≤ a + 1 := by
  have hs1 := sin_one_pos
  have hc1 := cos_one_mem
  have hsc := Real.sin_sq_add_cos_sq φ
  have hsc1 := Real.sin_sq_add_cos_sq 1
  have ha : a = 6 / 5 := rfl
  unfold ρK
  refine max_le ?_ ?_
  · split_ifs with h
    · have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      have hq : √(1 - a ^ 2 * Real.sin φ ^ 2) ≤ 1 :=
        Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (Real.sin φ)])
      nlinarith
    · rw [ha]; norm_num
  · split_ifs with h
    · obtain ⟨hne, hle⟩ := h
      have hpos : 0 < |Real.sin φ| := abs_pos.2 hne
      rw [div_le_iff₀ hpos]
      have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by rw [sq_abs, sq_abs]; linarith
      have hA : 0 ≤ a - Real.cos 1 := by rw [ha]; linarith
      have hsq : (Real.sin 1 * |Real.cos φ|) ^ 2 ≤ ((a - Real.cos 1) * |Real.sin φ|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      rw [ha] at hsq ⊢
      nlinarith [abs_nonneg (Real.sin φ)]
    · rw [ha]; norm_num

/-- The radial function of `K` is below the outer radius. -/
theorem ρK_lt_R (φ : ℝ) : ρK φ < R := by
  have := ρK_le φ
  have ha : a = 6 / 5 := rfl
  have hR : R = 5 := rfl
  linarith

/-- The radial function of `K` is positive: `0` lies inside `K`. -/
theorem ρK_pos (φ : ℝ) : 0 < ρK φ := by
  have hs1 := sin_one_pos
  have hc1 := cos_one_mem
  have hsc := Real.sin_sq_add_cos_sq φ
  have hsc1 := Real.sin_sq_add_cos_sq 1
  have ha : a = 6 / 5 := rfl
  unfold ρK
  by_cases h : a ^ 2 * Real.sin φ ^ 2 ≤ 1
  · refine lt_max_of_lt_left ?_
    rw [if_pos h]
    have hq := Real.sqrt_nonneg (1 - a ^ 2 * Real.sin φ ^ 2)
    rcases (abs_nonneg (Real.cos φ)).lt_or_eq with hc | hc
    · rw [ha] at hq ⊢; nlinarith
    · have h0 : Real.cos φ = 0 := abs_eq_zero.1 hc.symm
      rw [h0] at hsc
      rw [ha] at h; nlinarith
  · refine lt_max_of_lt_right ?_
    have hne : Real.sin φ ≠ 0 := by
      rintro h0; rw [h0] at h; norm_num at h
    have hle : Real.sin 1 * |Real.cos φ| ≤ (a - Real.cos 1) * |Real.sin φ| := by
      push Not at h
      have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by rw [sq_abs, sq_abs]; linarith
      have hs2 : |Real.sin φ| ^ 2 = Real.sin φ ^ 2 := sq_abs _
      rw [ha] at h ⊢
      have hA : 0 ≤ 6 / 5 - Real.cos 1 := by linarith
      have hsq : (Real.sin 1 * |Real.cos φ|) ^ 2 ≤ ((6 / 5 - Real.cos 1) * |Real.sin φ|) ^ 2 := by
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    rw [if_pos ⟨hne, hle⟩]
    exact div_pos hs1 (abs_pos.2 hne)

/-- The far root `a c + √(1 - a² s²)` of the hole along the direction `(c, s)`. -/
def holeRoot (c s : ℝ) : ℝ := a * c + √(1 - a ^ 2 * s ^ 2)

/-- The distance `sin 1 / s` to the band's edge along the direction `(c, s)`. -/
def bandDist (s : ℝ) : ℝ := Real.sin 1 / s

/-- The key identity `(b - a c)² - (1 - a² s²) = (b c - a)² - cos² 1` for
`b = sin 1 / s` on the unit circle. -/
theorem bandDist_identity {c s : ℝ} (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    (bandDist s - a * c) ^ 2 - (1 - a ^ 2 * s ^ 2) =
      (bandDist s * c - a) ^ 2 - Real.cos 1 ^ 2 := by
  have hb : bandDist s * s = Real.sin 1 := by
    simp only [bandDist]; field_simp
  have h1 := Real.sin_sq_add_cos_sq 1
  linear_combination (bandDist s * s + Real.sin 1) * hb + h1 + (a ^ 2 - bandDist s ^ 2) * hcs

/-- `bandDist s * c = c sin 1 / s`, the abscissa `X`. -/
theorem bandDist_mul {c s : ℝ} : bandDist s * c = Real.sin 1 * c / s := by
  simp only [bandDist]; ring

/-- In the corner window the ray meets the hole: `a² s² < 1`. -/
theorem window_hole {c s : ℝ} (_hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hw : (a - Real.cos 1 - 1 / 40) * s ≤ Real.sin 1 * c) : a ^ 2 * s ^ 2 < 1 := by
  obtain ⟨hcl, hcu⟩ := cos_one_mem
  have h1 := Real.sin_sq_add_cos_sq 1
  have ha : a = 6 / 5 := rfl
  have hA : 0 ≤ a - Real.cos 1 - 1 / 40 := by rw [ha]; linarith
  have hsq : ((a - Real.cos 1 - 1 / 40) * s) ^ 2 ≤ (Real.sin 1 * c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hw 2
  have hK : (a ^ 2 - 1) * Real.sin 1 ^ 2 < (a - Real.cos 1 - 1 / 40) ^ 2 := by
    rw [ha]; nlinarith [mul_pos (show (0 : ℝ) < 7 / 10 - Real.cos 1 by linarith)
      (show (0 : ℝ) < 9 / 10 - Real.cos 1 by linarith)]
  have hS : 0 < Real.sin 1 := sin_one_pos
  have hsK : s ^ 2 * ((a - Real.cos 1 - 1 / 40) ^ 2 + Real.sin 1 ^ 2) ≤ Real.sin 1 ^ 2 := by
    nlinarith
  have hKp : 0 < (a - Real.cos 1 - 1 / 40) ^ 2 + Real.sin 1 ^ 2 := by positivity
  have : a ^ 2 * s ^ 2 * ((a - Real.cos 1 - 1 / 40) ^ 2 + Real.sin 1 ^ 2) <
      1 * ((a - Real.cos 1 - 1 / 40) ^ 2 + Real.sin 1 ^ 2) := by
    have ha2 : 0 < a ^ 2 := by rw [ha]; norm_num
    nlinarith
  exact lt_of_mul_lt_mul_right this hKp.le

/-- On the hole's side of the corner (`X > a - cos 1`), the band's edge comes first. -/
theorem window_band_lt {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hw1 : Real.sin 1 * c ≤ (a - Real.cos 1 + 1 / 40) * s)
    (hw2 : (a - Real.cos 1 - 1 / 40) * s ≤ Real.sin 1 * c)
    (hX : (a - Real.cos 1) * s < Real.sin 1 * c) : bandDist s < holeRoot c s := by
  obtain ⟨hcl, hcu⟩ := cos_one_mem
  have hD := window_hole hc hs hcs hw2
  have hid := bandDist_identity hs hcs
  have hX1 : a - Real.cos 1 < bandDist s * c := by
    rw [bandDist_mul, lt_div_iff₀ hs]; linarith
  have hX2 : bandDist s * c ≤ a - Real.cos 1 + 1 / 40 := by
    rw [bandDist_mul, div_le_iff₀ hs]; linarith
  have hneg : (bandDist s * c - a) ^ 2 - Real.cos 1 ^ 2 < 0 := by
    nlinarith
  have hsq : 0 < √(1 - a ^ 2 * s ^ 2) := Real.sqrt_pos.2 (by linarith)
  simp only [holeRoot]
  rcases le_or_gt (bandDist s - a * c) 0 with h | h
  · linarith
  · have : bandDist s - a * c < √(1 - a ^ 2 * s ^ 2) := (Real.lt_sqrt h.le).2 (by linarith)
    linarith

/-- On the band's side of the corner (`X < a - cos 1`), the hole's far root comes first. -/
theorem window_hole_lt {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hw2 : (a - Real.cos 1 - 1 / 40) * s ≤ Real.sin 1 * c)
    (hX : Real.sin 1 * c < (a - Real.cos 1) * s) : holeRoot c s < bandDist s := by
  obtain ⟨hcl, hcu⟩ := cos_one_mem
  have hD := window_hole hc hs hcs hw2
  have hid := bandDist_identity hs hcs
  have h1 := Real.sin_sq_add_cos_sq 1
  have hS := sin_one_pos
  have ha : a = 6 / 5 := rfl
  have hX1 : bandDist s * c < a - Real.cos 1 := by
    rw [bandDist_mul, div_lt_iff₀ hs]; linarith
  have hX0 : 0 ≤ bandDist s * c := by rw [bandDist_mul]; positivity
  have hpos : 0 < (bandDist s * c - a) ^ 2 - Real.cos 1 ^ 2 := by
    nlinarith
  have hS6 : 3 / 5 < Real.sin 1 := by nlinarith
  have hb : a * c < bandDist s := by
    simp only [bandDist]
    rw [lt_div_iff₀ hs]
    have : 2 * (c * s) ≤ 1 := by nlinarith [sq_nonneg (c - s)]
    rw [ha]; nlinarith
  simp only [holeRoot]
  have : √(1 - a ^ 2 * s ^ 2) < bandDist s - a * c :=
    (Real.sqrt_lt' (by linarith)).2 (by linarith)
  linarith

/-- In the corner window, `ρK` is the `max` of the hole's far root and the band's edge. -/
theorem ρK_eq_max {φ : ℝ} (hc : 0 < |Real.cos φ|) (hs : 0 < |Real.sin φ|)
    (hw1 : Real.sin 1 * |Real.cos φ| ≤ (a - Real.cos 1 + 1 / 40) * |Real.sin φ|)
    (hw2 : (a - Real.cos 1 - 1 / 40) * |Real.sin φ| ≤ Real.sin 1 * |Real.cos φ|) :
    ρK φ = max (holeRoot |Real.cos φ| |Real.sin φ|) (bandDist |Real.sin φ|) := by
  have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
  have hD := window_hole hc hs hcs hw2
  rw [sq_abs] at hD
  unfold ρK
  rw [if_pos hD.le]
  by_cases hX : Real.sin 1 * |Real.cos φ| ≤ (a - Real.cos 1) * |Real.sin φ|
  · rw [if_pos ⟨abs_pos.1 hs, hX⟩]; simp only [holeRoot, bandDist, sq_abs]
  · have hlt := window_band_lt hc hs hcs hw1 hw2 (lt_of_not_ge hX)
    have hb : 0 < bandDist |Real.sin φ| := div_pos sin_one_pos hs
    have h0 : 0 ≤ holeRoot |Real.cos φ| |Real.sin φ| := by linarith
    unfold holeRoot at h0
    rw [sq_abs] at h0
    rw [if_neg (fun h => hX h.2), max_eq_left h0, max_eq_left hlt.le]
    simp only [holeRoot, sq_abs]

/-- On the band's side of the corners (`X < a - cos 1`), the hole's far root comes first (no
window needed). -/
theorem holeRoot_lt_bandDist {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hX : Real.sin 1 * c < (a - Real.cos 1) * s) : holeRoot c s < bandDist s := by
  obtain ⟨hcl, hcu⟩ := cos_one_mem
  have hid := bandDist_identity hs hcs
  have h1 := Real.sin_sq_add_cos_sq 1
  have hS := sin_one_pos
  have ha : a = 6 / 5 := rfl
  have hX1 : bandDist s * c < a - Real.cos 1 := by
    rw [bandDist_mul, div_lt_iff₀ hs]; linarith
  have hX0 : 0 ≤ bandDist s * c := by rw [bandDist_mul]; positivity
  have hpos : 0 < (bandDist s * c - a) ^ 2 - Real.cos 1 ^ 2 := by
    nlinarith
  have hS6 : 3 / 5 < Real.sin 1 := by nlinarith
  have hb : a * c < bandDist s := by
    simp only [bandDist]
    rw [lt_div_iff₀ hs]
    have : 2 * (c * s) ≤ 1 := by nlinarith [sq_nonneg (c - s)]
    rw [ha]; nlinarith
  simp only [holeRoot]
  have : √(1 - a ^ 2 * s ^ 2) < bandDist s - a * c :=
    (Real.sqrt_lt' (by linarith)).2 (by linarith)
  linarith

/-- On the holes' side of the corners (`X > a - cos 1`), `ρK` is the hole's far root. -/
theorem ρK_eq_holeRoot_of {φ : ℝ}
    (h : (a - Real.cos 1) * |Real.sin φ| < Real.sin 1 * |Real.cos φ|) :
    ρK φ = holeRoot |Real.cos φ| |Real.sin φ| := by
  obtain ⟨hcl, hcu⟩ := cos_one_mem
  have h1 := Real.sin_sq_add_cos_sq 1
  have hS := sin_one_pos
  have ha : a = 6 / 5 := rfl
  have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
  have hA : 0 ≤ a - Real.cos 1 := by rw [ha]; linarith
  have hsq : ((a - Real.cos 1) * |Real.sin φ|) ^ 2 ≤ (Real.sin 1 * |Real.cos φ|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h.le 2
  have hD : a ^ 2 * Real.sin φ ^ 2 ≤ 1 := by
    rw [← sq_abs (Real.sin φ)]
    have hK : (a ^ 2 - 1) * Real.sin 1 ^ 2 ≤ (a - Real.cos 1) ^ 2 := by
      rw [ha]; nlinarith
    have hsK : |Real.sin φ| ^ 2 * ((a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) ≤ Real.sin 1 ^ 2 := by
      nlinarith
    have hKp : 0 < (a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2 := by positivity
    have ha2 : 0 < a ^ 2 := by rw [ha]; norm_num
    have : a ^ 2 * |Real.sin φ| ^ 2 * ((a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) ≤
        1 * ((a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this hKp
  have h0 : 0 ≤ a * |Real.cos φ| + √(1 - a ^ 2 * Real.sin φ ^ 2) := by
    have := Real.sqrt_nonneg (1 - a ^ 2 * Real.sin φ ^ 2)
    have : 0 ≤ a := by rw [ha]; norm_num
    positivity
  unfold ρK
  rw [if_pos hD, if_neg (fun h' => absurd h'.2 (not_le.2 h)), max_eq_left h0]
  simp only [holeRoot, sq_abs]

/-- On the band's side of the corners (`X < a - cos 1`), `ρK` is the distance to the band's
edge. -/
theorem ρK_eq_bandDist_of {φ : ℝ}
    (h : Real.sin 1 * |Real.cos φ| < (a - Real.cos 1) * |Real.sin φ|) :
    ρK φ = bandDist |Real.sin φ| := by
  have hS := sin_one_pos
  have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
  have hs : 0 < |Real.sin φ| := by
    rcases (abs_nonneg (Real.sin φ)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h; nlinarith [abs_nonneg (Real.cos φ)]
  have hlt := holeRoot_lt_bandDist (abs_nonneg _) hs hcs h
  have hb : 0 < bandDist |Real.sin φ| := div_pos hS hs
  have hcond : Real.sin φ ≠ 0 ∧ Real.sin 1 * |Real.cos φ| ≤ (a - Real.cos 1) * |Real.sin φ| :=
    ⟨abs_pos.1 hs, h.le⟩
  unfold ρK
  rw [if_pos hcond]
  refine max_eq_right ?_
  split_ifs
  · unfold holeRoot at hlt; rw [sq_abs] at hlt; exact hlt.le
  · exact hb.le

/-- On the holes' side of the corners the ray crosses the hole transversally: `a² s² < 1`. -/
theorem hole_strict {φ : ℝ}
    (h : (a - Real.cos 1) * |Real.sin φ| < Real.sin 1 * |Real.cos φ|) :
    a ^ 2 * Real.sin φ ^ 2 < 1 := by
  obtain ⟨hcl, hcu⟩ := cos_one_mem
  have h1 := Real.sin_sq_add_cos_sq 1
  have hS := sin_one_pos
  have ha : a = 6 / 5 := rfl
  have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
  have hA : 0 ≤ a - Real.cos 1 := by rw [ha]; linarith
  have hsq : ((a - Real.cos 1) * |Real.sin φ|) ^ 2 ≤ (Real.sin 1 * |Real.cos φ|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h.le 2
  rw [← sq_abs (Real.sin φ)]
  have hK : (a ^ 2 - 1) * Real.sin 1 ^ 2 < (a - Real.cos 1) ^ 2 := by
    rw [ha]; nlinarith
  have hsK : |Real.sin φ| ^ 2 * ((a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) ≤ Real.sin 1 ^ 2 := by
    nlinarith
  have hKp : 0 < (a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2 := by positivity
  have ha2 : 0 < a ^ 2 := by rw [ha]; norm_num
  have : a ^ 2 * |Real.sin φ| ^ 2 * ((a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) <
      1 * ((a - Real.cos 1) ^ 2 + Real.sin 1 ^ 2) := by nlinarith
  exact lt_of_mul_lt_mul_right this hKp.le

/-- `ρK` is smooth at every direction other than the four corner directions
`sin 1 |cos φ| = (a - cos 1) |sin φ|`. -/
theorem contDiffAt_ρK {φ : ℝ}
    (h : Real.sin 1 * |Real.cos φ| ≠ (a - Real.cos 1) * |Real.sin φ|) :
    ContDiffAt ℝ ∞ ρK φ := by
  have hS := sin_one_pos
  have hA : 0 < a - Real.cos 1 := by
    have := cos_one_mem.2; have ha : a = 6 / 5 := rfl; rw [ha]; linarith
  rcases lt_or_gt_of_ne h with h | h
  · have hev : ∀ᶠ ψ in nhds φ, Real.sin 1 * |Real.cos ψ| < (a - Real.cos 1) * |Real.sin ψ| :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h
    have hs : Real.sin φ ≠ 0 := by
      intro h0; rw [h0, abs_zero, mul_zero] at h; nlinarith [abs_nonneg (Real.cos φ)]
    have hb : ContDiffAt ℝ ∞ (fun ψ => bandDist |Real.sin ψ|) φ := by
      simp only [bandDist]
      exact contDiffAt_const.div (ContDiffAt.abs Real.contDiff_sin.contDiffAt hs) (abs_ne_zero.2 hs)
    exact hb.congr_of_eventuallyEq (hev.mono fun ψ hψ => ρK_eq_bandDist_of hψ)
  · have hev : ∀ᶠ ψ in nhds φ, (a - Real.cos 1) * |Real.sin ψ| < Real.sin 1 * |Real.cos ψ| :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h
    have hc : Real.cos φ ≠ 0 := by
      intro h0; rw [h0, abs_zero, mul_zero] at h; nlinarith [abs_nonneg (Real.sin φ)]
    have hD := hole_strict h
    have hh : ContDiffAt ℝ ∞ (fun ψ => holeRoot |Real.cos ψ| |Real.sin ψ|) φ := by
      simp only [holeRoot, sq_abs]
      refine (contDiffAt_const.mul (ContDiffAt.abs Real.contDiff_cos.contDiffAt hc)).add ?_
      exact ContDiffAt.sqrt (by fun_prop) (by linarith)
    exact hh.congr_of_eventuallyEq (hev.mono fun ψ hψ => ρK_eq_holeRoot_of hψ)

/-- The corner window of the direction `φ`: `|cos φ|, |sin φ| > 0` and `|X - (a - cos 1)| ≤ 1/40`
for the abscissa `X = |cos φ| sin 1 / |sin φ|` (one window about each of the four corners). -/
def InWindow (φ : ℝ) : Prop :=
  0 < |Real.cos φ| ∧ 0 < |Real.sin φ| ∧
    Real.sin 1 * |Real.cos φ| ≤ (a - Real.cos 1 + 1 / 40) * |Real.sin φ| ∧
    (a - Real.cos 1 - 1 / 40) * |Real.sin φ| ≤ Real.sin 1 * |Real.cos φ|

/-- The offset `X - (a - cos 1)` of the direction `φ` from the corner. -/
def cornerOffset (φ : ℝ) : ℝ := Real.sin 1 * |Real.cos φ| / |Real.sin φ| - (a - Real.cos 1)

/-- The window's bump: `1` within `1/(80√2)` of the corner, `0` from `1/80` on (so `0` near the
window's ends `1/40`). -/
def windowBump (φ : ℝ) : ℝ := Real.smoothTransition (2 - 2 * (80 * cornerOffset φ) ^ 2)

open Classical in
/-- The smoothed radial profile: `smax_{(1-t)β}` of the two branches in the corner windows,
`ρK` elsewhere. -/
def ρS (φ t : ℝ) : ℝ :=
  if InWindow φ then
    smax ((1 - t) * windowBump φ) (holeRoot |Real.cos φ| |Real.sin φ|) (bandDist |Real.sin φ|)
  else ρK φ

/-- At `t = 1` the smoothed profile is `ρK`. -/
theorem ρS_one (φ : ℝ) : ρS φ 1 = ρK φ := by
  unfold ρS
  split_ifs with h
  · rw [sub_self, zero_mul, smax_zero]
    exact (ρK_eq_max h.1 h.2.1 h.2.2.1 h.2.2.2).symm
  · rfl

/-- The smoothed profile lies in `[ρK, ρK + 1]` for `t ∈ [0, 1]`. -/
theorem ρS_mem {φ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ρK φ ≤ ρS φ t ∧ ρS φ t ≤ ρK φ + 1 := by
  unfold ρS
  split_ifs with h
  · rw [ρK_eq_max h.1 h.2.1 h.2.2.1 h.2.2.2]
    refine ⟨le_smax _ _ _, (smax_le _ _ _).trans ?_⟩
    have hb0 := Real.smoothTransition.nonneg (2 - 2 * (80 * cornerOffset φ) ^ 2)
    have hb1 := Real.smoothTransition.le_one (2 - 2 * (80 * cornerOffset φ) ^ 2)
    have : |(1 - t) * windowBump φ| ≤ 1 := by
      rw [abs_le]; unfold windowBump
      constructor <;> nlinarith [ht.1, ht.2]
    linarith
  · exact ⟨le_rfl, by linarith⟩

/-- The smoothed profile is antitone in `t` on `[0, 1]`. -/
theorem ρS_antitoneOn (φ : ℝ) : AntitoneOn (ρS φ) (Icc 0 1) := by
  intro t ht t' ht' htt'
  unfold ρS
  split_ifs with h
  · refine smax_mono ?_ _ _
    have hb0 := Real.smoothTransition.nonneg (2 - 2 * (80 * cornerOffset φ) ^ 2)
    unfold windowBump
    rw [abs_of_nonneg (mul_nonneg (by linarith [ht'.2]) hb0),
      abs_of_nonneg (mul_nonneg (by linarith [ht.2]) hb0)]
    nlinarith
  · exact le_rfl

/-- The smoothed profile is continuous in `t`. -/
theorem ρS_continuous (φ : ℝ) : Continuous (ρS φ) := by
  unfold ρS
  split_ifs with h
  · unfold smax; fun_prop
  · exact continuous_const

/-- The smoothed profile is below the outer radius. -/
theorem ρS_lt_R {φ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ρS φ t < R := by
  have := (ρS_mem (φ := φ) ht).2
  have := ρK_le φ
  have ha : a = 6 / 5 := rfl
  have hR : R = 5 := rfl
  linarith

/-- The smoothed profile is positive. -/
theorem ρS_pos {φ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < ρS φ t :=
  (ρK_pos φ).trans_le (ρS_mem ht).1

/-- The smoothed profile is `2π`-periodic in the direction. -/
theorem ρS_periodic (φ t : ℝ) : ρS (φ + 2 * Real.pi) t = ρS φ t := by
  have hw : InWindow (φ + 2 * Real.pi) ↔ InWindow φ := by
    unfold InWindow; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have ho : cornerOffset (φ + 2 * Real.pi) = cornerOffset φ := by
    unfold cornerOffset; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hK : ρK (φ + 2 * Real.pi) = ρK φ := by
    unfold ρK; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  unfold ρS windowBump
  by_cases h : InWindow φ
  · rw [if_pos (hw.2 h), if_pos h, ho, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [if_neg (mt hw.1 h), if_neg h, hK]

/-- Inside the open corner window, `ρS` is jointly smooth in `(φ, t)` except at the corner
direction at `t = 1`. -/
theorem contDiffAt_ρS_of_window {φ t : ℝ} (hc : Real.cos φ ≠ 0) (hs : Real.sin φ ≠ 0)
    (hw1 : Real.sin 1 * |Real.cos φ| < (a - Real.cos 1 + 1 / 40) * |Real.sin φ|)
    (hw2 : (a - Real.cos 1 - 1 / 40) * |Real.sin φ| < Real.sin 1 * |Real.cos φ|)
    (h : t < 1 ∨ Real.sin 1 * |Real.cos φ| ≠ (a - Real.cos 1) * |Real.sin φ|) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ρS p.1 p.2) (φ, t) := by
  have hc' : 0 < |Real.cos φ| := abs_pos.2 hc
  have hs' : 0 < |Real.sin φ| := abs_pos.2 hs
  have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
  have o1 : IsOpen {ψ : ℝ | 0 < |Real.cos ψ|} := isOpen_lt continuous_const (by fun_prop)
  have o2 : IsOpen {ψ : ℝ | 0 < |Real.sin ψ|} := isOpen_lt continuous_const (by fun_prop)
  have o3 : IsOpen {ψ : ℝ |
      Real.sin 1 * |Real.cos ψ| < (a - Real.cos 1 + 1 / 40) * |Real.sin ψ|} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have o4 : IsOpen {ψ : ℝ |
      (a - Real.cos 1 - 1 / 40) * |Real.sin ψ| < Real.sin 1 * |Real.cos ψ|} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hopen : IsOpen {ψ : ℝ | 0 < |Real.cos ψ| ∧ 0 < |Real.sin ψ| ∧
      Real.sin 1 * |Real.cos ψ| < (a - Real.cos 1 + 1 / 40) * |Real.sin ψ| ∧
      (a - Real.cos 1 - 1 / 40) * |Real.sin ψ| < Real.sin 1 * |Real.cos ψ|} :=
    o1.inter (o2.inter (o3.inter o4))
  have hev : ∀ᶠ p : ℝ × ℝ in nhds (φ, t), ρS p.1 p.2 =
      smax ((1 - p.2) * windowBump p.1) (holeRoot |Real.cos p.1| |Real.sin p.1|)
        (bandDist |Real.sin p.1|) := by
    have := (continuous_fst.tendsto (φ, t)).eventually (hopen.mem_nhds ⟨hc', hs', hw1, hw2⟩)
    refine this.mono fun p hp => ?_
    have hw : InWindow p.1 := ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
    simp only [ρS, if_pos hw]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hC : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => |Real.cos p.1|) (φ, t) :=
    ContDiffAt.abs (Real.contDiff_cos.contDiffAt.comp _ contDiffAt_fst) hc
  have hS : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => |Real.sin p.1|) (φ, t) :=
    ContDiffAt.abs (Real.contDiff_sin.contDiffAt.comp _ contDiffAt_fst) hs
  have hD := window_hole hc' hs' hcs hw2.le
  have hH : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => holeRoot |Real.cos p.1| |Real.sin p.1|) (φ, t) := by
    simp only [holeRoot]
    exact (contDiffAt_const.mul hC).add (ContDiffAt.sqrt (contDiffAt_const.sub
      (contDiffAt_const.mul (hS.pow 2))) (by linarith))
  have hB : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bandDist |Real.sin p.1|) (φ, t) := by
    simp only [bandDist]
    exact contDiffAt_const.div hS hs'.ne'
  have hE : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (1 - p.2) * windowBump p.1) (φ, t) := by
    simp only [windowBump, cornerOffset]
    refine (contDiffAt_const.sub contDiffAt_snd).mul ?_
    refine Real.smoothTransition.contDiff.contDiffAt.comp _ ?_
    have hO : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        Real.sin 1 * |Real.cos p.1| / |Real.sin p.1| - (a - Real.cos 1)) (φ, t) :=
      ((contDiffAt_const.mul hC).div hS hs'.ne').sub contDiffAt_const
    have hO2 := ((contDiffAt_const (c := (80 : ℝ))).mul hO).pow 2
    exact contDiffAt_const.sub (contDiffAt_const.mul hO2)
  have hne : holeRoot |Real.cos φ| |Real.sin φ| ≠ bandDist |Real.sin φ| ∨
      (1 - t) * windowBump φ ≠ 0 := by
    rcases lt_trichotomy (Real.sin 1 * |Real.cos φ|) ((a - Real.cos 1) * |Real.sin φ|) with
      hX | hX | hX
    · exact Or.inl (window_hole_lt hc' hs' hcs hw2.le hX).ne
    · right
      have ht : t < 1 := h.resolve_right (not_not.2 hX)
      have h0 : cornerOffset φ = 0 := by
        simp only [cornerOffset]
        rw [sub_eq_zero, div_eq_iff hs'.ne']
        exact hX
      have hb : windowBump φ = 1 := by
        simp only [windowBump, h0, mul_zero]
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      rw [hb, mul_one]
      linarith
    · exact Or.inl (window_band_lt hc' hs' hcs hw1.le hw2.le hX).ne'
  have hsm := (contDiffAt_smax hne).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ⊤)
  exact hsm.comp (φ, t) (hE.prodMk (hH.prodMk hB))

/-- Off the open corner window, `ρS = ρK` near `φ` (the bump vanishes from `1/80` on), and `ρS`
is jointly smooth there. -/
theorem contDiffAt_ρS_of_not_window {φ t : ℝ}
    (hφ : ¬ (Real.cos φ ≠ 0 ∧ Real.sin φ ≠ 0 ∧
      Real.sin 1 * |Real.cos φ| < (a - Real.cos 1 + 1 / 40) * |Real.sin φ| ∧
      (a - Real.cos 1 - 1 / 40) * |Real.sin φ| < Real.sin 1 * |Real.cos φ|)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ρS p.1 p.2) (φ, t) := by
  have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
  have hS := sin_one_pos
  have hA : 0 < a - Real.cos 1 - 1 / 40 := by
    have := cos_one_mem.2; have ha : a = 6 / 5 := rfl; rw [ha]; linarith
  have hd : (|Real.sin φ| / 40) ^ 2 ≤
      (Real.sin 1 * |Real.cos φ| - (a - Real.cos 1) * |Real.sin φ|) ^ 2 := by
    by_cases hc : Real.cos φ = 0
    · rw [hc, abs_zero] at hcs ⊢
      have : |Real.sin φ| ^ 2 = 1 := by linarith
      have e : (Real.sin 1 * 0 - (a - Real.cos 1) * |Real.sin φ|) ^ 2 =
          (a - Real.cos 1) ^ 2 * |Real.sin φ| ^ 2 := by ring
      rw [e, div_pow, this]
      nlinarith
    by_cases hs : Real.sin φ = 0
    · rw [hs, abs_zero, zero_div, zero_pow two_ne_zero]; positivity
    have hs' := abs_nonneg (Real.sin φ)
    rcases not_and_or.1 (fun h => hφ ⟨hc, hs, h⟩) with h | h
    · have h' := le_of_not_gt h
      have : |Real.sin φ| / 40 ≤ Real.sin 1 * |Real.cos φ| - (a - Real.cos 1) * |Real.sin φ| := by
        linarith
      exact pow_le_pow_left₀ (by positivity) this 2
    · have h' := le_of_not_gt h
      have : |Real.sin φ| / 40 ≤ (a - Real.cos 1) * |Real.sin φ| - Real.sin 1 * |Real.cos φ| := by
        linarith
      have := pow_le_pow_left₀ (by positivity) this 2
      nlinarith
  have hd' : (|Real.sin φ| / 80) ^ 2 <
      (Real.sin 1 * |Real.cos φ| - (a - Real.cos 1) * |Real.sin φ|) ^ 2 := by
    by_cases hs : Real.sin φ = 0
    · rw [hs, abs_zero] at hcs ⊢
      have : |Real.cos φ| ^ 2 = 1 := by linarith
      rw [zero_div, zero_pow two_ne_zero, mul_zero, sub_zero, mul_pow, this, mul_one]
      positivity
    · have := abs_pos.2 hs
      nlinarith
  have hev : ∀ᶠ ψ in nhds φ, (|Real.sin ψ| / 80) ^ 2 <
      (Real.sin 1 * |Real.cos ψ| - (a - Real.cos 1) * |Real.sin ψ|) ^ 2 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hd'
  have heq : ∀ᶠ p : ℝ × ℝ in nhds (φ, t), ρS p.1 p.2 = ρK p.1 := by
    refine ((continuous_fst.tendsto (φ, t)).eventually hev).mono fun p hp => ?_
    unfold ρS
    split_ifs with hw
    · have hs' : 0 < |Real.sin p.1| := hw.2.1
      have hb : windowBump p.1 = 0 := by
        unfold windowBump
        refine Real.smoothTransition.zero_of_nonpos ?_
        have ho : cornerOffset p.1 * |Real.sin p.1| =
            Real.sin 1 * |Real.cos p.1| - (a - Real.cos 1) * |Real.sin p.1| := by
          simp only [cornerOffset]; field_simp
        rw [← ho, mul_pow] at hp
        have h2 : (1 / 80) ^ 2 < cornerOffset p.1 ^ 2 := by
          have hsq : 0 < |Real.sin p.1| ^ 2 := by positivity
          rw [div_pow] at hp
          nlinarith
        nlinarith
      rw [hb, mul_zero, smax_zero]
      exact (ρK_eq_max hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).symm
    · rfl
  have hnc : Real.sin 1 * |Real.cos φ| ≠ (a - Real.cos 1) * |Real.sin φ| := by
    intro h
    rw [h, sub_self] at hd'
    nlinarith [sq_nonneg (|Real.sin φ| / 80)]
  have hK : ContDiffAt ℝ ∞ (ρK ∘ Prod.fst) (φ, t) :=
    (contDiffAt_ρK hnc).comp (φ, t) contDiffAt_fst
  exact hK.congr_of_eventuallyEq heq

/-- The smoothed profile is jointly smooth in `(φ, t)` except at the four corner directions at
`t = 1`. -/
theorem contDiffAt_ρS {φ t : ℝ}
    (h : t < 1 ∨ Real.sin 1 * |Real.cos φ| ≠ (a - Real.cos 1) * |Real.sin φ|) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ρS p.1 p.2) (φ, t) := by
  by_cases hφ : Real.cos φ ≠ 0 ∧ Real.sin φ ≠ 0 ∧
      Real.sin 1 * |Real.cos φ| < (a - Real.cos 1 + 1 / 40) * |Real.sin φ| ∧
      (a - Real.cos 1 - 1 / 40) * |Real.sin φ| < Real.sin 1 * |Real.cos φ|
  · exact contDiffAt_ρS_of_window hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2 h
  · exact contDiffAt_ρS_of_not_window hφ

/-- The radius strictly decreases in `t`: `∂t radF = -R + ρ + t ρ' < 0` when `ρ' ≤ 0`,
`t ≥ 0` and `ρ < R`. -/
theorem hasDerivAt_radF {ρ : ℝ → ℝ} {ρ' t : ℝ} (h : HasDerivAt ρ ρ' t) (hρ' : ρ' ≤ 0)
    (ht : 0 ≤ t) (hlt : ρ t < R) :
    HasDerivAt (fun s => radF (ρ s) s) (-R + ρ t + t * ρ') t ∧ -R + ρ t + t * ρ' < 0 := by
  refine ⟨?_, by nlinarith⟩
  have h1 := (((hasDerivAt_id t).const_sub 1).mul_const R).add ((hasDerivAt_id t).mul h)
  simp only [id] at h1
  exact h1.congr_deriv (by ring)

/-- The smoothed profile has a `t`-derivative `≤ 0` at every `t ≤ 1`, off the corners at
`t = 1`. -/
theorem exists_hasDerivAt_ρS {φ t : ℝ} (ht : t ≤ 1)
    (h : t < 1 ∨ Real.sin 1 * |Real.cos φ| ≠ (a - Real.cos 1) * |Real.sin φ|) :
    ∃ ρ', HasDerivAt (ρS φ) ρ' t ∧ ρ' ≤ 0 := by
  by_cases hw : InWindow φ
  · have hcs : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
      rw [sq_abs, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
    have hb0 := Real.smoothTransition.nonneg (2 - 2 * (80 * cornerOffset φ) ^ 2)
    have hne : holeRoot |Real.cos φ| |Real.sin φ| ≠ bandDist |Real.sin φ| ∨
        (1 - t) * windowBump φ ≠ 0 := by
      rcases lt_trichotomy (Real.sin 1 * |Real.cos φ|) ((a - Real.cos 1) * |Real.sin φ|) with
        hX | hX | hX
      · exact Or.inl (window_hole_lt hw.1 hw.2.1 hcs hw.2.2.2 hX).ne
      · right
        have ht1 : t < 1 := h.resolve_right (not_not.2 hX)
        have h0 : cornerOffset φ = 0 := by
          simp only [cornerOffset]
          rw [sub_eq_zero, div_eq_iff hw.2.1.ne']
          exact hX
        have hb : windowBump φ = 1 := by
          simp only [windowBump, h0, mul_zero]
          exact Real.smoothTransition.one_of_one_le (by norm_num)
        rw [hb, mul_one]
        linarith
      · exact Or.inl (window_band_lt hw.1 hw.2.1 hcs hw.2.2.1 hw.2.2.2 hX).ne'
    have hε : HasDerivAt (fun s => (1 - s) * windowBump φ) (-windowBump φ) t :=
      (((hasDerivAt_id t).const_sub 1).mul_const (windowBump φ)).congr_deriv (by ring)
    have hd := hasDerivAt_smax hε (hasDerivAt_const t (holeRoot |Real.cos φ| |Real.sin φ|))
      (hasDerivAt_const t (bandDist |Real.sin φ|)) hne
    refine ⟨_, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_), ?_⟩
    · simp only [ρS, if_pos hw]
    · have hs : 0 < √(((holeRoot |Real.cos φ| |Real.sin φ| - bandDist |Real.sin φ|) / 2) ^ 2 +
          ((1 - t) * windowBump φ) ^ 2) := Real.sqrt_pos.2 (smax_radicand_pos hne)
      have hw0 : 0 ≤ windowBump φ := hb0
      have hμ : 0 ≤ (1 - t) * windowBump φ / √(((holeRoot |Real.cos φ| |Real.sin φ| -
          bandDist |Real.sin φ|) / 2) ^ 2 + ((1 - t) * windowBump φ) ^ 2) :=
        div_nonneg (mul_nonneg (by linarith) hw0) hs.le
      nlinarith
  · refine ⟨0, ?_, le_rfl⟩
    refine (hasDerivAt_const t (ρK φ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [ρS, if_neg hw]

end PantsTrace

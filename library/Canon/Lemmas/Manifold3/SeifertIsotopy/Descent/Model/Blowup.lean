/-
The plane with slits collapsed to the spots of a frame.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Blowing up the spots

The plane with the slits `{k/2} × [n + 1/4, n + 3/4]` is carried onto the plane, each slit to the
spot `(k/2, n)`, by a map that keeps the first coordinate and is monotone on vertical lines. Off
the slits it has a continuous inverse, and towards a spot the inverse tends to a point of the
slit that depends on the direction alone, in an injective way on either side.

## Main definitions

* `Manifold3.SeifertIsotopy.Blowup.collapse`, `Manifold3.SeifertIsotopy.Blowup.liftPoint`
* `Manifold3.SeifertIsotopy.Blowup.slits`, `Manifold3.SeifertIsotopy.Blowup.bankHeight`

## Main results

* `Manifold3.SeifertIsotopy.Blowup.continuousAt_liftPoint`
* `Manifold3.SeifertIsotopy.Blowup.tendsto_liftPoint_bank`
-/

open Set Function Filter Topology Real

noncomputable section

namespace Manifold3.SeifertIsotopy.Blowup

/-- The nearest point of `[-1/4, 1/4]`. -/
def clamp (v : ℝ) : ℝ :=
  max (-(1 / 4)) (min (1 / 4) v)

/-- On `[-1/2, 1/2]`: a map that squeezes `[-1/4, 1/4]` to nothing as `d` goes to zero. -/
def stretch (d v : ℝ) : ℝ :=
  d * clamp v / ((1 / 4 - |clamp v|) + √d) + 4 * (1 / 2 - √d / 4) * (v - clamp v)

theorem clamp_mem (v : ℝ) : -(1 / 4) ≤ clamp v ∧ clamp v ≤ 1 / 4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_of_mem {v : ℝ} (h : |v| ≤ 1 / 4) : clamp v = v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clamp, min_eq_right h2, max_eq_right h1]

theorem monotone_clamp : Monotone clamp :=
  monotone_const.max (monotone_const.min monotone_id)

theorem monotone_sub_clamp : Monotone fun v : ℝ => v - clamp v := fun v w h => by
  simp only [clamp, max_def, min_def]
  split_ifs <;> linarith

theorem sqrt_mem {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) : √d ∈ Icc (0 : ℝ) 1 :=
  ⟨sqrt_nonneg _, sqrt_le_one.2 hd.2⟩

theorem stretch_first_mono {d m n : ℝ} (hd : 0 < d) (hm : -(1 / 4) ≤ m) (hn : n ≤ 1 / 4)
    (h : m < n) :
    d * m / ((1 / 4 - |m|) + √d) < d * n / ((1 / 4 - |n|) + √d) := by
  have hs := sqrt_pos.2 hd
  have pos : ∀ x, -(1 / 4) ≤ x → x ≤ 1 / 4 → 0 < (1 / 4 - |x|) + √d := fun x h1 h2 => by
    have : |x| ≤ 1 / 4 := abs_le.2 ⟨h1, h2⟩
    linarith
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ hd
  rw [div_lt_div_iff₀ (pos m hm (by linarith)) (pos n (by linarith) hn)]
  rcases le_total 0 m with h1 | h1 <;> rcases le_total 0 n with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
  · linarith
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]; nlinarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; nlinarith

theorem stretch_mono {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) {v w : ℝ} (h : v ≤ w) :
    stretch d v ≤ stretch d w := by
  obtain ⟨-, hs⟩ := sqrt_mem hd
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (monotone_sub_clamp h) (by linarith))
  rcases hd.1.eq_or_lt with h0 | h0
  · simp [← h0]
  rcases (monotone_clamp h).eq_or_lt with he | hlt
  · rw [he]
  · exact (stretch_first_mono h0 (clamp_mem v).1 (clamp_mem w).2 hlt).le

theorem stretch_strictMono {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (h0 : 0 < d) {v w : ℝ} (h : v < w) :
    stretch d v < stretch d w := by
  obtain ⟨-, hs⟩ := sqrt_mem hd
  rcases (monotone_clamp h.le).eq_or_lt with he | hlt
  · rw [stretch, stretch, he]
    nlinarith
  · exact add_lt_add_of_lt_of_le (stretch_first_mono h0 (clamp_mem v).1 (clamp_mem w).2 hlt)
      (mul_le_mul_of_nonneg_left (monotone_sub_clamp h.le) (by linarith))

theorem stretch_neg (d v : ℝ) : stretch d (-v) = -stretch d v := by
  have hc : clamp (-v) = -clamp v := by
    simp only [clamp, max_def, min_def]
    split_ifs <;> linarith
  rw [stretch, stretch, hc, abs_neg]
  ring

theorem stretch_half (d : ℝ) : stretch d (1 / 2) = 1 / 2 := by
  have hc : clamp (1 / 2) = 1 / 4 := by norm_num [clamp]
  rw [stretch, hc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), sub_self, zero_add,
    mul_comm d, mul_div_assoc, div_sqrt]
  ring

theorem stretch_mem {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    stretch d v ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have h1 := stretch_mono hd hv.1
  have h2 := stretch_mono hd hv.2
  rw [stretch_neg, stretch_half d] at h1
  rw [stretch_half d] at h2
  exact ⟨h1, h2⟩

theorem stretch_zero_left (v : ℝ) : stretch 0 v = 2 * (v - clamp v) := by
  rw [stretch, sqrt_zero]
  ring

/-- Away from the zero of the parameter the first term is continuous, and near it small. -/
theorem continuousOn_stretch :
    ContinuousOn (fun q : ℝ × ℝ => stretch q.1 q.2) (Ici 0 ×ˢ univ) := by
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  refine ContinuousOn.add ?_ (Continuous.continuousOn ((continuous_const.mul
    (continuous_const.sub ((continuous_sqrt.comp continuous_fst).div_const _))).mul
    (continuous_snd.sub (hclamp.comp continuous_snd))))
  intro q hq
  have hd : (0 : ℝ) ≤ q.1 := hq.1
  rcases hd.eq_or_lt with h0 | h0
  · have hval : q.1 * clamp q.2 / (1 / 4 - |clamp q.2| + √q.1) = 0 := by simp [← h0]
    rw [ContinuousWithinAt, hval]
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ => √p.1) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp0 : (0 : ℝ) ≤ p.1 := hp.1
      have hc : |clamp p.2| ≤ 1 / 4 := abs_le.2 (clamp_mem _)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hp0,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 - |clamp p.2| + √p.1 by
          linarith [sqrt_nonneg p.1])]
      rcases hp0.eq_or_lt with h | h
      · simp [← h]
      · calc p.1 * |clamp p.2| / (1 / 4 - |clamp p.2| + √p.1) ≤ p.1 / √p.1 := by
              refine div_le_div₀ hp0 ?_ (sqrt_pos.2 h) (by linarith)
              exact mul_le_of_le_one_right hp0 (by linarith)
          _ = √p.1 := div_sqrt
    · have : Continuous fun p : ℝ × ℝ => √p.1 := continuous_sqrt.comp continuous_fst
      simpa [← h0] using (this.tendsto q).mono_left nhdsWithin_le_nhds
  · refine ((continuous_fst.mul (hclamp.comp continuous_snd)).continuousAt.div
      ((continuous_const.sub (hclamp.comp continuous_snd).abs).add
        (continuous_sqrt.comp continuous_fst)).continuousAt ?_).continuousWithinAt
    have hc : |clamp q.2| ≤ 1 / 4 := abs_le.2 (clamp_mem _)
    have := sqrt_pos.2 h0
    show (1 / 4 - |clamp q.2|) + √q.1 ≠ 0
    linarith

/-- The squeeze at the horizontal position `x`: zero exactly on the lines `x = k/2`. -/
def width (x : ℝ) : ℝ :=
  |sin (2 * π * x)|

theorem width_mem (x : ℝ) : width x ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_sin_le_one _⟩

theorem continuous_width : Continuous width := by
  unfold width
  fun_prop

theorem width_eq_zero_iff (x : ℝ) : width x = 0 ↔ ∃ k : ℤ, x = k / 2 := by
  rw [width, abs_eq_zero, sin_eq_zero_iff]
  refine ⟨fun ⟨k, hk⟩ => ⟨k, ?_⟩, fun ⟨k, hk⟩ => ⟨k, by rw [hk]; ring⟩⟩
  have := pi_ne_zero
  field_simp
  nlinarith [pi_pos]

theorem width_add_half (x : ℝ) (k : ℤ) : width (x + k / 2) = width x := by
  rw [width, width, show 2 * π * (x + k / 2) = 2 * π * x + k * π by ring, sin_add_int_mul_pi]
  simp [abs_mul, abs_zpow]

/-- The height in the plane of the point `(x, ψ)`. -/
def collapse (x ψ : ℝ) : ℝ :=
  ⌊ψ⌋ + stretch (width x) (Int.fract ψ - 1 / 2)

theorem fract_sub_half_mem (ψ : ℝ) :
    -(1 / 2) ≤ Int.fract ψ - 1 / 2 ∧ Int.fract ψ - 1 / 2 < 1 / 2 :=
  ⟨by linarith [Int.fract_nonneg ψ], by linarith [Int.fract_lt_one ψ]⟩

theorem collapse_add_int (x ψ : ℝ) (n : ℤ) : collapse x (ψ + n) = collapse x ψ + n := by
  rw [collapse, collapse, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

theorem collapse_of_mem (x : ℝ) (n : ℤ) {v : ℝ} (h1 : -(1 / 2) ≤ v) (h2 : v < 1 / 2) :
    collapse x (n + 1 / 2 + v) = n + stretch (width x) v := by
  have hf : ⌊(n : ℝ) + 1 / 2 + v⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [collapse, Int.fract, hf]
  congr 2
  ring

theorem collapse_add_half (x ψ : ℝ) (k : ℤ) : collapse (x + k / 2) ψ = collapse x ψ := by
  rw [collapse, collapse, width_add_half]

theorem continuous_collapse : Continuous fun q : ℝ × ℝ => collapse q.1 q.2 := by
  have h : ContinuousOn (uncurry fun (q : ℝ × ℝ) (u : ℝ) => stretch (width q.1) (u - 1 / 2) - u)
      (univ ×ˢ Icc 0 1) := by
    refine ContinuousOn.sub ?_ continuousOn_snd
    exact continuousOn_stretch.comp (((continuous_width.comp continuous_fst).comp
      continuous_fst).prodMk (continuous_snd.sub continuous_const)).continuousOn
      fun q _ => ⟨(width_mem _).1, mem_univ _⟩
  have hc := h.comp_fract (s := fun q : ℝ × ℝ => q.2) continuous_snd fun q => by
    have := stretch_half (width q.1)
    norm_num [stretch_neg] at this ⊢
    linarith
  convert continuous_snd.add hc using 1
  funext q
  show collapse q.1 q.2 = q.2 + (stretch _ _ - _)
  rw [collapse, Int.fract]
  ring

theorem collapse_mono (x : ℝ) {ψ ψ' : ℝ} (h : ψ ≤ ψ') : collapse x ψ ≤ collapse x ψ' := by
  obtain ⟨h1, h1'⟩ := fract_sub_half_mem ψ
  obtain ⟨h2, h2'⟩ := fract_sub_half_mem ψ'
  rcases (Int.floor_mono h).eq_or_lt with he | hlt
  · rw [collapse, collapse, he]
    refine (add_le_add_iff_left _).2 (stretch_mono (width_mem x) ?_)
    rw [Int.fract, Int.fract, he]
    linarith
  · have := (stretch_mem (width_mem x) ⟨h1, h1'.le⟩).2
    have := (stretch_mem (width_mem x) ⟨h2, h2'.le⟩).1
    have hc : (⌊ψ⌋ : ℝ) + 1 ≤ ⌊ψ'⌋ := by exact_mod_cast Int.add_one_le_iff.2 hlt
    rw [collapse, collapse]
    linarith

theorem collapse_strictMono {x : ℝ} (hx : 0 < width x) {ψ ψ' : ℝ} (h : ψ < ψ') :
    collapse x ψ < collapse x ψ' := by
  obtain ⟨h1, h1'⟩ := fract_sub_half_mem ψ
  obtain ⟨h2, h2'⟩ := fract_sub_half_mem ψ'
  rcases (Int.floor_mono h.le).eq_or_lt with he | hlt
  · rw [collapse, collapse, he]
    refine (add_lt_add_iff_left _).2 (stretch_strictMono (width_mem x) hx ?_)
    rw [Int.fract, Int.fract, he]
    linarith
  · have := stretch_strictMono (width_mem x) hx h1'
    rw [stretch_half (width x)] at this
    have := (stretch_mem (width_mem x) ⟨h2, h2'.le⟩).1
    have hc : (⌊ψ⌋ : ℝ) + 1 ≤ ⌊ψ'⌋ := by exact_mod_cast Int.add_one_le_iff.2 hlt
    rw [collapse, collapse]
    linarith

/-- The slits. -/
def slits : Set (ℝ × ℝ) :=
  {q | sin (2 * π * q.1) = 0 ∧ cos (2 * π * q.2) ≤ 0}

theorem cos_nonpos_iff (ψ : ℝ) : cos (2 * π * ψ) ≤ 0 ↔ |Int.fract ψ - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := fract_sub_half_mem ψ
  set v := Int.fract ψ - 1 / 2 with hv
  have hψ : cos (2 * π * ψ) = -cos (2 * π * v) := by
    rw [hv, Int.fract, show 2 * π * (ψ - ⌊ψ⌋ - 1 / 2) = 2 * π * ψ - π - ⌊ψ⌋ * (2 * π) by ring,
      cos_sub_int_mul_two_pi, cos_sub_pi, neg_neg]
  rw [hψ, neg_nonpos, ← cos_abs, abs_mul, abs_of_pos two_pi_pos]
  have ha : |v| ≤ 1 / 2 := abs_le.2 ⟨h1, h2.le⟩
  refine ⟨fun h => ?_, fun h => cos_nonneg_of_mem_Icc ⟨?_, ?_⟩⟩
  · by_contra hc
    have := cos_neg_of_pi_div_two_lt_of_lt (x := 2 * π * |v|) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
    linarith
  · nlinarith [pi_pos, abs_nonneg v]
  · nlinarith [pi_pos]

/-- Two heights with one image are equal, or both lie on one slit. -/
theorem eq_of_collapse_eq {x ψ ψ' : ℝ} (h : collapse x ψ = collapse x ψ') (hψ : (x, ψ) ∉ slits) :
    ψ = ψ' := by
  rcases (width_mem x).1.eq_or_lt with hw | hw
  · have hs : sin (2 * π * x) = 0 := abs_eq_zero.1 hw.symm
    have hv : ¬|Int.fract ψ - 1 / 2| ≤ 1 / 4 := fun hh => hψ ⟨hs, (cos_nonpos_iff ψ).2 hh⟩
    obtain ⟨h1, h1'⟩ := fract_sub_half_mem ψ
    obtain ⟨h2, h2'⟩ := fract_sub_half_mem ψ'
    rw [collapse, collapse, ← hw, stretch_zero_left, stretch_zero_left] at h
    rw [abs_le] at hv
    set v := Int.fract ψ - 1 / 2 with hvdef
    set v' := Int.fract ψ' - 1 / 2 with hvdef'
    have hn : ∀ w : ℝ, -(1 / 2) ≤ w → w < 1 / 2 → -(1 / 4) ≤ w - clamp w ∧ w - clamp w < 1 / 4 :=
      fun w a b => by simp only [clamp, max_def, min_def]; split_ifs <;> constructor <;> linarith
    obtain ⟨a, b⟩ := hn v h1 h1'
    obtain ⟨a', b'⟩ := hn v' h2 h2'
    have hfl : ⌊ψ⌋ = ⌊ψ'⌋ := by
      have h3 : ((⌊ψ⌋ - ⌊ψ'⌋ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have h4 : -1 < ((⌊ψ⌋ - ⌊ψ'⌋ : ℤ) : ℝ) := by push_cast; linarith
      have h3' : ⌊ψ⌋ - ⌊ψ'⌋ < 1 := by exact_mod_cast h3
      have h4' : -1 < ⌊ψ⌋ - ⌊ψ'⌋ := by exact_mod_cast h4
      omega
    rw [hfl] at h
    have hvv : v = v' := by
      simp only [clamp, max_def, min_def] at h
      rw [not_and_or, not_le, not_le] at hv
      rcases hv with hv | hv <;> split_ifs at h <;> linarith
    rw [← Int.floor_add_fract ψ, ← Int.floor_add_fract ψ', hfl]
    linarith
  · rcases lt_trichotomy ψ ψ' with hl | he | hl
    · exact absurd h (collapse_strictMono hw hl).ne
    · exact he
    · exact absurd h (collapse_strictMono hw hl).ne'

/-- The slits are the points over the spots. -/
theorem collapse_mem_spots_iff (x ψ : ℝ) :
    (⟨x, collapse x ψ⟩ : ℂ) ∈ spots ↔ (x, ψ) ∈ slits := by
  obtain ⟨h1, h2⟩ := fract_sub_half_mem ψ
  constructor
  · rintro ⟨m, n, hm, hn⟩
    by_contra hs
    simp only at hm hn
    have hw : width x = 0 := (width_eq_zero_iff x).2 ⟨m, hm⟩
    have he : collapse x ψ = collapse x ((n : ℝ) + 1 / 2 + 0) := by
      rw [hn, collapse_of_mem x n (by norm_num) (by norm_num), hw, stretch_zero_left,
        clamp_of_mem (by norm_num)]
      ring
    refine hs ⟨abs_eq_zero.1 hw, ?_⟩
    rw [eq_of_collapse_eq he hs, add_zero,
      show 2 * π * ((n : ℝ) + 1 / 2) = π + n * (2 * π) by ring, cos_add_int_mul_two_pi, cos_pi]
    norm_num
  · rintro ⟨hs, hc⟩
    have hw : width x = 0 := abs_eq_zero.2 hs
    obtain ⟨m, hm⟩ := (width_eq_zero_iff x).1 hw
    refine ⟨m, ⌊ψ⌋, hm, ?_⟩
    show collapse x ψ = _
    rw [collapse, hw, stretch_zero_left, clamp_of_mem ((cos_nonpos_iff ψ).1 hc)]
    ring

theorem exists_collapse_eq (x y : ℝ) : ∃ ψ, collapse x ψ = y := by
  have hb : ∀ ψ, |collapse x ψ - ψ| ≤ 2 := fun ψ => by
    obtain ⟨h1, h2⟩ := fract_sub_half_mem ψ
    obtain ⟨h3, h4⟩ := stretch_mem (width_mem x) ⟨h1, h2.le⟩
    rw [collapse, abs_le]
    constructor <;> linarith [Int.floor_add_fract ψ]
  have hc : Continuous (collapse x) := continuous_collapse.comp (Continuous.prodMk_right x)
  obtain ⟨ψ, -, hψ⟩ := intermediate_value_Icc (show y - 3 ≤ y + 3 by linarith) hc.continuousOn
    (show y ∈ Icc (collapse x (y - 3)) (collapse x (y + 3)) from
      ⟨by linarith [(abs_le.1 (hb (y - 3))).2], by linarith [(abs_le.1 (hb (y + 3))).1]⟩)
  exact ⟨ψ, hψ⟩

/-- The point over a point of the plane. -/
def liftPoint (z : ℂ) : ℝ × ℝ :=
  (z.re, (exists_collapse_eq z.re z.im).choose)

theorem collapse_liftPoint (z : ℂ) : collapse z.re (liftPoint z).2 = z.im :=
  (exists_collapse_eq z.re z.im).choose_spec

theorem liftPoint_notMem {z : ℂ} (hz : z ∉ spots) : liftPoint z ∉ slits := fun h => hz (by
  have h' := (collapse_mem_spots_iff z.re (liftPoint z).2).2 h
  rwa [collapse_liftPoint] at h')

theorem liftPoint_collapse {x ψ : ℝ} (h : (x, ψ) ∉ slits) :
    liftPoint ⟨x, collapse x ψ⟩ = (x, ψ) :=
  Prod.ext rfl (eq_of_collapse_eq (collapse_liftPoint ⟨x, collapse x ψ⟩).symm h).symm

/-- The slits have the periods of the integers. -/
theorem add_int_mem_slits_iff (x ψ : ℝ) (m n : ℤ) :
    (x + m, ψ + n) ∈ slits ↔ (x, ψ) ∈ slits := by
  show sin (2 * π * (x + m)) = 0 ∧ cos (2 * π * (ψ + n)) ≤ 0 ↔ _
  rw [show 2 * π * (x + m) = 2 * π * x + m * (2 * π) by ring, sin_add_int_mul_two_pi,
    show 2 * π * (ψ + n) = 2 * π * ψ + n * (2 * π) by ring, cos_add_int_mul_two_pi]
  rfl

/-- The lift commutes with the periods. -/
theorem liftPoint_add_int {z : ℂ} (hz : z ∉ spots) (m n : ℤ) :
    liftPoint (z + (m + n * Complex.I)) = ((liftPoint z).1 + m, (liftPoint z).2 + n) := by
  have hsl : (z.re + m, (liftPoint z).2 + n) ∉ slits :=
    mt (add_int_mem_slits_iff _ _ _ _).1 (liftPoint_notMem hz)
  rw [show (liftPoint z).1 = z.re from rfl, ← liftPoint_collapse hsl]
  congr 1
  refine Complex.ext (by simp) ?_
  show _ = collapse _ _
  rw [collapse_add_int, show z.re + (m : ℝ) = z.re + ((2 * m : ℤ) : ℝ) / 2 by push_cast; ring,
    collapse_add_half, collapse_liftPoint]
  simp

/-- The lift tends to a point caught between the images of its two sides. -/
theorem tendsto_liftPoint_of_between {ι : Type*} {l : Filter ι} {f : ι → ℂ} {x₀ ψ₀ : ℝ}
    (hx : Tendsto (fun i => (f i).re) l (𝓝 x₀))
    (h : ∀ e > 0, ∀ᶠ i in l, collapse (f i).re (ψ₀ - e) < (f i).im ∧
      (f i).im < collapse (f i).re (ψ₀ + e)) :
    Tendsto (fun i => liftPoint (f i)) l (𝓝 (x₀, ψ₀)) := by
  refine hx.prodMk_nhds (Metric.tendsto_nhds.2 fun e he => ?_)
  filter_upwards [h e he] with i hi
  show dist (liftPoint (f i)).2 ψ₀ < e
  rw [dist_eq, abs_sub_lt_iff]
  have hc := collapse_liftPoint (f i)
  constructor <;> by_contra hne
  · linarith [collapse_mono (f i).re (show ψ₀ + e ≤ (liftPoint (f i)).2 by linarith)]
  · linarith [collapse_mono (f i).re (show (liftPoint (f i)).2 ≤ ψ₀ - e by linarith)]

/-- **Off the spots the lift is continuous.** -/
theorem continuousAt_liftPoint {z : ℂ} (hz : z ∉ spots) : ContinuousAt liftPoint z := by
  have hψ := liftPoint_notMem hz
  have hc := collapse_liftPoint z
  refine tendsto_liftPoint_of_between (f := fun w : ℂ => w) Complex.continuous_re.continuousAt
    fun e he => ?_
  have hlo : collapse z.re ((liftPoint z).2 - e) < z.im := lt_of_le_of_ne
    ((collapse_mono _ (by linarith)).trans hc.le) fun hh => by
      linarith [eq_of_collapse_eq (hc.trans hh.symm) hψ]
  have hhi : z.im < collapse z.re ((liftPoint z).2 + e) := lt_of_le_of_ne
    (hc.ge.trans (collapse_mono _ (by linarith))) fun hh => by
      linarith [eq_of_collapse_eq (hc.trans hh) hψ]
  exact ((continuous_collapse.comp (Complex.continuous_re.prodMk continuous_const)).continuousAt
    |>.eventually_lt Complex.continuous_im.continuousAt hlo).and
    (Complex.continuous_im.continuousAt.eventually_lt
      (continuous_collapse.comp (Complex.continuous_re.prodMk continuous_const)).continuousAt hhi)

/-- The place on a slit, counted from its middle, of the direction `u` at a spot. -/
def bankHeight (u : Circle) : ℝ :=
  (u : ℂ).im / (4 * (2 * π * |(u : ℂ).re| + |(u : ℂ).im|))

theorem bank_denom_pos (u : Circle) : 0 < 2 * π * |(u : ℂ).re| + |(u : ℂ).im| := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  rcases eq_or_ne (u : ℂ).re 0 with h0 | h0
  · have : (u : ℂ).im ≠ 0 := fun h1 => by simp [h0, h1] at h
    rw [h0]
    simpa using this
  · have := mul_pos two_pi_pos (abs_pos.2 h0)
    linarith [abs_nonneg (u : ℂ).im]

theorem abs_bankHeight_le (u : Circle) : |bankHeight u| ≤ 1 / 4 := by
  have h := bank_denom_pos u
  rw [bankHeight, abs_div, abs_of_pos (show 0 < 4 * (2 * π * |(u : ℂ).re| + |(u : ℂ).im|) by linarith),
    div_le_iff₀ (by positivity)]
  have : 0 ≤ 2 * π * |(u : ℂ).re| := by positivity
  linarith

theorem continuous_bankHeight : Continuous bankHeight := by
  unfold bankHeight
  exact ((Complex.continuous_im.comp continuous_subtype_val).div (by fun_prop) fun u =>
    (mul_pos four_pos (bank_denom_pos u)).ne')

/-- On either side a point of the slit has one direction. -/
theorem eq_of_bankHeight_eq {u v : Circle} (h : bankHeight u = bankHeight v)
    (hs : 0 ≤ (u : ℂ).re * (v : ℂ).re) : u = v := by
  have hu := Circle.normSq_coe u
  have hv := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hu hv
  have du := bank_denom_pos u
  have dv := bank_denom_pos v
  rw [bankHeight, bankHeight, div_eq_div_iff (by positivity) (by positivity)] at h
  set a := (u : ℂ).re
  set b := (u : ℂ).im
  set c := (v : ℂ).re
  set d := (v : ℂ).im
  have hbd : 0 ≤ b * d := by
    rcases le_or_gt 0 b with hb | hb <;> rcases le_or_gt 0 d with hd | hd
    · positivity
    · nlinarith
    · nlinarith
    · nlinarith
  have hlin : b * |c| = d * |a| := by
    have hb' : b * |d| = d * |b| := by
      rcases le_or_gt 0 b with hb | hb <;> rcases le_or_gt 0 d with hd | hd
      · rw [abs_of_nonneg hb, abs_of_nonneg hd]; ring
      · rw [abs_of_nonneg hb, abs_of_neg hd]; nlinarith
      · rw [abs_of_neg hb, abs_of_nonneg hd]; nlinarith
      · rw [abs_of_neg hb, abs_of_neg hd]; ring
    nlinarith [pi_pos]
  have hac : |c| = |a| := by
    have h2 : b * b * (c * c) = d * d * (a * a) := by
      have h3 := congrArg (fun t => t * t) hlin
      rw [← abs_mul_abs_self c, ← abs_mul_abs_self a]
      linarith
    have h4 : c * c = a * a := by
      have hb2 : b * b = 1 - a * a := by linarith
      have hd2 : d * d = 1 - c * c := by linarith
      rw [hb2, hd2] at h2
      linarith
    exact (abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 h4))
  have hca : c = a := by
    rcases abs_eq_abs.1 hac with h1 | h1
    · exact h1
    · rw [h1] at hs
      nlinarith
  have hbd' : b = d := by
    rcases eq_or_ne a 0 with h0 | h0
    · rw [hca, h0] at hv
      rw [h0] at hu
      rcases mul_self_eq_mul_self_iff.1 (show b * b = d * d by linarith) with h1 | h1
      · exact h1
      · rw [h1] at hbd
        nlinarith
    · rw [hca] at hlin
      exact mul_right_cancel₀ (abs_ne_zero.2 h0) hlin
  exact Circle.ext (Complex.ext hca.symm hbd')

/-- **Towards a spot along a direction the lift tends to the place of the direction.** -/
theorem tendsto_liftPoint_bank {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    Tendsto (fun q : ℝ × Circle => liftPoint (p + q.1 * q.2)) (𝓝[>] 0 ×ˢ 𝓝 u)
      (𝓝 (p.re, p.im + 1 / 2 + bankHeight u)) := by
  obtain ⟨m, n, hm, hn⟩ := hp
  set l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 u with hl
  have hρ : Tendsto (fun q : ℝ × Circle => q.1) l (𝓝 0) :=
    (tendsto_fst (f := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ q in l, 0 < q.1 :=
    tendsto_fst.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hu : Tendsto (fun q : ℝ × Circle => (q.2 : ℂ)) l (𝓝 (u : ℂ)) :=
    (continuous_subtype_val.tendsto u).comp tendsto_snd
  have hre : ∀ q : ℝ × Circle, (p + q.1 * q.2).re = p.re + q.1 * (q.2 : ℂ).re := by simp
  have him : ∀ q : ℝ × Circle, (p + q.1 * q.2).im = p.im + q.1 * (q.2 : ℂ).im := by simp
  have hmul : Tendsto (fun q : ℝ × Circle => q.1 * (q.2 : ℂ).re) l (𝓝 0) := by
    simpa using hρ.mul ((Complex.continuous_re.tendsto _).comp hu)
  have hwidth : ∀ q : ℝ × Circle, width (p + q.1 * q.2).re = width (q.1 * (q.2 : ℂ).re) :=
    fun q => by rw [hre, hm, add_comm, width_add_half]
  -- the ratio of the width to the radius
  set K : ℝ := 2 * π * |(u : ℂ).re|
  have hK : Tendsto (fun q : ℝ × Circle => width (q.1 * (q.2 : ℂ).re) / q.1) l (𝓝 K) := by
    have heq : ∀ᶠ q in l, width (q.1 * (q.2 : ℂ).re) / q.1 =
        2 * π * |(q.2 : ℂ).re| * |sinc (2 * π * (q.1 * (q.2 : ℂ).re))| := by
      filter_upwards [hpos] with q hq
      rcases eq_or_ne (q.2 : ℂ).re 0 with h0 | h0
      · simp [width, h0]
      · rw [width, sinc_of_ne_zero (by positivity), abs_div, abs_mul (2 * π), abs_mul q.1,
          abs_of_pos hq, abs_of_pos two_pi_pos]
        field_simp
    refine Tendsto.congr' (heq.mono fun q h => h.symm) ?_
    have h1 := ((continuous_abs.comp Complex.continuous_re).tendsto (u : ℂ)).comp hu
    have h2 := ((continuous_abs.comp continuous_sinc).tendsto _).comp
      (hmul.const_mul (2 * π))
    simpa [K] using (h1.const_mul (2 * π)).mul h2
  -- one side
  have side : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ w : ℝ, σ * bankHeight u < w →
      ∀ᶠ q in l, σ * (q.1 * (q.2 : ℂ).im) < stretch (width (q.1 * (q.2 : ℂ).re)) w := by
    intro σ hσ w hw
    rcases lt_or_ge (1 / 4 : ℝ) w with hw4 | hw4
    · have hlim : 0 < 2 * (w - clamp w) := by
        simp only [clamp, max_def, min_def]
        split_ifs <;> linarith
      have hS : Tendsto (fun q : ℝ × Circle => stretch (width (q.1 * (q.2 : ℂ).re)) w) l
          (𝓝 (2 * (w - clamp w))) := by
        rw [← stretch_zero_left]
        have h0 : Tendsto (fun q : ℝ × Circle => (width (q.1 * (q.2 : ℂ).re), w)) l
            (𝓝[Ici 0 ×ˢ univ] ((0 : ℝ), w)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun q =>
            ⟨(width_mem _).1, mem_univ _⟩⟩
          refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
          have := (continuous_width.tendsto 0).comp hmul
          rwa [show width 0 = 0 by simp [width]] at this
        exact (continuousOn_stretch _ ⟨self_mem_Ici, mem_univ _⟩).tendsto.comp h0
      have hL : Tendsto (fun q : ℝ × Circle => σ * (q.1 * (q.2 : ℂ).im)) l (𝓝 0) := by
        simpa using (hρ.mul ((Complex.continuous_im.tendsto _).comp hu)).const_mul σ
      exact hL.eventually_lt hS hlim
    · obtain ⟨w', hw', hw'4, hw'0⟩ : ∃ w', w' ≤ w ∧ w' < 1 / 4 ∧ σ * bankHeight u < w' :=
        ⟨(w + σ * bankHeight u) / 2, by linarith, by linarith, by linarith⟩
      have hb : -(1 / 4) ≤ σ * bankHeight u := by
        have := abs_le.1 (abs_bankHeight_le u)
        rcases hσ with rfl | rfl <;> linarith
      have hw'abs : |w'| < 1 / 4 := abs_lt.2 ⟨by linarith, hw'4⟩
      set D := 1 / 4 - |w'|
      have hD : 0 < D := sub_pos.2 hw'abs
      have hlim : σ * (u : ℂ).im < K * w' / D := by
        have hd := bank_denom_pos u
        rw [lt_div_iff₀ hD]
        rw [bankHeight, mul_div_assoc', div_lt_iff₀ (by positivity)] at hw'0
        have hu1 : |(u : ℂ).im| = |σ * (u : ℂ).im| := by rcases hσ with rfl | rfl <;> simp
        rw [hu1] at hw'0
        rcases le_or_gt 0 w' with hs | hs <;> rcases le_or_gt 0 (σ * (u : ℂ).im) with ht | ht
        · rw [abs_of_nonneg ht] at hw'0
          simp only [D, K, abs_of_nonneg hs]
          nlinarith
        · rw [abs_of_neg ht] at hw'0
          have : 0 ≤ K * w' := mul_nonneg (by positivity) hs
          nlinarith
        · rw [abs_of_nonneg ht] at hw'0
          have hpa : 0 ≤ 2 * π * |(u : ℂ).re| + σ * (u : ℂ).im := by positivity
          have := mul_nonpos_of_nonpos_of_nonneg hs.le hpa
          linarith
        · rw [abs_of_neg ht] at hw'0
          simp only [D, K, abs_of_neg hs]
          nlinarith
      have hS : Tendsto (fun q : ℝ × Circle =>
          width (q.1 * (q.2 : ℂ).re) / q.1 * w' / (D + √(width (q.1 * (q.2 : ℂ).re)))) l
          (𝓝 (K * w' / D)) := by
        have h0 : Tendsto (fun q : ℝ × Circle => D + √(width (q.1 * (q.2 : ℂ).re))) l (𝓝 D) := by
          have := ((((continuous_const (y := D)).add
            (continuous_sqrt.comp continuous_width))).tendsto 0).comp hmul
          simpa [width, comp_def] using this
        exact (hK.mul_const w').div h0 hD.ne'
      filter_upwards [(((Complex.continuous_im.tendsto _).comp hu).const_mul σ).eventually_lt hS
        hlim, hpos] with q hq hq0
      refine lt_of_lt_of_le ?_ (stretch_mono (width_mem _) hw')
      rw [stretch, clamp_of_mem hw'abs.le, sub_self, mul_zero, add_zero]
      simp only [comp_apply] at hq
      calc σ * (q.1 * (q.2 : ℂ).im) = q.1 * (σ * (q.2 : ℂ).im) := by ring
        _ < q.1 * (width (q.1 * (q.2 : ℂ).re) / q.1 * w' /
            (D + √(width (q.1 * (q.2 : ℂ).re)))) := mul_lt_mul_of_pos_left hq hq0
        _ = width (q.1 * (q.2 : ℂ).re) * w' / (D + √(width (q.1 * (q.2 : ℂ).re))) := by
          rw [← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ hq0.ne']
  refine tendsto_liftPoint_of_between ?_ fun e he => ?_
  · simp only [hre]
    simpa using hmul.const_add p.re
  · obtain ⟨h1, h2⟩ := abs_le.1 (abs_bankHeight_le u)
    obtain ⟨e', he', hee, he4⟩ : ∃ e', 0 < e' ∧ e' ≤ e ∧ e' < 1 / 4 :=
      ⟨min e (1 / 8), lt_min he (by norm_num), min_le_left _ _,
        (min_le_right _ _).trans_lt (by norm_num)⟩
    filter_upwards [side 1 (Or.inl rfl) (bankHeight u + e') (by linarith),
      side (-1) (Or.inr rfl) (-(bankHeight u - e')) (by linarith)] with q hq hq'
    rw [stretch_neg] at hq'
    rw [him, hn]
    constructor
    · refine (collapse_mono _ (show (n : ℝ) + 1 / 2 + bankHeight u - e ≤
        n + 1 / 2 + (bankHeight u - e') by linarith)).trans_lt ?_
      rw [collapse_of_mem _ n (by linarith) (by linarith), hwidth]
      linarith
    · refine lt_of_lt_of_le ?_ (collapse_mono _ (show (n : ℝ) + 1 / 2 + (bankHeight u + e') ≤
        n + 1 / 2 + bankHeight u + e by linarith))
      rw [collapse_of_mem _ n (by linarith) (by linarith), hwidth]
      linarith

end Manifold3.SeifertIsotopy.Blowup

/-
The drawing of a web near its points.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Faces
import Mathlib.Tactic.IntervalCases

/-!
# The drawing of a web near its points

Near a point that is not on a piece the drawing is the graph of a function of the height. Near a
piece it consists of the legs of the piece.

## Main results

* `Skein.WebDrawing.Numbers.exists_eventually_iff`: the drawing near a point that is not on a piece.
* `Skein.WebDrawing.Numbers.eventually_point`: the drawing near a piece, with the special cases
  `eventually_cup`, `eventually_cap` and `eventually_vertex`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex Topology Filter

namespace Skein.WebDrawing

/-- The plane sheared in the direction of the imaginary axis. -/
def shear (x₀ : ℝ) (g : C(ℝ, ℝ)) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re - x₀, z.im - g z.re⟩
  invFun w := ⟨w.re + x₀, w.im + g (w.re + x₀)⟩
  left_inv z := by simp
  right_inv w := by simp
  continuous_toFun := by
    refine equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · fun_prop
    · fun_prop
  continuous_invFun := by
    refine equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · fun_prop
    · fun_prop

/-- The plane with its axes exchanged. -/
def swapAxes : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im, z.re⟩
  invFun z := ⟨z.im, z.re⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := equivRealProdCLM.symm.continuous.comp (continuous_im.prodMk continuous_re)
  continuous_invFun := equivRealProdCLM.symm.continuous.comp (continuous_im.prodMk continuous_re)

namespace Numbers

variable {W : Numbers}

/-- Between two pieces the strands are apart. -/
theorem strand_strictMono (L : ℕ) {y : ℝ} (h₀ : -1 < y) (h₁ : y < 1) :
    StrictMono fun i => W.strand L i y := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hu := W.low_mono L i.le_succ
  have hv := W.up_mono (L - 1) i.le_succ
  rw [strand]
  rcases le_total 0 y with h0 | h0
  · rw [strand_of_nonneg h0, strand_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left hu h0
    push_cast
    nlinarith
  · rw [strand_of_nonpos h0, strand_of_nonpos h0]
    have := mul_le_mul_of_nonneg_left hv (neg_nonneg.2 h0)
    push_cast
    nlinarith

/-- Near a point of a strand between two pieces the drawing is this strand. -/
theorem eventually_mem_drawing_iff {L i : ℕ} (hL : L ≤ W.length) (hi : i < W.width L) {z₀ : ℂ}
    (hz : z₀.re = W.strand L i (z₀.im - W.height L)) (h₀ : -1 < z₀.im - W.height L)
    (h₁ : z₀.im - W.height L < 1) :
    ∀ᶠ z in 𝓝 z₀, z.im ≤ 0 → (z ∈ W.drawing ↔ z.re = W.strand L i (z.im - W.height L)) := by
  have hc (i : ℕ) : Continuous fun y => W.strand L i (y - W.height L) :=
    continuous_strand.comp (by fun_prop)
  have hne : ∀ᶠ z in 𝓝 z₀, ∀ k ∈ Finset.range (W.width L), k ≠ i →
      z.re ≠ W.strand L k (z.im - W.height L) := by
    rw [Finset.eventually_all]
    intro k hk
    by_cases hki : k = i
    · exact .of_forall fun z h => absurd hki h
    · have : z₀.re ≠ W.strand L k (z₀.im - W.height L) := fun h =>
        hki ((strand_strictMono L h₀ h₁).injective (h.symm.trans hz))
      filter_upwards [(isOpen_ne_fun continuous_re ((hc k).comp continuous_im)).mem_nhds this]
        with z hz _ using hz
  have him : ∀ᶠ z : ℂ in 𝓝 z₀, -1 < z.im - W.height L ∧ z.im - W.height L < 1 :=
    ((continuous_im.sub continuous_const).continuousAt.eventually_const_lt h₀).and
      ((continuous_im.sub continuous_const).continuousAt.eventually_lt_const h₁)
  filter_upwards [hne, him] with z hzne hzim hz0
  constructor
  · intro hzD
    obtain ⟨k, hk, hzk⟩ := exists_strand hzD (.inr hzim.1) hzim.2
    obtain rfl : k = i := by_contra fun hki => hzne k (Finset.mem_range.2 hk) hki hzk
    exact hzk
  · exact fun hzi => mem_drawing_of_strand hL hi (.inr hzim.1.le) hzim.2.le hz0 hzi

/-- Near a point between two pieces the drawing is a strand. -/
theorem eventually_strand {L : ℕ} (hL : L ≤ W.length) {z₀ : ℂ} (hz₀ : z₀ ∈ W.drawing)
    (h₀ : -1 < z₀.im - W.height L) (h₁ : z₀.im - W.height L < 1) :
    ∃ f : C(ℝ, ℝ), z₀.re = f z₀.im ∧
      ∀ᶠ z in 𝓝 z₀, z.im ≤ 0 → (z ∈ W.drawing ↔ z.re = f z.im) := by
  obtain ⟨i, hi, hz⟩ := exists_strand hz₀ (.inr h₀) h₁
  exact ⟨⟨fun y => W.strand L i (y - W.height L), continuous_strand.comp (by fun_prop)⟩, hz,
    eventually_mem_drawing_iff hL hi hz h₀ h₁⟩

/-- Near a point at the height of a piece the drawing consists of the legs that arrive there. -/
theorem eventually_legs {j : ℕ} (hj : j < W.length) {z₀ : ℂ} (h : z₀.im = W.height j + 1) :
    ∀ᶠ z in 𝓝 z₀, z ∈ W.drawing ↔ z = W.point j ∨
      (z.im ≤ z₀.im ∧ ∃ i < W.width j, W.low j i = z₀.re ∧
        z.re = z₀.re + (z.im - z₀.im) * (z₀.re - i)) ∨
      z₀.im ≤ z.im ∧ ∃ i < W.width (j + 1), W.up j i = z₀.re ∧
        z.re = z₀.re + (z.im - z₀.im) * (i - z₀.re) := by
  have hlow : ∀ᶠ z : ℂ in 𝓝 z₀, ∀ i ∈ Finset.range (W.width j), W.low j i ≠ z₀.re →
      z.re ≠ (1 - (z.im - W.height j)) * i + (z.im - W.height j) * W.low j i := by
    rw [Finset.eventually_all]
    intro i _
    by_cases hi : W.low j i = z₀.re
    · exact .of_forall fun z hne => absurd hi hne
    · filter_upwards [(isOpen_ne_fun continuous_re (by fun_prop : Continuous fun z : ℂ =>
        (1 - (z.im - W.height j)) * i + (z.im - W.height j) * W.low j i)).mem_nhds (x := z₀)
        fun e => hi (by rw [e, h]; ring)] with z hz _ using hz
  have hup : ∀ᶠ z : ℂ in 𝓝 z₀, ∀ i ∈ Finset.range (W.width (j + 1)), W.up j i ≠ z₀.re →
      z.re ≠ (1 + (z.im - W.height (j + 1))) * i - (z.im - W.height (j + 1)) * W.up j i := by
    rw [Finset.eventually_all]
    intro i _
    by_cases hi : W.up j i = z₀.re
    · exact .of_forall fun z hne => absurd hi hne
    · filter_upwards [(isOpen_ne_fun continuous_re (by fun_prop : Continuous fun z : ℂ =>
        (1 + (z.im - W.height (j + 1))) * i - (z.im - W.height (j + 1)) * W.up j i)).mem_nhds
          (x := z₀) fun e => hi (by rw [e, h, height_succ]; ring)] with z hz _ using hz
  have him : ∀ᶠ z : ℂ in 𝓝 z₀, W.height j < z.im ∧ z.im < W.height (j + 1) :=
    (continuous_im.continuousAt.eventually_const_lt (by linarith)).and
      (continuous_im.continuousAt.eventually_lt_const (by rw [height_succ]; linarith))
  filter_upwards [hlow, hup, him] with z hzl hzu hzim
  constructor
  · rintro ⟨l, hl, hz⟩
    obtain rfl : l = j := by
      have h₁ : W.height l ≤ z.im ∧ z.im ≤ W.height (l + 1) := by
        have := height_succ (W := W) l
        rcases hz with rfl | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
        · simp only [point]
          constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
      have h₂ := height_lt_height.1 (h₁.1.trans_lt hzim.2)
      have h₃ := height_lt_height.1 (hzim.1.trans_le h₁.2)
      omega
    rcases hz with hz | ⟨h₁, h₂, i, hi, hz⟩ | ⟨h₁, h₂, i, hi, hz⟩
    · exact .inl hz
    · have hi' := by_contra fun hne => hzl i (Finset.mem_range.2 hi) hne hz
      refine .inr (.inl ⟨h ▸ h₂, i, hi, hi', ?_⟩)
      rw [hz, hi', h]
      ring
    · have hi' := by_contra fun hne => hzu i (Finset.mem_range.2 hi) hne hz
      refine .inr (.inr ⟨h ▸ h₁, i, hi, hi', ?_⟩)
      rw [hz, hi', h, height_succ]
      ring
  · rintro (hz | ⟨h₁, i, hi, hi', hz⟩ | ⟨h₁, i, hi, hi', hz⟩)
    · exact ⟨j, hj, .inl hz⟩
    · refine ⟨j, hj, .inr (.inl ⟨hzim.1.le, h ▸ h₁, i, hi, ?_⟩)⟩
      rw [hz, hi', h]
      ring
    · refine ⟨j, hj, .inr (.inr ⟨h ▸ h₁, hzim.2.le, i, hi, ?_⟩)⟩
      rw [hz, hi', h, height_succ]
      ring

/-- Near a point at the height of a piece that is not on the piece the drawing is a strand. -/
theorem eventually_place {j : ℕ} (hj : j < W.length) {z₀ : ℂ} (hz₀ : z₀ ∈ W.drawing)
    (h : z₀.im = W.height j + 1) (hne : z₀ ≠ W.point j) :
    ∃ f : C(ℝ, ℝ), z₀.re = f z₀.im ∧ ∀ᶠ z in 𝓝 z₀, z ∈ W.drawing ↔ z.re = f z.im := by
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  have hinj := (W.place_strictMono j).injective
  have hre : z₀.re ≠ W.place j (W.left j) := fun e => hne (Complex.ext e h)
  obtain ⟨i, i', hi, hi', e, e'⟩ : ∃ i i', i < W.width j ∧ i' < W.width (j + 1) ∧
      W.low j i = z₀.re ∧ W.up j i' = z₀.re := by
    rcases (eventually_legs hj h).self_of_nhds.1 hz₀ with e | ⟨-, i, hi, e, -⟩ | ⟨-, i, hi, e, -⟩
    · exact absurd e hne
    · have hl : merge (W.left j) (W.lower j) i ≠ W.left j := fun hl => hre (e ▸ congrArg _ hl)
      by_cases hil : i < W.left j
      · refine ⟨i, i, hi, by omega, e, (congrArg (W.place j) ?_).trans e⟩
        unfold merge
        omega
      · refine ⟨i, i - W.lower j + W.upper j, hi, ?_, e, (congrArg (W.place j) ?_).trans e⟩ <;>
        · unfold merge at *
          omega
    · have hl : merge (W.left j) (W.upper j) i ≠ W.left j := fun hl => hre (e ▸ congrArg _ hl)
      by_cases hil : i < W.left j
      · refine ⟨i, i, by omega, hi, (congrArg (W.place j) ?_).trans e, e⟩
        unfold merge
        omega
      · refine ⟨i - W.upper j + W.lower j, i, ?_, hi, (congrArg (W.place j) ?_).trans e, e⟩ <;>
        · unfold merge at *
          omega
  have hu : ∀ k, W.low j k = z₀.re → k = i := fun k hk => by
    have h₁ : merge (W.left j) (W.lower j) k = merge (W.left j) (W.lower j) i :=
      hinj (hk.trans e.symm)
    have h₂ : merge (W.left j) (W.lower j) i ≠ W.left j := fun h₂ => hre (e ▸ congrArg _ h₂)
    unfold merge at h₁ h₂
    omega
  have hu' : ∀ k, W.up j k = z₀.re → k = i' := fun k hk => by
    have h₁ : merge (W.left j) (W.upper j) k = merge (W.left j) (W.upper j) i' :=
      hinj (hk.trans e'.symm)
    have h₂ : merge (W.left j) (W.upper j) i' ≠ W.left j := fun h₂ => hre (e' ▸ congrArg _ h₂)
    unfold merge at h₁ h₂
    omega
  refine ⟨⟨fun y => z₀.re + min (y - z₀.im) 0 * (z₀.re - i) + max (y - z₀.im) 0 * (i' - z₀.re),
    by fun_prop⟩, by simp, ?_⟩
  filter_upwards [eventually_legs hj h, isOpen_ne.mem_nhds hne] with z hz hzp
  rw [hz, or_iff_right hzp, ContinuousMap.coe_mk]
  rcases le_total z.im z₀.im with hle | hle
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), zero_mul, add_zero]
    constructor
    · rintro (⟨-, k, -, hk, hzk⟩ | ⟨h₁, k, -, hk, hzk⟩)
      · rw [hzk, hu k hk]
      · rw [hzk, le_antisymm hle h₁]
        simp
    · exact fun hz => .inl ⟨hle, i, hi, e, hz⟩
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_mul, add_zero]
    constructor
    · rintro (⟨h₁, k, -, hk, hzk⟩ | ⟨-, k, -, hk, hzk⟩)
      · rw [hzk, le_antisymm h₁ hle]
        simp
      · rw [hzk, hu' k hk]
    · exact fun hz => .inr ⟨hle, i', hi', e', hz⟩

/-- Near a point that is not on a piece the drawing is a strand. -/
theorem exists_eventually_iff {z₀ : ℂ} (hz₀ : z₀ ∈ W.drawing)
    (hne : ∀ j < W.length, z₀ ≠ W.point j) :
    ∃ f : C(ℝ, ℝ), z₀.re = f z₀.im ∧
      ∀ᶠ z in 𝓝 z₀, z.im ≤ 0 → (z ∈ W.drawing ↔ z.re = f z.im) := by
  obtain ⟨j, hj, h⟩ := id hz₀
  have h₁ : W.height j ≤ z₀.im ∧ z₀.im ≤ W.height j + 2 := by
    rcases h with h | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
    · exact absurd h (hne j hj)
    · constructor <;> linarith
    · rw [height_succ] at h₂
      constructor <;> linarith
  rcases lt_trichotomy z₀.im (W.height j + 1) with h | h | h
  · exact eventually_strand hj.le hz₀ (by linarith) (by linarith)
  · obtain ⟨f, hf, hD⟩ := eventually_place hj hz₀ h (hne j hj)
    exact ⟨f, hf, hD.mono fun z hz _ => hz⟩
  · exact eventually_strand hj hz₀ (by rw [height_succ]; linarith) (by rw [height_succ]; linarith)

/-- Near a piece the drawing consists of its legs. -/
theorem eventually_point {j : ℕ} (hj : j < W.length) :
    ∀ᶠ z in 𝓝 (W.point j), z ∈ W.drawing ↔ z = W.point j ∨
      (z.im ≤ (W.point j).im ∧ ∃ i < W.lower j, z.re = (W.point j).re +
        (z.im - (W.point j).im) * ((W.lower j + W.upper j - 1) / 2 - i)) ∨
      (W.point j).im ≤ z.im ∧ ∃ i < W.upper j, z.re = (W.point j).re +
        (z.im - (W.point j).im) * (i - (W.lower j + W.upper j - 1) / 2) := by
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  have hinj := (W.place_strictMono j).injective
  have hre : (W.point j).re = W.left j + (W.lower j + W.upper j - 1) / 2 := place_left j
  filter_upwards [eventually_legs hj (z₀ := W.point j) rfl] with z hz
  rw [hz]
  refine or_congr_right (or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_))
  · constructor
    · rintro ⟨i, hi, hi', hzi⟩
      have := hinj hi'
      refine ⟨i - W.left j, by unfold merge at this; omega, ?_⟩
      rw [hzi, Nat.cast_sub (by unfold merge at this; omega)]
      linear_combination (z.im - (W.point j).im) * hre
    · rintro ⟨i, hi, hzi⟩
      refine ⟨W.left j + i, by omega, congrArg _ (merge_of_le (by omega) (by omega)), ?_⟩
      rw [hzi, Nat.cast_add]
      linear_combination -(z.im - (W.point j).im) * hre
  · constructor
    · rintro ⟨i, hi, hi', hzi⟩
      have := hinj hi'
      refine ⟨i - W.left j, by unfold merge at this; omega, ?_⟩
      rw [hzi, Nat.cast_sub (by unfold merge at this; omega)]
      linear_combination -(z.im - (W.point j).im) * hre
    · rintro ⟨i, hi, hzi⟩
      refine ⟨W.left j + i, by omega, congrArg _ (merge_of_le (by omega) (by omega)), ?_⟩
      rw [hzi, Nat.cast_add]
      linear_combination (z.im - (W.point j).im) * hre

/-- Near a cup. -/
theorem eventually_cup {j : ℕ} (hj : j < W.length) (hl : W.lower j = 0) (hu : W.upper j = 2) :
    ∀ᶠ z in 𝓝 (W.point j), z ∈ W.drawing ↔
      z.im = (W.point j).im + 2 * |z.re - (W.point j).re| := by
  filter_upwards [eventually_point hj] with z hz
  rw [hz, hl, hu]
  constructor
  · rintro (rfl | ⟨-, i, hi, -⟩ | ⟨h0, i, hi, h⟩)
    · simp
    · exact absurd hi (Nat.not_lt_zero i)
    · interval_cases i <;> rw [h]
      · rw [abs_of_nonpos (by push_cast; linarith)]
        push_cast
        ring
      · rw [abs_of_nonneg (by push_cast; linarith)]
        push_cast
        ring
  · intro h
    refine .inr (.inr ⟨by rw [h]; linarith [abs_nonneg (z.re - (W.point j).re)], ?_⟩)
    rcases le_total z.re (W.point j).re with h0 | h0
    · rw [abs_of_nonpos (by linarith)] at h
      exact ⟨0, two_pos, by rw [h]; push_cast; ring⟩
    · rw [abs_of_nonneg (by linarith)] at h
      exact ⟨1, one_lt_two, by rw [h]; push_cast; ring⟩

/-- Near a cap. -/
theorem eventually_cap {j : ℕ} (hj : j < W.length) (hl : W.lower j = 2) (hu : W.upper j = 0) :
    ∀ᶠ z in 𝓝 (W.point j), z ∈ W.drawing ↔
      z.im = (W.point j).im - 2 * |z.re - (W.point j).re| := by
  filter_upwards [eventually_point hj] with z hz
  rw [hz, hl, hu]
  constructor
  · rintro (rfl | ⟨h0, i, hi, h⟩ | ⟨-, i, hi, -⟩)
    · simp
    · interval_cases i <;> rw [h]
      · rw [abs_of_nonpos (by push_cast; linarith)]
        push_cast
        ring
      · rw [abs_of_nonneg (by push_cast; linarith)]
        push_cast
        ring
    · exact absurd hi (Nat.not_lt_zero i)
  · intro h
    refine .inr (.inl ⟨by rw [h]; linarith [abs_nonneg (z.re - (W.point j).re)], ?_⟩)
    rcases le_total z.re (W.point j).re with h0 | h0
    · rw [abs_of_nonpos (by linarith)] at h
      exact ⟨0, two_pos, by rw [h]; push_cast; ring⟩
    · rw [abs_of_nonneg (by linarith)] at h
      exact ⟨1, one_lt_two, by rw [h]; push_cast; ring⟩

/-- Near a vertex with three legs. -/
theorem eventually_vertex {j : ℕ} (hj : j < W.length) (hl : W.lower j = 0) (hu : W.upper j = 3) :
    ∀ᶠ z in 𝓝 (W.point j), z ∈ W.drawing ↔
      z.im = (W.point j).im + |z.re - (W.point j).re| ∨
        z.re = (W.point j).re ∧ (W.point j).im ≤ z.im := by
  filter_upwards [eventually_point hj] with z hz
  rw [hz, hl, hu]
  constructor
  · rintro (rfl | ⟨-, i, hi, -⟩ | ⟨h0, i, hi, h⟩)
    · simp
    · exact absurd hi (Nat.not_lt_zero i)
    · interval_cases i
      · left
        rw [h, abs_of_nonpos (by push_cast; linarith)]
        push_cast
        ring
      · exact .inr ⟨by rw [h]; push_cast; ring, h0⟩
      · left
        rw [h, abs_of_nonneg (by push_cast; linarith)]
        push_cast
        ring
  · rintro (h | ⟨h, h0⟩)
    · refine .inr (.inr ⟨by rw [h]; linarith [abs_nonneg (z.re - (W.point j).re)], ?_⟩)
      rcases le_total z.re (W.point j).re with h0 | h0
      · rw [abs_of_nonpos (by linarith)] at h
        exact ⟨0, by norm_num, by rw [h]; push_cast; ring⟩
      · rw [abs_of_nonneg (by linarith)] at h
        exact ⟨2, by norm_num, by rw [h]; push_cast; ring⟩
    · exact .inr (.inr ⟨h0, 1, by norm_num, by rw [h]; push_cast; ring⟩)

end Numbers

end Skein.WebDrawing

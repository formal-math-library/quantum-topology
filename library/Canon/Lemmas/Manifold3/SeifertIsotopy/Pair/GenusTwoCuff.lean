/-
The band round the right hole of the standard surface of genus two, read in the unrolling.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.GenusTwoUnroll
import Canon.Lemmas.Surface.Circle
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The cuff of the unrolled surface of genus two

After a radial shrinking about the centres of the squares the unrolling is linear on the discs
of radius `1/4` about them, and the punctured discs about two adjacent centres are the two sheets
of a band round the right hole: its positive side is the first disc in polar coordinates, its
negative side the second, read against the turn.

## Main results

* `Manifold3.SeifertIsotopy.exists_cuffed_unroll_standard`
-/

open Set Function Topology Metric Filter
open Surface Surface.GenusTwo
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace GenusTwoUnroll

/-- The position relative to the centre of the square. -/
def offset (x : ℝ × ℝ) : ℂ :=
  ⟨Int.fract x.1 - 1 / 2, Int.fract x.2 - 1 / 2⟩

/-- The radial map of the squares with a factor. -/
def radialMap (c : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  x + (c ‖offset x‖ - 1) • (Int.fract x.1 - 1 / 2, Int.fract x.2 - 1 / 2)

theorem abs_offset_le (x : ℝ × ℝ) :
    |Int.fract x.1 - 1 / 2| ≤ ‖offset x‖ ∧ |Int.fract x.2 - 1 / 2| ≤ ‖offset x‖ :=
  ⟨Complex.abs_re_le_norm (offset x), Complex.abs_im_le_norm (offset x)⟩

theorem continuous_radialMap {c : ℝ → ℝ} (hc : Continuous c) (h1 : ∀ t, 9 / 20 ≤ t → c t = 1) :
    Continuous (radialMap c) := by
  have cut : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      (∀ y, |Int.fract (f y) - 1 / 2| ≤ ‖offset y‖) → ∀ x : ℝ × ℝ, (∃ n : ℤ, f x = n) →
      ContinuousAt (radialMap c) x := by
    rintro f hf hle x ⟨n, hn⟩
    have hev : ∀ᶠ y in 𝓝 x, |f y - n| < 1 / 20 :=
      (continuous_abs.comp (hf.sub continuous_const)).continuousAt.eventually_lt continuousAt_const
        (by simp [hn])
    refine continuousAt_id.congr (hev.mono fun y hy => ?_)
    have hfr : 9 / 20 ≤ |Int.fract (f y) - 1 / 2| := by
      obtain ⟨h2, h3⟩ := abs_lt.1 hy
      rcases lt_or_ge (f y) n with h | h
      · have : Int.fract (f y) = f y - n + 1 := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith, by linarith, n - 1, by push_cast; ring⟩
        rw [this, abs_of_nonneg (by linarith)]
        linarith
      · have : Int.fract (f y) = f y - n := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith, by linarith, n, by ring⟩
        rw [this, abs_of_nonpos (by linarith)]
        linarith
    simp [radialMap, h1 _ (hfr.trans (hle y))]
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases ha : ∃ n : ℤ, x.1 = n
  · exact cut Prod.fst continuous_fst (fun y => (abs_offset_le y).1) x ha
  by_cases hb : ∃ n : ℤ, x.2 = n
  · exact cut Prod.snd continuous_snd (fun y => (abs_offset_le y).2) x hb
  have hfr : ∀ a : ℝ, (¬∃ n : ℤ, a = n) → ContinuousAt Int.fract a := fun a ha =>
    continuousAt_fract fun h => ha ⟨⌊a⌋, h⟩
  have h2 : ContinuousAt (fun y : ℝ × ℝ => (Int.fract y.1 - 1 / 2, Int.fract y.2 - 1 / 2)) x :=
    (((hfr _ ha).comp continuous_fst.continuousAt).sub continuousAt_const).prodMk
      (((hfr _ hb).comp continuous_snd.continuousAt).sub continuousAt_const)
  have h3 : ContinuousAt (fun y => ‖offset y‖) x :=
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp h2).norm
  exact continuousAt_id.add (((hc.continuousAt.comp h3).sub continuousAt_const).smul h2)

theorem radialMap_add (c : ℝ → ℝ) (x : ℝ × ℝ) (i j : ℤ) :
    radialMap c (x + ((i : ℝ), (j : ℝ))) = radialMap c x + ((i : ℝ), (j : ℝ)) := by
  simp only [radialMap, offset, Prod.fst_add, Prod.snd_add, Int.fract_add_intCast]
  rw [add_right_comm]

/-- A point whose offset is small. -/
theorem offset_eq (m n : ℤ) {a b : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2) :
    Int.fract ((m : ℝ) + 1 / 2 + a) - 1 / 2 = a ∧ Int.fract ((n : ℝ) + 1 / 2 + b) - 1 / 2 = b := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  constructor
  · rw [show Int.fract ((m : ℝ) + 1 / 2 + a) = 1 / 2 + a from
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, m, by ring⟩]
    ring
  · rw [show Int.fract ((n : ℝ) + 1 / 2 + b) = 1 / 2 + b from
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, n, by ring⟩]
    ring

theorem radialMap_apply (c : ℝ → ℝ) (m n : ℤ) {a b : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2) :
    radialMap c ((m : ℝ) + 1 / 2 + a, (n : ℝ) + 1 / 2 + b) =
      ((m : ℝ) + 1 / 2 + c ‖(⟨a, b⟩ : ℂ)‖ * a, (n : ℝ) + 1 / 2 + c ‖(⟨a, b⟩ : ℂ)‖ * b) := by
  obtain ⟨h1, h2⟩ := offset_eq m n ha hb
  simp only [radialMap, offset, h1, h2]
  ext <;> simp <;> ring

theorem radialMap_leftInverse {c d : ℝ → ℝ} (h1 : ∀ t, 9 / 20 ≤ t → c t = 1)
    (h1' : ∀ t, 9 / 20 ≤ t → d t = 1) (hc : ∀ t, 0 ≤ t → 0 ≤ c t)
    (hlt : ∀ t, 0 ≤ t → t < 9 / 20 → c t * t < 9 / 20)
    (hdc : ∀ t, 0 ≤ t → d (c t * t) * c t = 1) :
    LeftInverse (radialMap d) (radialMap c) := by
  intro x
  by_cases ht : 9 / 20 ≤ ‖offset x‖
  · have e : radialMap c x = x := by simp [radialMap, h1 _ ht]
    rw [e]
    simp [radialMap, h1' _ ht]
  rw [not_le] at ht
  obtain ⟨ha, hb⟩ := abs_offset_le x
  set a := Int.fract x.1 - 1 / 2 with had
  set b := Int.fract x.2 - 1 / 2 with hbd
  have hx : x = ((⌊x.1⌋ : ℝ) + 1 / 2 + a, (⌊x.2⌋ : ℝ) + 1 / 2 + b) := by
    rw [had, hbd, Int.fract, Int.fract]; ext <;> ring
  set t := ‖offset x‖ with htd
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = t := rfl
  have hca : ∀ v : ℝ, |v| ≤ t → |c t * v| < 1 / 2 := fun v hv => by
    rw [abs_mul, abs_of_nonneg (hc t (norm_nonneg _))]
    have := hlt t (norm_nonneg _) ht
    nlinarith [mul_le_mul_of_nonneg_left hv (hc t (norm_nonneg _))]
  have hn' : ‖(⟨c t * a, c t * b⟩ : ℂ)‖ = c t * t := by
    rw [show (⟨c t * a, c t * b⟩ : ℂ) = (c t : ℂ) * ⟨a, b⟩ by apply Complex.ext <;> simp, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hc t (norm_nonneg _)), hn]
  conv_lhs => rw [hx]
  rw [radialMap_apply c _ _ (by linarith) (by linarith), hn,
    radialMap_apply d _ _ (hca a ha) (hca b hb), hn', ← mul_assoc, ← mul_assoc,
    hdc t (norm_nonneg _), one_mul, one_mul, ← hx]

/-- The factor of the shrinking near the centres. -/
def shrinkRate : ℝ :=
  linearRadius / (8 * (1 + ‖(linearPart : ℂ →L[ℝ] ℂ)‖))

theorem shrinkRate_pos : 0 < shrinkRate :=
  div_pos straightening_spec.1 (by positivity)

theorem shrinkRate_small : shrinkRate ≤ linearRadius ∧ shrinkRate < 1 / 32 ∧
    ‖(linearPart : ℂ →L[ℝ] ℂ)‖ * shrinkRate ≤ 1 / 32 := by
  obtain ⟨h0, h1, -⟩ := straightening_spec
  have hn := norm_nonneg (linearPart : ℂ →L[ℝ] ℂ)
  have hd : 0 < 8 * (1 + ‖(linearPart : ℂ →L[ℝ] ℂ)‖) := by positivity
  unfold shrinkRate
  refine ⟨(div_le_iff₀ hd).2 (by nlinarith), (div_lt_iff₀ hd).2 (by nlinarith), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith

/-- The shrinking factor. -/
def shrinkFactor (t : ℝ) : ℝ :=
  min 1 (max shrinkRate
    (9 / 4 - 5 / 4 * shrinkRate - 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) / max t (1 / 8)))

/-- The factor of the inverse. -/
def growFactor (y : ℝ) : ℝ :=
  max 1 (min (1 / shrinkRate)
    ((1 + 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) / max y (shrinkRate / 8)) /
      (9 / 4 - 5 / 4 * shrinkRate)))

theorem shrinkFactor_cases (t : ℝ) :
    (t ≤ 1 / 4 → shrinkFactor t = shrinkRate) ∧ (9 / 20 ≤ t → shrinkFactor t = 1) ∧
      (1 / 4 ≤ t → t ≤ 9 / 20 → shrinkFactor t * t =
        (9 / 4 - 5 / 4 * shrinkRate) * t - 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate)) := by
  have h0 := shrinkRate_pos
  have h1 := shrinkRate_small.2.1
  have hmax : 0 < max t (1 / 8) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [shrinkFactor, max_eq_left, min_eq_right (by linarith)]
    have : 9 / 4 - 9 / 4 * shrinkRate ≤
        9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) / max t (1 / 8) := by
      rw [le_div_iff₀ hmax]
      nlinarith [max_le h (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)]
    linarith
  · rw [shrinkFactor, min_eq_left (le_max_of_le_right ?_)]
    have : 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) / max t (1 / 8) ≤
        5 / 4 - 5 / 4 * shrinkRate := by
      rw [div_le_iff₀ hmax]
      nlinarith [le_max_left t (1 / 8)]
    linarith
  · have ht : max t (1 / 8) = t := max_eq_left (by linarith)
    rw [shrinkFactor, ht]
    set m := 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) / t with hm
    have hmt : m * t = 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) :=
      div_mul_cancel₀ _ (by linarith)
    rw [max_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    linear_combination -hmt

theorem growFactor_cases (y : ℝ) :
    (y ≤ shrinkRate / 4 → growFactor y = 1 / shrinkRate) ∧ (9 / 20 ≤ y → growFactor y = 1) ∧
      (shrinkRate / 4 ≤ y → y ≤ 9 / 20 → growFactor y * y =
        (y + 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate)) / (9 / 4 - 5 / 4 * shrinkRate)) := by
  have h0 := shrinkRate_pos
  have h1 := shrinkRate_small.2.1
  have hm : 0 < 9 / 4 - 5 / 4 * shrinkRate := by linarith
  have hmax : 0 < max y (shrinkRate / 8) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set N := 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) with hN
  have hN0 : 0 < N := by rw [hN]; nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [growFactor, ← hN, min_eq_left, max_eq_right (by rw [le_div_iff₀ h0]; linarith)]
    have hk : 4 * N / shrinkRate ≤ N / max y (shrinkRate / 8) := by
      rw [div_le_div_iff₀ h0 hmax]
      nlinarith [max_le h (by linarith : shrinkRate / 8 ≤ shrinkRate / 4)]
    rw [le_div_iff₀ hm, show 1 / shrinkRate * (9 / 4 - 5 / 4 * shrinkRate) =
      1 + 4 * N / shrinkRate by rw [hN]; field_simp; ring]
    linarith
  · rw [growFactor, max_eq_left (min_le_of_right_le ?_)]
    have hk : N / max y (shrinkRate / 8) ≤ 5 / 4 - 5 / 4 * shrinkRate := by
      rw [div_le_iff₀ hmax, hN]
      nlinarith [le_max_left y (shrinkRate / 8)]
    rw [div_le_one hm]
    linarith
  · have hy : max y (shrinkRate / 8) = y := max_eq_left (by linarith)
    rw [growFactor, hy, ← hN]
    have hy0 : 0 < y := by linarith
    set Q := (1 + N / y) / (9 / 4 - 5 / 4 * shrinkRate) with hQd
    have hQ : Q * y = (y + N) / (9 / 4 - 5 / 4 * shrinkRate) := by
      rw [hQd]; field_simp
    have hQ1 : 1 ≤ Q := by
      rw [hQd, le_div_iff₀ hm, one_mul]
      have : 5 / 4 - 5 / 4 * shrinkRate ≤ N / y := by
        rw [le_div_iff₀ hy0, hN]; nlinarith
      linarith
    have hQ2 : Q ≤ 1 / shrinkRate := by
      rw [hQd, div_le_iff₀ hm, show 1 / shrinkRate * (9 / 4 - 5 / 4 * shrinkRate) =
        1 + 4 * N / shrinkRate by rw [hN]; field_simp; ring]
      have : N / y ≤ 4 * N / shrinkRate := by
        rw [div_le_div_iff₀ hy0 h0]; nlinarith
      linarith
    rw [min_eq_right hQ2, max_eq_right hQ1, hQ]

theorem factors_inverse {t : ℝ} (ht : 0 ≤ t) :
    growFactor (shrinkFactor t * t) * shrinkFactor t = 1 ∧
      shrinkFactor (growFactor t * t) * growFactor t = 1 ∧
      (t < 9 / 20 → shrinkFactor t * t < 9 / 20 ∧ growFactor t * t < 9 / 20) := by
  have h0 := shrinkRate_pos
  have h1 := shrinkRate_small.2.1
  have hm : 0 < 9 / 4 - 5 / 4 * shrinkRate := by linarith
  set N := 9 / 20 * (5 / 4 - 5 / 4 * shrinkRate) with hN
  obtain ⟨s1, s2, s3⟩ := shrinkFactor_cases t
  obtain ⟨g1, g2, g3⟩ := growFactor_cases t
  refine ⟨?_, ?_, fun hlt => ⟨?_, ?_⟩⟩
  · rcases le_or_gt t (1 / 4) with h | h
    · rw [s1 h, (growFactor_cases _).1 (by nlinarith)]
      field_simp
    rcases le_or_gt (9 / 20) t with h' | h'
    · rw [s2 h', one_mul, (growFactor_cases t).2.1 h', one_mul]
    have e := s3 h.le h'.le
    rw [← hN] at e
    have ey := (growFactor_cases (shrinkFactor t * t)).2.2 (by rw [e, hN]; nlinarith)
      (by rw [e, hN]; nlinarith)
    have key : growFactor (shrinkFactor t * t) * shrinkFactor t * t = t := by
      rw [mul_assoc, ey, ← hN, e, sub_add_cancel, mul_div_cancel_left₀ _ hm.ne']
    nlinarith
  · rcases le_or_gt t (shrinkRate / 4) with h | h
    · rw [g1 h, (shrinkFactor_cases _).1 (by rw [div_mul_eq_mul_div, div_le_iff₀ h0]; linarith)]
      field_simp
    rcases le_or_gt (9 / 20) t with h' | h'
    · rw [g2 h', one_mul, (shrinkFactor_cases t).2.1 h', one_mul]
    have e := g3 h.le h'.le
    rw [← hN] at e
    have ey := (shrinkFactor_cases (growFactor t * t)).2.2
      (by rw [e, le_div_iff₀ hm, hN]; nlinarith) (by rw [e, div_le_iff₀ hm, hN]; nlinarith)
    have key : shrinkFactor (growFactor t * t) * growFactor t * t = t := by
      rw [mul_assoc, ey, ← hN, e, mul_div_cancel₀ _ hm.ne']
      ring
    nlinarith
  · rcases le_or_gt t (1 / 4) with h | h
    · rw [s1 h]; nlinarith
    · rw [s3 h.le hlt.le]; nlinarith
  · rcases le_or_gt t (shrinkRate / 4) with h | h
    · rw [g1 h, div_mul_eq_mul_div, div_lt_iff₀ h0]; nlinarith
    · rw [g3 h.le hlt.le, div_lt_iff₀ hm]; nlinarith

theorem factors_nonneg (t : ℝ) : 0 ≤ shrinkFactor t ∧ 0 ≤ growFactor t :=
  ⟨le_min zero_le_one (le_max_of_le_left shrinkRate_pos.le), le_max_of_le_left zero_le_one⟩

theorem continuous_shrinkFactor : Continuous shrinkFactor := by
  unfold shrinkFactor
  refine continuous_const.min (continuous_const.max (continuous_const.sub
    (continuous_const.div (by fun_prop) fun t => ?_)))
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

theorem continuous_growFactor : Continuous growFactor := by
  have := shrinkRate_pos
  unfold growFactor
  refine continuous_const.max (continuous_const.min ((continuous_const.add
    (continuous_const.div (by fun_prop) fun t => ?_)).div_const _))
  exact (lt_of_lt_of_le (by linarith) (le_max_right _ _)).ne'

/-- The shrinking about all centres of squares. -/
def shrink : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := radialMap shrinkFactor
  invFun := radialMap growFactor
  left_inv := radialMap_leftInverse (fun t => (shrinkFactor_cases t).2.1)
    (fun t => (growFactor_cases t).2.1) (fun t _ => (factors_nonneg t).1)
    (fun _ h h' => ((factors_inverse h).2.2 h').1) fun _ h => (factors_inverse h).1
  right_inv := radialMap_leftInverse (fun t => (growFactor_cases t).2.1)
    (fun t => (shrinkFactor_cases t).2.1) (fun t _ => (factors_nonneg t).2)
    (fun _ h h' => ((factors_inverse h).2.2 h').2) fun _ h => (factors_inverse h).2.1
  continuous_toFun := continuous_radialMap continuous_shrinkFactor
    fun t => (shrinkFactor_cases t).2.1
  continuous_invFun := continuous_radialMap continuous_growFactor
    fun t => (growFactor_cases t).2.1

theorem shrink_add (x : ℝ × ℝ) (i j : ℤ) :
    shrink (x + (2 * (i : ℝ), (j : ℝ))) = shrink x + (2 * (i : ℝ), (j : ℝ)) := by
  have := radialMap_add shrinkFactor x (2 * i) j
  push_cast at this
  exact this

theorem radialMap_fixed (c : ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ squareCentres) :
    radialMap c x = x := by
  obtain ⟨k, n, rfl⟩ := hx
  have h : ∀ m : ℤ, Int.fract ((m : ℝ) + 1 / 2) = 1 / 2 := fun m => by
    rw [Int.fract_intCast_add, Int.fract_eq_self]; norm_num
  simp only [radialMap, h, sub_self]
  simp

theorem shrink_mem_iff (x : ℝ × ℝ) : shrink x ∈ squareCentres ↔ x ∈ squareCentres := by
  constructor <;> intro h
  · have : shrink.symm (shrink x) = shrink x := radialMap_fixed growFactor h
    rw [shrink.symm_apply_apply] at this
    rwa [this]
  · show radialMap shrinkFactor x ∈ _
    rwa [radialMap_fixed _ h]

theorem radialMap_level (c : ℝ → ℝ) (h1 : ∀ t, 9 / 20 ≤ t → c t = 1) {x : ℝ × ℝ} {n : ℤ}
    (hx : x.2 = n) : radialMap c x = x := by
  have h := (abs_offset_le x).2
  rw [hx, Int.fract_intCast, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  simp [radialMap, h1 ‖offset x‖ (by linarith)]

theorem shrink_level_iff (x : ℝ × ℝ) : (∃ n : ℤ, (shrink x).2 = n) ↔ ∃ n : ℤ, x.2 = n := by
  constructor
  · rintro ⟨n, hn⟩
    have : shrink.symm (shrink x) = shrink x :=
      radialMap_level growFactor (fun t => (growFactor_cases t).2.1) hn
    rw [shrink.symm_apply_apply] at this
    exact ⟨n, by rwa [this]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    show (radialMap shrinkFactor x).2 = n
    rwa [radialMap_level _ (fun t => (shrinkFactor_cases t).2.1) hn]

theorem shrink_apply (m n : ℤ) {a b : ℝ} (h : ‖(⟨a, b⟩ : ℂ)‖ ≤ 1 / 4) :
    shrink ((m : ℝ) + 1 / 2 + a, (n : ℝ) + 1 / 2 + b) =
      ((m : ℝ) + 1 / 2 + shrinkRate * a, (n : ℝ) + 1 / 2 + shrinkRate * b) := by
  have ha : |a| ≤ ‖(⟨a, b⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨a, b⟩
  have hb : |b| ≤ ‖(⟨a, b⟩ : ℂ)‖ := Complex.abs_im_le_norm ⟨a, b⟩
  show radialMap shrinkFactor _ = _
  rw [radialMap_apply _ m n (by linarith) (by linarith), (shrinkFactor_cases _).1 h]

/-! ### The band -/

/-- The unit vector of a number, where it has one. -/
def unitOf (z : ℂ) : Circle :=
  if h : z = 0 then 1 else Circle.ofNonzero ⟨z, h⟩

theorem coe_unitOf {z : ℂ} (h : z ≠ 0) : (unitOf z : ℂ) = z / ‖z‖ := by
  rw [unitOf, dif_neg h]; rfl

theorem linearPart_ne_zero (u : Circle) : linearPart (u : ℂ) ≠ 0 :=
  linearPart.map_eq_zero_iff.not.2 u.coe_ne_zero

/-- The distance of a band point before the hole was opened. -/
def cuffDistance (p : Circle × ℝ) : ℝ :=
  shrinkRate * |p.2| / 4 * ‖linearPart (p.1 : ℂ)‖

/-- The point of the plane under a band point. -/
def cuffPlane (p : Circle × ℝ) : ℂ :=
  1 / 2 + (widen (cuffDistance p) : ℂ) * (unitOf (linearPart (p.1 : ℂ)) : ℂ)

/-- Its coordinates on the surface. -/
def cuffPoint (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(cuffPlane p).re, (cuffPlane p).im, Real.sign p.2 * Real.sqrt (prof (cuffPlane p))]

/-- The band. -/
def cuff (p : Circle × ℝ) : Surface.standard 2 :=
  haveI := Classical.propDecidable (cuffPoint p ∈ Surface.standard 2)
  if h : cuffPoint p ∈ Surface.standard 2 then ⟨_, h⟩ else outerLoop 1

theorem cuffDistance_nonneg (p : Circle × ℝ) : 0 ≤ cuffDistance p := by
  have := shrinkRate_pos
  unfold cuffDistance
  positivity

theorem cuffDistance_lt {p : Circle × ℝ} (hp : |p.2| < 1) : cuffDistance p < 1 / 32 := by
  obtain ⟨-, -, h⟩ := shrinkRate_small
  have h0 := shrinkRate_pos
  have hu := (linearPart : ℂ →L[ℝ] ℂ).le_opNorm (p.1 : ℂ)
  rw [Circle.norm_coe, mul_one] at hu
  unfold cuffDistance
  calc shrinkRate * |p.2| / 4 * ‖linearPart (p.1 : ℂ)‖
      ≤ shrinkRate * 1 / 4 * ‖(linearPart : ℂ →L[ℝ] ℂ)‖ := by gcongr; exact hu
    _ < 1 / 32 := by nlinarith

theorem norm_cuffPlane_sub (p : Circle × ℝ) :
    ‖cuffPlane p - 1 / 2‖ = widen (cuffDistance p) := by
  rw [cuffPlane, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ widen (cuffDistance p) from
      (cuffDistance_nonneg p).trans (le_max_left _ _))]

theorem cuff_spec {p : Circle × ℝ} (hp : |p.2| < 1) :
    ‖cuffPlane p - 1 / 2‖ < 1 / 4 ∧ 0 ≤ prof (cuffPlane p) ∧
      (prof (cuffPlane p) = 0 ↔ p.2 = 0) ∧
      (cuff p : EuclideanSpace ℝ (Fin 3)) = cuffPoint p := by
  have hn := norm_cuffPlane_sub p
  have hlt : ‖cuffPlane p - 1 / 2‖ < 1 / 4 := hn ▸ widen_lt (by linarith [cuffDistance_lt hp])
  have hge : 1 / 6 ≤ ‖cuffPlane p - 1 / 2‖ := by
    rw [hn]; exact le_trans (by linarith [cuffDistance_nonneg p]) (le_max_right _ _)
  obtain ⟨b1, b2, -⟩ := bounds_of_near hlt
  have hp0 : 0 ≤ prof (cuffPlane p) :=
    prof_nonneg_of (x := (cuffPlane p).re) (y := (cuffPlane p).im) (by linarith) b2.le
      (by rw [← sq_norm_sub_half]; nlinarith)
  have hiff : prof (cuffPlane p) = 0 ↔ p.2 = 0 := by
    constructor
    · intro h
      by_contra h'
      have hd : 0 < cuffDistance p := by
        have := shrinkRate_pos
        have := norm_pos_iff.2 (linearPart_ne_zero p.1)
        have := abs_pos.2 h'
        unfold cuffDistance
        positivity
      have h6 : 1 / 6 < ‖cuffPlane p - 1 / 2‖ := hn ▸ widen_gt hd
      have := (prof_pos_iff _).2 ⟨b1, b2, by rw [← sq_norm_sub_half]; nlinarith⟩
      linarith
    · intro h
      have h6 : ‖cuffPlane p - 1 / 2‖ = 1 / 6 := by
        rw [hn, cuffDistance, h]; norm_num [widen]
      unfold prof
      rw [show ((cuffPlane p).re - 1 / 2) ^ 2 + (cuffPlane p).im ^ 2 = 1 / 36 by
        rw [← sq_norm_sub_half, h6]; norm_num]
      ring
  refine ⟨hlt, hp0, hiff, ?_⟩
  have hmem : cuffPoint p ∈ Surface.standard 2 := by
    rw [mem_iff]
    show (Real.sign p.2 * Real.sqrt (prof (cuffPlane p))) ^ 2 = prof (cuffPlane p)
    rw [mul_pow, Real.sq_sqrt hp0]
    rcases eq_or_ne p.2 0 with h | h
    · rw [hiff.2 h, mul_zero]
    · rcases Real.sign_apply_eq_of_ne_zero _ h with h | h <;> rw [h] <;> norm_num
  rw [cuff, dif_pos hmem]

theorem proj_cuff {p : Circle × ℝ} (hp : |p.2| < 1) : proj (cuff p) = cuffPlane p := by
  apply Complex.ext
  · show (cuff p : EuclideanSpace ℝ (Fin 3)) 0 = _
    rw [(cuff_spec hp).2.2.2]; rfl
  · show (cuff p : EuclideanSpace ℝ (Fin 3)) 1 = _
    rw [(cuff_spec hp).2.2.2]; rfl

theorem continuousOn_cuff : ContinuousOn cuff {p | |p.2| < 1} := by
  have hL : Continuous fun p : Circle × ℝ => linearPart (p.1 : ℂ) :=
    linearPart.continuous.comp (by fun_prop)
  have hu : Continuous fun p : Circle × ℝ => (unitOf (linearPart (p.1 : ℂ)) : ℂ) := by
    simp only [fun p : Circle × ℝ => coe_unitOf (linearPart_ne_zero p.1)]
    exact hL.div (Complex.continuous_ofReal.comp hL.norm) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (linearPart_ne_zero p.1))
  have hP : Continuous cuffPlane := by
    unfold cuffPlane cuffDistance widen
    exact continuous_const.add ((by fun_prop : Continuous _).mul hu)
  have hs : ContinuousOn (fun p : Circle × ℝ => Real.sign p.2 * Real.sqrt (prof (cuffPlane p)))
      {p | |p.2| < 1} := by
    intro p hp
    have hq : ContinuousAt (fun q => Real.sqrt (prof (cuffPlane q))) p :=
      ((Real.continuous_sqrt.comp continuous_prof).comp hP).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact ((continuousAt_const (y := (-1 : ℝ))).congr
        ((continuous_snd.continuousAt.eventually_lt continuousAt_const h).mono fun q hq =>
          (Real.sign_of_neg hq).symm)).mul hq
    · have hz : Real.sqrt (prof (cuffPlane p)) = 0 := by
        rw [(cuff_spec hp).2.2.1.2 h, Real.sqrt_zero]
      have hq' := hq.tendsto
      rw [hz] at hq'
      show Tendsto _ _ (𝓝 (_ * Real.sqrt (prof (cuffPlane p))))
      rw [hz, mul_zero]
      refine squeeze_zero_norm (fun q => ?_) hq'
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_
      rcases Real.sign_apply_eq q.2 with h | h | h <;> simp [h]
    · exact ((continuousAt_const (y := (1 : ℝ))).congr
        ((continuousAt_const.eventually_lt continuous_snd.continuousAt h).mono fun q hq =>
          (Real.sign_of_pos hq).symm)).mul hq
  have hpt : ContinuousOn cuffPoint {p | |p.2| < 1} := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · simpa [Function.comp_def] using (Complex.continuous_re.comp hP).continuousOn
    · simpa [Function.comp_def] using (Complex.continuous_im.comp hP).continuousOn
    · simpa using hs
  exact IsInducing.subtypeVal.continuousOn_iff.2 (hpt.congr fun p hp => (cuff_spec hp).2.2.2)

/-- The band coordinates of a point near the right hole. -/
def cuffInv (q : Surface.standard 2) : Circle × ℝ :=
  let d : ℂ := (proj q - 1 / 2) / (‖proj q - 1 / 2‖ : ℂ)
  (unitOf (linearPart.symm d), Real.sign ((q : EuclideanSpace ℝ (Fin 3)) 2) *
    (4 / shrinkRate * holeDistance q * ‖linearPart.symm d‖))

/-- The part of the surface the band fills. -/
def cuffRegion : Set (Surface.standard 2) :=
  {q | ‖proj q - 1 / 2‖ < 1 / 4 ∧ |(cuffInv q).2| < 1}

theorem cuffInv_cuff {p : Circle × ℝ} (hp : |p.2| < 1) : cuffInv (cuff p) = p := by
  obtain ⟨-, -, hiff, hc⟩ := cuff_spec hp
  have h0 := shrinkRate_pos
  have hw0 : 0 < widen (cuffDistance p) :=
    lt_of_lt_of_le (by linarith [cuffDistance_nonneg p]) (le_max_right _ _)
  have hd : (proj (cuff p) - 1 / 2) / (‖proj (cuff p) - 1 / 2‖ : ℂ) =
      (unitOf (linearPart (p.1 : ℂ)) : ℂ) := by
    rw [proj_cuff hp, norm_cuffPlane_sub, cuffPlane, add_sub_cancel_left, mul_div_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hw0.ne')]
  set a := ‖linearPart (p.1 : ℂ)‖
  have ha : 0 < a := norm_pos_iff.2 (linearPart_ne_zero p.1)
  have hsym : linearPart.symm (unitOf (linearPart (p.1 : ℂ)) : ℂ) = (a⁻¹ : ℝ) • (p.1 : ℂ) := by
    rw [coe_unitOf (linearPart_ne_zero p.1), show linearPart (p.1 : ℂ) / (a : ℂ) =
      (a⁻¹ : ℝ) • linearPart (p.1 : ℂ) by rw [Complex.real_smul]; push_cast; ring, map_smul,
      linearPart.symm_apply_apply]
  have hdist : holeDistance (cuff p) = cuffDistance p := by
    rw [holeDistance, proj_cuff hp, norm_cuffPlane_sub, widen,
      max_eq_right (by linarith [cuffDistance_lt hp]),
      min_eq_right (by linarith [cuffDistance_lt hp])]
    ring
  have hn : ‖(a⁻¹ : ℝ) • (p.1 : ℂ)‖ = a⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), Circle.norm_coe, mul_one]
  refine Prod.ext ?_ ?_
  · show unitOf (linearPart.symm _) = p.1
    rw [hd, hsym]
    refine Circle.ext ?_
    rw [coe_unitOf (smul_ne_zero (inv_ne_zero ha.ne') p.1.coe_ne_zero), hn, Complex.real_smul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (inv_ne_zero ha.ne'))
  · show Real.sign ((cuff p : EuclideanSpace ℝ (Fin 3)) 2) * _ = p.2
    rw [hc, hd, hsym, hn, hdist]
    show Real.sign (Real.sign p.2 * Real.sqrt (prof (cuffPlane p))) * _ = p.2
    have e : 4 / shrinkRate * cuffDistance p * a⁻¹ = |p.2| := by
      show 4 / shrinkRate * (shrinkRate * |p.2| / 4 * a) * a⁻¹ = |p.2|
      field_simp
    rw [e]
    rcases lt_trichotomy p.2 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg, abs_of_neg h]
      · ring
      · have := Real.sqrt_pos.2 ((cuff_spec hp).2.1.lt_of_ne fun e => h.ne (hiff.1 e.symm))
        linarith
    · rw [h]; simp
    · rw [Real.sign_of_pos h, one_mul, Real.sign_of_pos
        (Real.sqrt_pos.2 ((cuff_spec hp).2.1.lt_of_ne fun e => h.ne' (hiff.1 e.symm))),
        abs_of_pos h, one_mul]

theorem cuff_mem_region {p : Circle × ℝ} (hp : |p.2| < 1) : cuff p ∈ cuffRegion :=
  ⟨by rw [proj_cuff hp]; exact (cuff_spec hp).1, by rwa [cuffInv_cuff hp]⟩

theorem sixth_le_norm (q : Surface.standard 2) : 1 / 6 ≤ ‖proj q - 1 / 2‖ := by
  have h : 1 / 36 ≤ ‖proj q - 1 / 2‖ ^ 2 := by
    rw [sq_norm_sub_half]; exact (sheet_bounds q).2.2
  nlinarith [norm_nonneg (proj q - 1 / 2)]

theorem height_zero_iff {q : Surface.standard 2} (h : ‖proj q - 1 / 2‖ < 1 / 4) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 ↔ ‖proj q - 1 / 2‖ = 1 / 6 := by
  rw [← pow_eq_zero_iff two_ne_zero, sq_height]
  obtain ⟨b1, b2, -⟩ := bounds_of_near h
  constructor
  · intro h0
    by_contra h6
    have := (prof_pos_iff _).2 ⟨b1, b2, by
      rw [← sq_norm_sub_half]; nlinarith [(sixth_le_norm q).lt_of_ne' h6]⟩
    linarith
  · intro h6
    unfold prof
    rw [show ((proj q).re - 1 / 2) ^ 2 + (proj q).im ^ 2 = 1 / 36 by
      rw [← sq_norm_sub_half, h6]; norm_num]
    ring

theorem cuff_cuffInv {q : Surface.standard 2} (hq : q ∈ cuffRegion) : cuff (cuffInv q) = q := by
  obtain ⟨hnear, hlt⟩ := hq
  obtain ⟨-, -, -, hc⟩ := cuff_spec hlt
  set w := proj q
  set t := ‖w - 1 / 2‖
  have h6 : 1 / 6 ≤ t := sixth_le_norm q
  have h0 := shrinkRate_pos
  set d : ℂ := (w - 1 / 2) / (t : ℂ)
  have hd : ‖d‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (by linarith : t ≠ 0)]
  set e := linearPart.symm d
  have he : e ≠ 0 := linearPart.symm.map_eq_zero_iff.not.2 (norm_ne_zero_iff.1 (by rw [hd]; norm_num))
  have hne : 0 < ‖e‖ := norm_pos_iff.2 he
  have hLu : linearPart (unitOf e : ℂ) = (‖e‖⁻¹ : ℝ) • d := by
    rw [coe_unitOf he, show e / (‖e‖ : ℂ) = (‖e‖⁻¹ : ℝ) • e by
      rw [Complex.real_smul]; push_cast; ring, map_smul, linearPart.apply_symm_apply]
  have hhd : holeDistance q = 3 * t - 1 / 2 := min_eq_right (by linarith)
  have hzero := height_zero_iff hnear
  have hinv : cuffInv q = (unitOf e, Real.sign ((q : EuclideanSpace ℝ (Fin 3)) 2) *
      (4 / shrinkRate * holeDistance q * ‖e‖)) := rfl
  have hdist : cuffDistance (cuffInv q) = 3 * t - 1 / 2 := by
    rw [hinv]
    show shrinkRate * |_| / 4 * ‖linearPart (unitOf e : ℂ)‖ = _
    rw [hLu, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hne.le), hd, mul_one, abs_mul]
    rcases eq_or_ne ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h
    · have ht : t = 1 / 6 := hzero.1 h
      rw [h, Real.sign_zero, abs_zero, ht]; norm_num
    · have h3 : 0 ≤ 3 * t - 1 / 2 := by linarith
      have hK : 0 ≤ 4 / shrinkRate * (3 * t - 1 / 2) * ‖e‖ :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) h0.le) h3) hne.le
      rw [hhd, abs_of_nonneg hK]
      rcases Real.sign_apply_eq_of_ne_zero _ h with h' | h' <;>
      · rw [h']
        norm_num
        field_simp
  have hplane : cuffPlane (cuffInv q) = w := by
    rw [cuffPlane, hdist, hinv, widen, max_eq_right (by linarith), coe_unitOf]
    · rw [hLu, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hne.le), hd, mul_one, Complex.real_smul,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (inv_ne_zero hne.ne')),
        show (1 / 6 + (3 * t - 1 / 2) / 3 : ℝ) = t by ring,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith : t ≠ 0)), add_sub_cancel]
    · exact linearPart_ne_zero _
  refine Subtype.ext (hc.trans (vec3_ext ?_ ?_ ?_))
  · show (cuffPlane (cuffInv q)).re = _
    rw [hplane]; rfl
  · show (cuffPlane (cuffInv q)).im = _
    rw [hplane]; rfl
  · show Real.sign (cuffInv q).2 * Real.sqrt (prof (cuffPlane (cuffInv q))) = _
    rw [hplane, ← sq_height, Real.sqrt_sq_eq_abs, hinv]
    rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
    · have : 0 < 4 / shrinkRate * holeDistance q * ‖e‖ := by
        rw [hhd]
        have := h6.lt_of_ne' fun h' => h.ne (hzero.2 h')
        have : 0 < 3 * t - 1 / 2 := by linarith
        positivity
      rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith), abs_of_neg h]
      ring
    · rw [h]; simp
    · have : 0 < 4 / shrinkRate * holeDistance q * ‖e‖ := by
        rw [hhd]
        have := h6.lt_of_ne' fun h' => h.ne' (hzero.2 h')
        have : 0 < 3 * t - 1 / 2 := by linarith
        positivity
      rw [Real.sign_of_pos h, one_mul, Real.sign_of_pos this, abs_of_pos h, one_mul]

theorem continuousOn_cuffInv : ContinuousOn cuffInv {q | ‖proj q - 1 / 2‖ < 1 / 4} := by
  have hne : ∀ q : Surface.standard 2, (‖proj q - 1 / 2‖ : ℂ) ≠ 0 := fun q =>
    Complex.ofReal_ne_zero.2 (by linarith [sixth_le_norm q])
  have hp := continuous_proj
  have he : Continuous fun q : Surface.standard 2 =>
      linearPart.symm ((proj q - 1 / 2) / (‖proj q - 1 / 2‖ : ℂ)) :=
    linearPart.symm.continuous.comp
      ((by fun_prop : Continuous fun q : Surface.standard 2 => proj q - 1 / 2).div (by fun_prop) hne)
  have he0 : ∀ q : Surface.standard 2,
      linearPart.symm ((proj q - 1 / 2) / (‖proj q - 1 / 2‖ : ℂ)) ≠ 0 := fun q =>
    linearPart.symm.map_eq_zero_iff.not.2 (div_ne_zero (fun h => by
      have := sixth_le_norm q; rw [h, norm_zero] at this; linarith) (hne q))
  refine ContinuousOn.prodMk ?_ ?_
  · refine Continuous.continuousOn ?_
    simp only [unitOf, dif_neg (he0 _)]
    exact Circle.ofNonzero.continuous.comp (he.subtype_mk _)
  · intro q hq
    have hh : Continuous fun q : Surface.standard 2 => 4 / shrinkRate * holeDistance q *
        ‖linearPart.symm ((proj q - 1 / 2) / (‖proj q - 1 / 2‖ : ℂ))‖ := by
      unfold holeDistance
      exact (by fun_prop : Continuous _).mul he.norm
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
    · exact ((continuousAt_const (y := (-1 : ℝ))).congr
        ((continuous_height.continuousAt.eventually_lt continuousAt_const h).mono fun q hq =>
          (Real.sign_of_neg hq).symm)).mul hh.continuousAt
    · have hz : holeDistance q = 0 := by
        rw [holeDistance, (height_zero_iff hq).1 h]; norm_num
      have hq' := hh.continuousAt.tendsto (x := q)
      rw [hz, mul_zero, zero_mul] at hq'
      show Tendsto _ _ (𝓝 (Real.sign _ * (4 / shrinkRate * holeDistance q * _)))
      rw [hz, mul_zero, zero_mul, mul_zero]
      have hn := hq'.norm
      rw [norm_zero] at hn
      refine squeeze_zero_norm (fun p => ?_) hn
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rcases Real.sign_apply_eq ((p : EuclideanSpace ℝ (Fin 3)) 2) with h | h | h <;> simp [h]
    · exact ((continuousAt_const (y := (1 : ℝ))).congr
        ((continuousAt_const.eventually_lt continuous_height.continuousAt h).mono fun q hq =>
          (Real.sign_of_pos hq).symm)).mul hh.continuousAt

theorem isOpen_image_cuff {U : Set (Circle × ℝ)} (hU : U ⊆ {p | |p.2| < 1}) (hUo : IsOpen U) :
    IsOpen (cuff '' U) := by
  have h := continuousOn_cuffInv.isOpen_inter_preimage
    (isOpen_lt (((continuous_proj.sub continuous_const).norm)) continuous_const) hUo
  convert h using 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(cuff_mem_region (hU hp)).1, by rwa [mem_preimage, cuffInv_cuff (hU hp)]⟩
  · rintro ⟨hq, hqU⟩
    exact ⟨_, hqU, cuff_cuffInv ⟨hq, hU hqU⟩⟩

theorem range_cuff_middle : range (fun u => cuff (u, 0)) = range (holeLoop 2 1) := by
  have h1 : |(0 : ℝ)| < 1 := by norm_num
  ext q
  rw [mem_range_holeLoop_iff, Surface.GenusTwo.holeCentre_one]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨hlt, -, hiff, hc⟩ := cuff_spec (p := (u, 0)) h1
    have h := height_zero_iff (q := cuff (u, 0)) (by rwa [proj_cuff h1])
    have hz : (cuff (u, 0) : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      rw [hc]; simp [cuffPoint]
    refine ⟨hz, ?_⟩
    have h6 := h.1 hz
    have := sq_norm_sub_half (proj (cuff (u, 0)))
    rw [h6] at this
    simp only [proj] at this
    linarith
  · rintro ⟨hz, h⟩
    have h' : ‖proj q - 1 / 2‖ ^ 2 = (1 / 6) ^ 2 := by
      rw [sq_norm_sub_half]; simp only [proj]; linarith
    have h6 : ‖proj q - 1 / 2‖ = 1 / 6 :=
      (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h'
    have hreg : q ∈ cuffRegion := by
      refine ⟨by rw [h6]; norm_num, ?_⟩
      show |Real.sign _ * _| < 1
      rw [hz, Real.sign_zero, zero_mul, abs_zero]; exact one_pos
    refine ⟨(cuffInv q).1, ?_⟩
    have h2 : (cuffInv q).2 = 0 := by
      show Real.sign _ * _ = 0
      rw [hz, Real.sign_zero, zero_mul]
    conv_rhs => rw [← cuff_cuffInv hreg]
    rw [← h2]

theorem cuff_eq_unroll (u : Circle) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (cuff (u, s) = unroll (shrink (((0 : ℤ) : ℝ) + 1 / 2 + s / 4 * (u : ℂ).re,
        ((0 : ℤ) : ℝ) + 1 / 2 + s / 4 * (u : ℂ).im))) ∧
      cuff (u, -s) = unroll (shrink (((1 : ℤ) : ℝ) + 1 / 2 + s / 4 * (u : ℂ).re,
        ((0 : ℤ) : ℝ) + 1 / 2 + s / 4 * -(u : ℂ).im)) := by
  obtain ⟨-, hr14, hfix, -, hlin⟩ := straightening_spec
  have h0 := shrinkRate_pos
  obtain ⟨hsr, hs32, -⟩ := shrinkRate_small
  set z : ℂ := ((shrinkRate * s / 4 : ℝ) : ℂ) * u
  have hzn : ‖z‖ = shrinkRate * s / 4 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg h0.le hs.1.le) (by norm_num))]
  have hzr : ‖z‖ ≤ linearRadius := by rw [hzn]; nlinarith [hs.2]
  have hzre : z.re = shrinkRate * (s / 4 * (u : ℂ).re) := by simp [z]; ring
  have hzim : z.im = shrinkRate * (s / 4 * (u : ℂ).im) := by simp [z]; ring
  have hz4 : |z.re| < 1 / 4 := (Complex.abs_re_le_norm z).trans_lt (by rw [hzn]; nlinarith [hs.2])
  have hsmall : ∀ a b : ℝ, a ^ 2 = (u : ℂ).re ^ 2 → b ^ 2 = (u : ℂ).im ^ 2 →
      ‖(⟨s / 4 * a, s / 4 * b⟩ : ℂ)‖ ≤ 1 / 4 := fun a b ha hb => by
    have : ‖(⟨s / 4 * a, s / 4 * b⟩ : ℂ)‖ ^ 2 = (s / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination (s / 4) ^ 2 * ha + (s / 4) ^ 2 * hb + (s / 4) ^ 2 * re_sq_add_im_sq u
    nlinarith [norm_nonneg (⟨s / 4 * a, s / 4 * b⟩ : ℂ), hs.1, hs.2]
  have hLz : linearPart z = ((shrinkRate * s / 4 : ℝ) : ℂ) * linearPart (u : ℂ) := by
    simp only [z, ← Complex.real_smul, map_smul]
  have hLn : ‖linearPart z‖ = cuffDistance (u, s) := by
    rw [hLz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg h0.le hs.1.le) (by norm_num))]
    simp [cuffDistance, abs_of_pos hs.1]
  have habs : |(u, s).2| < 1 := by
    show |s| < 1
    rw [abs_of_pos hs.1]; exact hs.2
  have habs' : |(u, -s).2| < 1 := by
    show |-s| < 1
    rw [abs_neg, abs_of_pos hs.1]; exact hs.2
  have hLlt : ‖linearPart z‖ < 1 / 32 := hLn ▸ cuffDistance_lt habs
  have hL0 : linearPart z ≠ 0 := linearPart.map_eq_zero_iff.not.2 (norm_ne_zero_iff.1 (by
    rw [hzn]; exact (div_pos (mul_pos h0 hs.1) (by norm_num)).ne'))
  have hplane : ∀ p : Circle × ℝ, p.1 = u → |p.2| = s →
      openHole (1 / 2 + linearPart z) = cuffPlane p := by
    rintro ⟨p1, p2⟩ rfl hp2
    have hcd : cuffDistance (p1, p2) = cuffDistance (p1, s) := by
      simp only [cuffDistance] at hp2 ⊢
      rw [hp2, abs_of_pos hs.1]
    rw [openHole, add_sub_cancel_left, hLn, cuffPlane, hcd, coe_unitOf (linearPart_ne_zero p1),
      hLz]
    have : (cuffDistance (p1, s) : ℝ) = shrinkRate * s / 4 * ‖linearPart (p1 : ℂ)‖ := by
      simp [cuffDistance, abs_of_pos hs.1]
    have hn0 : (‖linearPart (p1 : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (linearPart_ne_zero p1))
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
    have hk0 : (shrinkRate : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    rw [this]
    push_cast
    field_simp
  constructor
  · rw [shrink_apply 0 0 (hsmall _ _ rfl rfl), ← hzre, ← hzim]
    push_cast
    simp only [zero_add]
    obtain ⟨a1, a2⟩ := abs_lt.1 hz4
    have hsin : 0 < Real.sin (π * (1 / 2 + z.re)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hA : annulusPoint (1 / 2 + z.re, 1 / 2 + z.im) = 1 / 2 + linearPart z := by
      rw [annulusPoint, if_pos hsin.le, hlin z hzr]
    have hne : annulusPoint (1 / 2 + z.re, 1 / 2 + z.im) ≠ 1 / 2 := by
      rw [hA]; simpa using hL0
    refine Subtype.ext ?_
    rw [coe_unroll hne, (cuff_spec habs).2.2.2, point, cuffPoint, planePoint, hA,
      hplane (u, s) rfl (abs_of_pos hs.1), Real.sign_of_pos hsin, Real.sign_of_pos hs.1]
  · rw [shrink_apply 1 0 (hsmall _ _ rfl (neg_sq _)), ← hzre,
      show shrinkRate * (s / 4 * -(u : ℂ).im) = -z.im by rw [hzim]; ring]
    push_cast
    simp only [zero_add]
    obtain ⟨a1, a2⟩ := abs_lt.1 hz4
    have hsin : Real.sin (π * (1 + 1 / 2 + z.re)) < 0 := by
      rw [show π * (1 + 1 / 2 + z.re) = π * (1 / 2 + z.re) + π by ring, Real.sin_add_pi]
      exact neg_neg_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    have hray : rayPoint (1 + 1 / 2 + z.re, 1 / 2 + -z.im) =
        rayPoint (1 / 2 + (-z).re, 1 / 2 + (-z).im) := by
      have hl : level (1 + 1 / 2 + z.re) = level (1 / 2 + (-z).re) := level_eq_of_cos (by
        rw [Complex.neg_re, show π * (1 / 2 + -z.re) = π / 2 - π * z.re by ring,
          show π * (1 + 1 / 2 + z.re) = π * z.re + π / 2 + π by ring, Real.cos_add_pi,
          Real.cos_add_pi_div_two, neg_neg, Real.cos_pi_div_two_sub])
      simp only [rayPoint, radius, hl, Complex.neg_im]
    have hA : annulusPoint (1 + 1 / 2 + z.re, 1 / 2 + -z.im) = 1 / 2 + linearPart z := by
      rw [annulusPoint, if_neg (not_le.2 hsin), hray, hlin (-z) (by rwa [norm_neg]), map_neg,
        turn_of_near (by rw [add_sub_cancel_left, norm_neg]; linarith)]
      ring
    have hne : annulusPoint (1 + 1 / 2 + z.re, 1 / 2 + -z.im) ≠ 1 / 2 := by
      rw [hA]; simpa using hL0
    refine Subtype.ext ?_
    rw [coe_unroll hne, (cuff_spec habs').2.2.2, point, cuffPoint, planePoint, hA,
      hplane (u, -s) rfl (by rw [abs_neg, abs_of_pos hs.1]), Real.sign_of_neg hsin,
      Real.sign_of_neg (neg_neg_of_pos hs.1)]

/-- The unrolling after the shrinking. -/
def cuffedUnroll (x : ℝ × ℝ) : Surface.standard 2 :=
  unroll (shrink x)

theorem isCompact_image_cuffedUnroll {r : ℝ} (hr : 0 < r) :
    IsCompact (cuffedUnroll '' {z | ∀ h ∈ squareCentres, r ≤ dist z h}) := by
  show IsCompact ((fun x => unroll (shrink x)) '' _)
  rw [← image_image unroll shrink]
  refine isCompact_image_unroll_of_periodic (shrink.isClosedMap _ ?_) ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_biInter fun h _ => isClosed_le continuous_const (by fun_prop)
  · rintro _ ⟨z, hz, rfl⟩ h
    have := hz z ((shrink_mem_iff z).1 h)
    rw [dist_self] at this
    linarith
  · rintro _ ⟨z, hz, rfl⟩ i j
    refine ⟨z + (2 * (i : ℝ), (j : ℝ)), fun h hh => ?_, shrink_add z i j⟩
    have := hz (h + (2 * ((-i : ℤ) : ℝ), ((-j : ℤ) : ℝ))) ((squareCentres_add_iff h _ _).2 hh)
    rw [← dist_add_right z (h + _) (2 * (i : ℝ), (j : ℝ))] at this
    simpa [add_assoc, Prod.mk_zero_zero] using this

end GenusTwoUnroll

open GenusTwoUnroll in
/-- **The standard surface unrolled off the right hole, with its cuff.** -/
theorem exists_cuffed_unroll_standard :
    ∃ (Ψ : ℝ × ℝ → Surface.standard 2) (b : Circle × ℝ → Surface.standard 2),
      (ContinuousOn Ψ squareCentresᶜ ∧
        Ψ '' squareCentresᶜ = (range (holeLoop 2 1))ᶜ ∧
        (∀ z w, z ∉ squareCentres → w ∉ squareCentres →
          (Ψ z = Ψ w ↔ ∃ i j : ℤ, w = z + (2 * (i : ℝ), (j : ℝ)))) ∧
        (∀ U ⊆ squareCentresᶜ, IsOpen U → IsOpen (Ψ '' U)) ∧
        (∀ r, 0 < r → IsCompact (Ψ '' {z | ∀ h ∈ squareCentres, r ≤ dist z h})) ∧
        ∀ z ∉ squareCentres, (Ψ z ∈ axisSection (-1) (-2 / 3) ↔ ∃ n : ℤ, z.2 = n)) ∧
      ContinuousOn b {p | |p.2| < 1} ∧ InjOn b {p | |p.2| < 1} ∧
      (∀ U ⊆ {p : Circle × ℝ | |p.2| < 1}, IsOpen U → IsOpen (b '' U)) ∧
      range (fun u => b (u, 0)) = range (holeLoop 2 1) ∧
      (∀ u : Circle, ∀ s ∈ Ioo (0 : ℝ) 1,
        b (u, s) = Ψ (1 / 2 + s / 4 * (u : ℂ).re, 1 / 2 + s / 4 * (u : ℂ).im)) ∧
      ∀ u : Circle, ∀ s ∈ Ioo (-1 : ℝ) 0,
        b (u, s) = Ψ (3 / 2 + -s / 4 * (u : ℂ).re, 1 / 2 + -s / 4 * -(u : ℂ).im) := by
  have hpre : shrink '' squareCentresᶜ = squareCentresᶜ := by
    rw [shrink.image_eq_preimage_symm]
    ext x
    rw [mem_preimage, mem_compl_iff, mem_compl_iff, ← shrink_mem_iff (shrink.symm x),
      shrink.apply_symm_apply]
  refine ⟨cuffedUnroll, cuff, ⟨?_, ?_, fun z w hz hw => ?_, fun U hU hUo => ?_,
    fun r hr => isCompact_image_cuffedUnroll hr, fun z hz => ?_⟩, continuousOn_cuff,
    fun p hp q hq h => by rw [← cuffInv_cuff hp, h, cuffInv_cuff hq],
    fun U hU hUo => isOpen_image_cuff hU hUo, range_cuff_middle, fun u s hs => ?_,
    fun u s hs => ?_⟩
  · exact continuousOn_unroll.comp shrink.continuous.continuousOn fun x hx =>
      fun h => hx ((shrink_mem_iff x).1 h)
  · show (fun x => unroll (shrink x)) '' _ = _
    rw [← image_image unroll shrink, hpre, image_unroll]
  · rw [← shrink_mem_iff] at hz hw
    show unroll _ = unroll _ ↔ _
    rw [unroll_eq_iff hz hw]
    constructor <;> rintro ⟨i, j, h⟩ <;> refine ⟨i, j, ?_⟩
    · exact shrink.injective (by rw [h, shrink_add])
    · rw [h, shrink_add]
  · show IsOpen ((fun x => unroll (shrink x)) '' U)
    rw [← image_image unroll shrink]
    refine isOpen_image_unroll ?_ (shrink.isOpenMap _ hUo)
    exact (image_mono hU).trans hpre.subset
  · show unroll (shrink z) ∈ _ ↔ _
    rw [mem_section_iff (fun h => hz ((shrink_mem_iff z).1 h)), shrink_level_iff]
  · rw [(cuff_eq_unroll u hs).1, cuffedUnroll]
    norm_num
  · have h := (cuff_eq_unroll u (s := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    rw [neg_neg] at h
    rw [h, cuffedUnroll]
    norm_num

end Manifold3.SeifertIsotopy

end

/-
The diffeomorphisms of a model finger.
-/
import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.SimplyConnectedFour.Position.FingerModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The model finger by diffeomorphisms

In `ℂ × ℂ` the plane `x = 1, z = 0` is pushed by a translation along `x` supported in the box onto
the graph of the profile `fingerProfile`, which near `w = ±2` is `±w - 2`.  A second translation,
along `w` and fixed on `x = 0`, turns the two pieces of the graph at `x = 0` into fibres
`z = 0, w = ±2`.

## Main definitions

* `SimplyConnectedFour.Finger.fingerProfile`: the profile.

## Main results

* `SimplyConnectedFour.Finger.exists_push`: the push onto the graph.
* `SimplyConnectedFour.Finger.exists_shift`: the moves.
-/

open Set Real Manifold
open scoped ContDiff

noncomputable section

namespace SimplyConnectedFour.Finger

/-- One on `[-a, a]`, zero outside `(-b, b)`. -/
def plateau (a b t : ℝ) : ℝ :=
  smoothTransition ((b - t) / (b - a)) * smoothTransition ((b + t) / (b - a))

theorem contDiff_plateau (a b : ℝ) : ContDiff ℝ ∞ (plateau a b) :=
  (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

theorem plateau_eq_one {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) : plateau a b t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [plateau, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), one_mul]

theorem plateau_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ |t|) : plateau a b t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [plateau, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
  · rw [plateau, smoothTransition.zero_of_nonpos (x := (b + t) / (b - a))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

theorem plateau_mem (a b t : ℝ) : plateau a b t ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- One up to `1`, the line `(3 - w) / 2` on `[3/2, 5/2]`, zero from `3` on. -/
def slope (w : ℝ) : ℝ :=
  1 - smoothTransition (2 * (w - 1)) +
    smoothTransition (2 * (w - 1)) * (1 - smoothTransition (2 * (w - 5 / 2))) * ((3 - w) / 2)

theorem contDiff_slope : ContDiff ℝ ∞ slope := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun w : ℝ => smoothTransition (2 * (w - c)) := fun c =>
    smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (contDiff_const.sub (h 1)).add (((h 1).mul (contDiff_const.sub (h _))).mul
    ((contDiff_const.sub contDiff_id).div_const _))

theorem slope_of_le {w : ℝ} (h : w ≤ 1) : slope w = 1 := by
  rw [slope, smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem slope_of_three_le {w : ℝ} (h : 3 ≤ w) : slope w = 0 := by
  rw [slope, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (x := 2 * (w - 5 / 2)) (by linarith)]
  ring

theorem slope_of_mem {w : ℝ} (h : w ∈ Icc (3 / 2) (5 / 2)) : slope w = (3 - w) / 2 := by
  rw [slope, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.zero_of_nonpos (x := 2 * (w - 5 / 2)) (by linarith [h.2])]
  ring

theorem slope_mem (w : ℝ) : slope w ∈ Icc 0 1 := by
  rcases le_total w 1 with h | h
  · simp [slope_of_le h]
  rcases le_total 3 w with h' | h'
  · simp [slope_of_three_le h']
  have ha := smoothTransition.nonneg (2 * (w - 1))
  have ha' := smoothTransition.le_one (2 * (w - 1))
  have hb := smoothTransition.nonneg (2 * (w - 5 / 2))
  have hb' := smoothTransition.le_one (2 * (w - 5 / 2))
  have : (1 - smoothTransition (2 * (w - 5 / 2))) * ((3 - w) / 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) (by linarith),
      mul_le_one₀ (by linarith) (by linarith) (by linarith)⟩
  rw [slope, mul_assoc]
  constructor <;> nlinarith [this.1, this.2]

/-- The slope is one half only at `2`. -/
theorem slope_eq_half {w : ℝ} (h : slope w = 1 / 2) : w = 2 := by
  rcases le_or_gt w 1 with h1 | h1
  · norm_num [slope_of_le h1] at h
  rcases le_or_gt 3 w with h3 | h3
  · norm_num [slope_of_three_le h3] at h
  by_cases hm : w ∈ Icc (3 / 2 : ℝ) (5 / 2)
  · rw [slope_of_mem hm] at h
    linarith
  rcases not_and_or.1 hm with hl | hr
  · rw [not_le] at hl
    rw [slope, smoothTransition.zero_of_nonpos (x := 2 * (w - 5 / 2)) (by linarith)] at h
    nlinarith [smoothTransition.nonneg (2 * (w - 1)), smoothTransition.le_one (2 * (w - 1))]
  · rw [not_le] at hr
    rw [slope, smoothTransition.one_of_one_le (x := 2 * (w - 1)) (by linarith)] at h
    nlinarith [smoothTransition.nonneg (2 * (w - 5 / 2)),
      smoothTransition.le_one (2 * (w - 5 / 2))]

/-- The profile of the finger. -/
def fingerProfile (y w : ℝ) : ℝ := 1 - 2 * (plateau 1 3 y * (slope w * slope (-w)))

theorem contDiff_fingerProfile : ContDiff ℝ ∞ (Function.uncurry fingerProfile) :=
  contDiff_const.sub (contDiff_const.mul (((contDiff_plateau 1 3).comp contDiff_fst).mul
    ((contDiff_slope.comp contDiff_snd).mul (contDiff_slope.comp contDiff_snd.neg))))

/-- The profile is one from distance `3` on. -/
theorem fingerProfile_eq_one {y w : ℝ} (h : 3 ≤ |y| ∨ 3 ≤ |w|) : fingerProfile y w = 1 := by
  rcases h with h | h
  · simp [fingerProfile, plateau_eq_zero (by norm_num : (1 : ℝ) < 3) h]
  · rcases le_abs.1 h with h | h
    · simp [fingerProfile, slope_of_three_le h]
    · simp [fingerProfile, slope_of_three_le h]

theorem isProfile_fingerProfile : IsProfile fingerProfile where
  continuous := contDiff_fingerProfile.continuous
  abs_le y w := by
    have h1 := plateau_mem 1 3 y
    have h2 : slope w * slope (-w) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (slope_mem _).1 (slope_mem _).1,
        mul_le_one₀ (slope_mem _).2 (slope_mem _).1 (slope_mem _).2⟩
    have h3 : plateau 1 3 y * (slope w * slope (-w)) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
    rw [fingerProfile, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  eq_one _ _ h := fingerProfile_eq_one (h.imp (fun h => by linarith) fun h => by linarith)

/-- The profile is `-1` over `w = 0`, `|y| ≤ 1`. -/
theorem fingerProfile_zero {y : ℝ} (hy : |y| ≤ 1) : fingerProfile y 0 = -1 := by
  norm_num [fingerProfile, plateau_eq_one (by norm_num : (1 : ℝ) < 3) hy,
    slope_of_le (zero_le_one' ℝ)]

/-- Near `w = ±2` the profile is `±w - 2`. -/
theorem fingerProfile_near {y : ℝ} (hy : |y| ≤ 1) {w s : ℝ} (hs : s = 1 ∨ s = -1)
    (hw : s * w ∈ Icc (3 / 2) (5 / 2)) : fingerProfile y w = s * w - 2 := by
  have h1 := slope_of_mem hw
  have h2 : slope (-(s * w)) = 1 := slope_of_le (by linarith [hw.1])
  rcases hs with rfl | rfl
  · rw [one_mul] at h1 h2 ⊢
    rw [fingerProfile, plateau_eq_one (by norm_num) hy, h1, h2]
    ring
  · rw [neg_one_mul] at h1 h2 ⊢
    rw [neg_neg] at h2
    rw [fingerProfile, plateau_eq_one (by norm_num) hy, h1, h2]
    ring

/-- The graph crosses `x = y = 0` only over `w = ±2`. -/
theorem fingerProfile_eq_zero {w : ℝ} (h : fingerProfile 0 w = 0) : w = 2 ∨ w = -2 := by
  rw [fingerProfile, plateau_eq_one (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1)] at h
  rcases le_total w 0 with hw | hw
  · rw [slope_of_le (by linarith : w ≤ 1), one_mul] at h
    exact Or.inr (by linarith [slope_eq_half (w := -w) (by linarith)])
  · rw [slope_of_le (by linarith : -w ≤ 1), mul_one] at h
    exact Or.inl (slope_eq_half (by linarith))

/-- The plane before the move. -/
def plane : Set (ℂ × ℂ) := {q | q.2.re = 0 ∧ q.1.re = 1}

/-- The graph after the push. -/
def graph : Set (ℂ × ℂ) := {q | q.2.re = 0 ∧ q.1.re = fingerProfile q.1.im q.2.im}

theorem continuous_absX : Continuous fun q : ℂ × ℂ => |q.1.re| := by fun_prop

theorem continuous_absY : Continuous fun q : ℂ × ℂ => |q.1.im| := by fun_prop

theorem continuous_absZ : Continuous fun q : ℂ × ℂ => |q.2.re| := by fun_prop

theorem continuous_absW : Continuous fun q : ℂ × ℂ => |q.2.im| := by fun_prop

/-- The open box. -/
def openBox : Set (ℂ × ℂ) := {q | |q.1.re| < 50 ∧ |q.1.im| < 4 ∧ |q.2.re| < 4 ∧ |q.2.im| < 4}

theorem isOpen_openBox : IsOpen openBox :=
  (isOpen_lt continuous_absX continuous_const).inter
    ((isOpen_lt continuous_absY continuous_const).inter
      ((isOpen_lt continuous_absZ continuous_const).inter
        (isOpen_lt continuous_absW continuous_const)))

theorem openBox_subset_box : openBox ⊆ box := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- A translation flow is a supported family. -/
theorem exists_family {v : ℂ × ℂ → ℂ × ℂ} (hv : ContDiff ℝ ∞ v) {P : Set (ℂ × ℂ)}
    (hP : IsCompact P) (hseg : ∀ q ∈ P, ∀ r ∈ Icc (0 : ℝ) 1, q + r • v q ∈ openBox)
    (hconst : ∀ q ∈ P, ∀ r ∈ Icc (0 : ℝ) 1, v (q + r • v q) = v q) :
    ∃ Θ, IsSupportedFamily openBox Θ ∧ (∀ q ∈ P, Θ 1 q = q + v q) ∧
      ∀ t q, v q = 0 → Θ t q = q := by
  obtain ⟨C, Θ, hC, hCU, hΘ, h0, hadd, hfix, htr, hzero⟩ :=
    DiscEmbedding.exists_translationFlow hv hP isOpen_openBox hseg hconst
  refine ⟨Θ, ⟨hΘ, h0, ⟨fun t => Θ (-t), hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun t x => ?_⟩, C, hC, hCU, hfix⟩, fun q hq => ?_, hzero⟩
  · exact ⟨show Θ (-t) (Θ t x) = x by rw [← hadd, neg_add_cancel, h0],
      show Θ t (Θ (-t) x) = x by rw [← hadd, add_neg_cancel, h0]⟩
  · rw [htr q hq 1 (right_mem_Icc.2 zero_le_one), one_smul]

/-- A closed coordinate box is compact. -/
theorem isCompact_boxOf (S : Set (ℂ × ℂ)) (hS : IsClosed S) (hb : S ⊆ box) : IsCompact S :=
  isCompact_box.of_isClosed_subset hS hb

/-- **The push.**  A family supported in the box whose end carries the plane onto the graph, moving
its points along the first coordinate. -/
theorem exists_push : ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, IsSupportedFamily openBox Θ ∧
    Θ 1 '' plane = graph ∧
      ∀ q ∈ plane, Θ 1 q = setX q (fingerProfile q.1.im q.2.im) := by
  have cRe₁ : Continuous fun q : ℂ × ℂ => q.1.re := Complex.continuous_re.comp continuous_fst
  have cRe₂ : Continuous fun q : ℂ × ℂ => q.2.re := Complex.continuous_re.comp continuous_snd
  obtain ⟨Θ, hΘ, hΘP, hΘfix⟩ := exists_family
    (v := fun q => (((fingerProfile q.1.im q.2.im - 1 : ℝ) : ℂ), 0))
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_fingerProfile.comp
      ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk
        (Complex.imCLM.contDiff.comp contDiff_snd))).sub contDiff_const)).prodMk contDiff_const)
    (P := plane ∩ {q | |q.1.im| ≤ 3 ∧ |q.2.im| ≤ 3})
    (isCompact_boxOf _ (((isClosed_eq cRe₂ continuous_const).inter
      (isClosed_eq cRe₁ continuous_const)).inter
        ((isClosed_le continuous_absY continuous_const).inter
          (isClosed_le continuous_absW continuous_const)))
      fun q hq => ⟨by rw [hq.1.2]; norm_num, by linarith [hq.2.1], by rw [hq.1.1]; norm_num,
        by linarith [hq.2.2]⟩)
    (fun q hq r hr => by
      have := _root_.abs_le.1 (isProfile_fingerProfile.abs_le q.1.im q.2.im)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Prod.smul_mk, Prod.fst_add, Complex.add_re, Complex.smul_re,
          Complex.ofReal_re, smul_eq_mul, hq.1.2]
        rw [abs_lt]
        constructor <;> nlinarith [hr.1, hr.2]
      · simp only [Prod.smul_mk, Prod.fst_add, Complex.add_im, Complex.smul_im,
          Complex.ofReal_im, smul_zero, add_zero]
        linarith [hq.2.1]
      · simp [hq.1.1]
      · simp only [Prod.smul_mk, smul_zero, Prod.snd_add, add_zero]
        linarith [hq.2.2])
    (fun q _ r _ => by simp)
  refine ⟨Θ, hΘ, Subset.antisymm ?_ fun q hq => ?_, fun q hq => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    by_cases h : |q.1.im| ≤ 3 ∧ |q.2.im| ≤ 3
    · rw [hΘP q ⟨hq, h⟩]
      exact ⟨by simp [hq.1], by simp [hq.2]⟩
    · rw [not_and_or, not_le, not_le] at h
      have h1 := fingerProfile_eq_one (h.imp le_of_lt le_of_lt)
      rw [hΘfix 1 q (by simp [h1])]
      exact ⟨hq.1, by rw [h1, hq.2]⟩
  · by_cases h : |q.1.im| ≤ 3 ∧ |q.2.im| ≤ 3
    · refine ⟨(⟨1, q.1.im⟩, q.2), ⟨hq.1, rfl⟩, ?_⟩
      have hm : ((⟨1, q.1.im⟩, q.2) : ℂ × ℂ) ∈ plane := ⟨hq.1, rfl⟩
      rw [hΘP _ ⟨hm, h⟩]
      exact Prod.ext (Complex.ext (by simp [hq.2]) (by simp)) (by simp)
    · rw [not_and_or, not_le, not_le] at h
      have h1 := fingerProfile_eq_one (h.imp le_of_lt le_of_lt)
      exact ⟨q, ⟨hq.1, by rw [hq.2, h1]⟩, hΘfix 1 q (by simp [h1])⟩
  · by_cases h : |q.1.im| ≤ 3 ∧ |q.2.im| ≤ 3
    · rw [hΘP q ⟨hq, h⟩]
      exact Prod.ext (Complex.ext (by simp [setX, hq.2]) (by simp [setX])) (by simp [setX])
    · rw [not_and_or, not_le, not_le] at h
      have h1 := fingerProfile_eq_one (h.imp le_of_lt le_of_lt)
      rw [hΘfix 1 q (by simp [h1]), h1, setX, ← hq.2]

/-- **The moves.**  A family supported in the box whose end carries the plane to the image of the
graph under a second map, supported there too and fixed on `x = y = 0`; near `(0, 0, 0, ±2)` that
image is the fibre, and it meets `x = y = 0` nowhere else. -/
theorem exists_shift : ∃ Φ S : ℝ → ℂ × ℂ → ℂ × ℂ, IsSupportedFamily openBox Φ ∧
    IsSupportedFamily openBox S ∧ (∀ t q, q.1 = 0 → S t q = q) ∧ Φ 1 '' plane = S 1 '' graph ∧
    (∀ q ∈ S 1 '' graph, q.1 = 0 → q = pt 0 0 0 2 ∨ q = pt 0 0 0 (-2)) ∧
    ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ V, IsOpen V ∧ pt 0 0 0 (2 * s) ∈ V ∧
      S 1 '' graph ∩ V = {q | q.2 = ⟨0, 2 * s⟩} ∩ V := by
  have cRe₁ : Continuous fun q : ℂ × ℂ => q.1.re := Complex.continuous_re.comp continuous_fst
  have cRe₂ : Continuous fun q : ℂ × ℂ => q.2.re := Complex.continuous_re.comp continuous_snd
  have cIm₂ : Continuous fun q : ℂ × ℂ => q.2.im := Complex.continuous_im.comp continuous_snd
  obtain ⟨Θ, hΘ, hΘimg, -⟩ := exists_push
  obtain ⟨S, hS, hSP, hSfix⟩ := exists_family
    (v := fun q => ((0 : ℂ), ((-(q.1.re * (2 * smoothTransition ((q.2.im + 1) / 2) - 1)) : ℝ) : ℂ)
      * Complex.I))
    (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp
      ((Complex.reCLM.contDiff.comp contDiff_fst).mul ((contDiff_const.mul
        (smoothTransition.contDiff.comp (((Complex.imCLM.contDiff.comp contDiff_snd).add
          contDiff_const).div_const _))).sub contDiff_const)).neg).mul contDiff_const))
    (P := ({q | q.2.re = 0 ∧ q.2.im = 2 + q.1.re} ∪ {q | q.2.re = 0 ∧ q.2.im = -(2 + q.1.re)}) ∩
      {q | |q.1.re| ≤ 1 / 4 ∧ |q.1.im| ≤ 1 / 2})
    (isCompact_boxOf _ ((((isClosed_eq cRe₂ continuous_const).inter
      (isClosed_eq cIm₂ (continuous_const.add cRe₁))).union
        ((isClosed_eq cRe₂ continuous_const).inter
          (isClosed_eq cIm₂ (continuous_const.add cRe₁).neg))).inter
        ((isClosed_le continuous_absX continuous_const).inter
          (isClosed_le continuous_absY continuous_const))) fun q hq => by
      have := _root_.abs_le.1 hq.2.1
      refine ⟨by linarith [hq.2.1], by linarith [hq.2.2], ?_, ?_⟩ <;>
        rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, _root_.abs_le] <;>
          constructor <;> linarith)
    (fun q hq r hr => by
      have hx := _root_.abs_le.1 hq.2.1
      have hst := smoothTransition.nonneg ((q.2.im + 1) / 2)
      have hst' := smoothTransition.le_one ((q.2.im + 1) / 2)
      set a := q.1.re * (2 * smoothTransition ((q.2.im + 1) / 2) - 1)
      have ha : -(1 / 4) ≤ a ∧ a ≤ 1 / 4 := by constructor <;> nlinarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Prod.smul_mk, smul_zero, Prod.fst_add, add_zero]
        linarith [hq.2.1]
      · simp only [Prod.smul_mk, smul_zero, Prod.fst_add, add_zero]
        linarith [hq.2.2]
      · rcases hq.1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
      · simp only [Prod.smul_mk, Prod.snd_add, Complex.add_im, Complex.smul_im, Complex.mul_I_im,
          Complex.ofReal_re, smul_eq_mul]
        rw [abs_lt]
        rcases hq.1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;>
          constructor <;> nlinarith [hr.1, hr.2, ha.1, ha.2])
    (fun q hq r hr => by
      have hx := _root_.abs_le.1 hq.2.1
      have hst := smoothTransition.nonneg ((q.2.im + 1) / 2)
      have hst' := smoothTransition.le_one ((q.2.im + 1) / 2)
      have h1 : ∀ u : ℝ, 1 ≤ u → smoothTransition ((u + 1) / 2) = 1 := fun u hu =>
        smoothTransition.one_of_one_le (by linarith)
      have h0 : ∀ u : ℝ, u ≤ -1 → smoothTransition ((u + 1) / 2) = 0 := fun u hu =>
        smoothTransition.zero_of_nonpos (by linarith)
      simp only [Prod.smul_mk, smul_zero, Prod.fst_add, Prod.snd_add, add_zero, Complex.add_im,
        Complex.smul_im, Complex.mul_I_im, Complex.ofReal_re, smul_eq_mul]
      rcases hq.1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      · rw [h1 (2 + q.1.re) (by linarith), h1 _ (by nlinarith [hr.1, hr.2])]
      · rw [h0 (-(2 + q.1.re)) (by linarith), h0 _ (by nlinarith [hr.1, hr.2])])
  refine ⟨fun t q => S t (Θ t q), S, hS.comp hΘ, hS, fun t q hq => hSfix t q (by simp [hq]),
    by rw [← hΘimg, image_image], ?_, fun s hs => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ h
    have hq0 : q.1 = 0 := by
      rw [← (hS.bijective 1).1 (hSfix 1 (S 1 q) (by simp [h]))]
      exact h
    rw [hSfix 1 q (by simp [hq0])]
    have hk : fingerProfile 0 q.2.im = 0 := by simpa [hq0] using hq.2.symm
    rcases fingerProfile_eq_zero hk with hw | hw
    · exact Or.inl (Prod.ext (by simp [hq0, pt, Complex.ext_iff]) (Complex.ext hq.1 hw))
    · exact Or.inr (Prod.ext (by simp [hq0, pt, Complex.ext_iff]) (Complex.ext hq.1 hw))
  -- the pieces at the two crossings
  have hP : ∀ x y : ℝ, |x| < 1 / 4 → |y| < 1 / 2 →
      S 1 (pt x y 0 (s * (2 + x))) = pt x y 0 (2 * s) ∧
        pt x y 0 (s * (2 + x)) ∈ graph := fun x y hx hy => by
    have hx' := abs_lt.1 hx
    refine ⟨?_, rfl, ?_⟩
    · rw [hSP _ ⟨?_, ⟨hx.le, hy.le⟩⟩]
      · rcases hs with rfl | rfl
        · refine Prod.ext (by simp [pt]) (Complex.ext (by simp [pt]) ?_)
          simp [pt, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ ((2 + x) + 1) / 2 by linarith)]
          ring
        · refine Prod.ext (by simp [pt]) (Complex.ext (by simp [pt]) ?_)
          simp [pt, smoothTransition.zero_of_nonpos
            (show ((-x + -2) + 1) / 2 ≤ (0 : ℝ) by linarith)]
      · rcases hs with rfl | rfl
        · exact Or.inl ⟨rfl, by simp [pt]⟩
        · exact Or.inr ⟨rfl, by simp [pt]⟩
    · show x = fingerProfile y (s * (2 + x))
      rw [fingerProfile_near (by linarith) hs] <;> rcases hs with rfl | rfl
      · ring
      · ring
      · constructor <;> linarith
      · constructor <;> linarith
  obtain ⟨S', hS', hinv⟩ := hS.exists_inverse
  have hc : Continuous (S' 1) := (hS'.contDiff 1).continuous
  refine ⟨{q | |q.1.re| < 1 / 4 ∧ |q.1.im| < 1 / 2} ∩ S' 1 ⁻¹'
    {q | |q.1.re| < 1 / 4 ∧ |q.1.im| < 1 / 2 ∧ |s * q.2.im - 2| < 1 / 2}, ?_, ?_, ?_⟩
  · exact ((isOpen_lt continuous_absX continuous_const).inter
      (isOpen_lt continuous_absY continuous_const)).inter (((isOpen_lt continuous_absX
        continuous_const).inter ((isOpen_lt continuous_absY continuous_const).inter
          (isOpen_lt ((continuous_const.mul cIm₂).sub continuous_const).abs
            continuous_const))).preimage hc)
  · refine ⟨by norm_num [pt], ?_⟩
    rw [mem_preimage]
    have h := congrArg (S' 1) (hSfix 1 (pt 0 0 0 (2 * s)) (by simp [pt]))
    rw [(hinv 1 _).1] at h
    rw [← h]
    rcases hs with rfl | rfl <;> norm_num [pt]
  · refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨⟨p, hp, rfl⟩, hV⟩
      refine ⟨?_, hV⟩
      have hp' := hV.2
      rw [mem_preimage, (hinv 1 p).1] at hp'
      obtain ⟨hx, hy, hw⟩ := hp'
      have hw' : s * p.2.im ∈ Icc (3 / 2 : ℝ) (5 / 2) :=
        ⟨by linarith [(abs_lt.1 hw).1], by linarith [(abs_lt.1 hw).2]⟩
      have hx2 := hp.2
      rw [fingerProfile_near (by linarith) hs hw'] at hx2
      have : p = pt p.1.re p.1.im 0 (s * (2 + p.1.re)) :=
        Prod.ext rfl (Complex.ext hp.1 (by
          rcases hs with rfl | rfl <;> simp [pt] <;> linarith))
      rw [this, (hP _ _ hx hy).1]
      rfl
    · rintro ⟨hq, hV⟩
      refine ⟨⟨pt q.1.re q.1.im 0 (s * (2 + q.1.re)), (hP _ _ hV.1.1 hV.1.2).2, ?_⟩, hV⟩
      rw [(hP _ _ hV.1.1 hV.1.2).1]
      exact Prod.ext rfl hq.symm

end SimplyConnectedFour.Finger

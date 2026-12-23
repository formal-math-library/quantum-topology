/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.Skein.EmbeddingFamily
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Surface.HalfSpaceIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The half-plane passes through the bigon

The half-plane embeds in the bigon near its left edge by a squeeze into a small square followed
by the left chart, and the bigon embeds in the half-plane around the origin
(`Skein.CornerStrip.bigonCorner`).  The composite is joined to the identity of the half-plane by
a smooth family of embeddings: on a small square the composite has a positive symmetrised
differential, so its convex combinations with the identity are injective.  So every stated tangle
of the half-plane is isotopic to its image under the composite.

## Main definitions and statements

* `Skein.HalfPlaneSqueeze.toBigon`: the embedding of the half-plane in the bigon.
* `Skein.HalfPlaneSqueeze.isMarkedEmbedding_toBigon`: it is an embedding of surfaces with
  boundary.
* `Skein.HalfPlaneSqueeze.isMarkedEmbedding_bigonCorner`: the bigon around the origin.
* `Skein.HalfPlaneSqueeze.isotopicB_image`: a tangle with the image of a stated tangle of the
  half-plane under the composite is isotopic to it.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.HalfPlaneSqueeze

open CornerStrip

/-! ### The squeeze of the line -/

/-- The squeeze of the line: `u ↦ u / √(1 + (100 s u)²)`, the identity at `s = 0`. -/
def squeeze (s u : ℝ) : ℝ := u / √(1 + (100 * s * u) ^ 2)

/-- The squeeze at `0` is the identity. -/
theorem squeeze_zero (u : ℝ) : squeeze 0 u = u := by simp [squeeze]

/-- The squeeze has positive derivative. -/
theorem exists_hasDerivAt_squeeze (s u : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (squeeze s) d u := by
  set w : ℝ := 1 + (100 * s * u) ^ 2 with hw_def
  have hw : 0 < w := by positivity
  have hin : HasDerivAt (fun y : ℝ => 1 + (100 * s * y) ^ 2) (2 * (100 * s * u) * (100 * s)) u := by
    simpa using (((hasDerivAt_id u).const_mul (100 * s)).pow 2).const_add (1 : ℝ)
  have h : HasDerivAt (squeeze s)
      ((1 * √w - u * (2 * (100 * s * u) * (100 * s) / (2 * √w))) / √w ^ 2) u :=
    (hasDerivAt_id u).div (hin.sqrt hw.ne') (Real.sqrt_pos.2 hw).ne'
  refine ⟨_, div_pos ?_ (pow_pos (Real.sqrt_pos.2 hw) 2), h⟩
  have hnum : 1 * √w - u * (2 * (100 * s * u) * (100 * s) / (2 * √w)) = 1 / √w := by
    field_simp
    rw [Real.sq_sqrt hw.le, hw_def]
    ring
  rw [hnum]
  exact div_pos one_pos (Real.sqrt_pos.2 hw)

/-- The squeeze is strictly increasing. -/
theorem strictMono_squeeze (s : ℝ) : StrictMono (squeeze s) := by
  choose d hd hd' using exists_hasDerivAt_squeeze s
  exact strictMono_of_hasDerivAt_pos hd' hd

/-- The squeeze keeps the half line. -/
theorem squeeze_nonneg (s : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ squeeze s u :=
  div_nonneg hu (Real.sqrt_nonneg _)

/-- The squeeze vanishes only at `0`. -/
theorem squeeze_eq_zero_iff (s u : ℝ) : squeeze s u = 0 ↔ u = 0 := by
  have h := Real.sqrt_pos.2 (show 0 < 1 + (100 * s * u) ^ 2 by positivity)
  simp [squeeze, h.ne']

/-- The full squeeze lands in the interval of radius `1/100`. -/
theorem abs_squeeze_one_le (u : ℝ) : |squeeze 1 u| ≤ 1 / 100 := by
  have hw : 0 < 1 + (100 * 1 * u) ^ 2 := by positivity
  rw [squeeze, abs_div, abs_of_pos (Real.sqrt_pos.2 hw), div_le_iff₀ (Real.sqrt_pos.2 hw)]
  have h : |100 * 1 * u| ≤ √(1 + (100 * 1 * u) ^ 2) :=
    Real.abs_le_sqrt (by linarith)
  rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at h
  rw [mul_one]
  linarith

/-- The squeeze is smooth in time and point together. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ fun p : ℝ × ℝ => squeeze p.1 p.2 := by
  refine contDiff_snd.div ?_ fun p => (Real.sqrt_pos.2 (by positivity)).ne'
  exact ((contDiff_const (c := (1 : ℝ))).add
    (((contDiff_const.mul contDiff_fst).mul contDiff_snd).pow 2)).sqrt fun p => by positivity

/-! ### The composite near the origin -/

/-- The first factor of the first coordinate of the composite. -/
def profA (a : ℝ) : ℝ := a / (1 + a) * (1 / (1 + a))

/-- The first factor of the second coordinate of the composite. -/
def profC (a : ℝ) : ℝ := 2 * (a / (1 + a)) - 1

/-- The common second factor of the coordinates of the composite. -/
def profB (b : ℝ) : ℝ := 2 * radius (8 * b)

/-- The derivative of the first factor. -/
theorem hasDerivAt_profA {a : ℝ} (ha : 0 ≤ a) : HasDerivAt profA ((1 - a) / (1 + a) ^ 3) a := by
  have hp : (0 : ℝ) < 1 + a := by linarith
  have h := (hasDerivAt_div_one_add ha).mul (hasDerivAt_one_div_one_add ha)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The derivative of the second factor. -/
theorem hasDerivAt_profC {a : ℝ} (ha : 0 ≤ a) : HasDerivAt profC (2 / (1 + a) ^ 2) a := by
  have hp : (0 : ℝ) < 1 + a := by linarith
  have h := ((hasDerivAt_div_one_add ha).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  refine h.congr_deriv ?_
  field_simp

/-- The derivative of the common factor. -/
theorem hasDerivAt_profB (b : ℝ) : HasDerivAt profB (-2 / (1 + (8 * b) ^ 2)) b := by
  have h := ((hasDerivAt_radius (8 * b)).comp b ((hasDerivAt_id b).const_mul 8)).const_mul (2 : ℝ)
  refine h.congr_deriv ?_
  field_simp

/-- On `[0, 1/100]` the first factor has derivative between `9/10` and `1`. -/
theorem exists_hasDerivAt_profA {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 100)) :
    ∃ d ∈ Icc (9 / 10 : ℝ) 1, HasDerivAt profA d a := by
  have hp : (0 : ℝ) < 1 + a := by linarith [ha.1]
  refine ⟨_, ⟨?_, ?_⟩, hasDerivAt_profA ha.1⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [ha.1, ha.2, mul_nonneg ha.1 ha.1]
  · rw [div_le_one (by positivity)]
    nlinarith [ha.1, ha.2, mul_nonneg ha.1 ha.1]

/-- On `[0, 1/100]` the second factor has derivative between `19/10` and `2`. -/
theorem exists_hasDerivAt_profC {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 100)) :
    ∃ d ∈ Icc (19 / 10 : ℝ) 2, HasDerivAt profC d a := by
  have hp : (0 : ℝ) < 1 + a := by linarith [ha.1]
  refine ⟨_, ⟨?_, ?_⟩, hasDerivAt_profC ha.1⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [ha.1, ha.2]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [ha.1, ha.2]

/-- On `[-1/100, 1/100]` the common factor has derivative between `-2` and `-19/10`. -/
theorem exists_hasDerivAt_profB {b : ℝ} (hb : |b| ≤ 1 / 100) :
    ∃ d ∈ Icc (-2 : ℝ) (-19 / 10), HasDerivAt profB d b := by
  have hb' := abs_le.1 hb
  have hb2 : b ^ 2 ≤ 1 / 10000 := by nlinarith
  refine ⟨_, ⟨?_, ?_⟩, hasDerivAt_profB b⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg b]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The slope of a function between two bounds of its derivative. -/
theorem exists_slope_eq {f : ℝ → ℝ} {l u lo hi : ℝ}
    (h : ∀ x ∈ Icc l u, ∃ d ∈ Icc lo hi, HasDerivAt f d x) {p q : ℝ} (hp : p ∈ Icc l u)
    (hq : q ∈ Icc l u) : ∃ d ∈ Icc lo hi, f p - f q = d * (p - q) := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · choose! d hd hd' using h
    have hsub : Icc p q ⊆ Icc l u := Icc_subset_Icc hp.1 hq.2
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d hpq
      (fun x hx => (hd' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd' x (hsub (Ioo_subset_Icc_self hx)))
    refine ⟨d c, hd c (hsub (Ioo_subset_Icc_self hc)), ?_⟩
    rw [he]
    field_simp [sub_ne_zero.2 hpq.ne']
    ring
  · obtain ⟨d, hd, -⟩ := h p hp
    exact ⟨d, hd, by simp⟩
  · choose! d hd hd' using h
    have hsub : Icc q p ⊆ Icc l u := Icc_subset_Icc hq.1 hp.2
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d hpq
      (fun x hx => (hd' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd' x (hsub (Ioo_subset_Icc_self hx)))
    refine ⟨d c, hd c (hsub (Ioo_subset_Icc_self hc)), ?_⟩
    rw [he]
    field_simp [sub_ne_zero.2 hpq.ne']

/-- The values of the three factors on the small square. -/
theorem prof_bounds {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 100)) (hb : |b| ≤ 1 / 100) :
    (0 ≤ profA a ∧ profA a ≤ 1 / 100) ∧ (-1 ≤ profC a ∧ profC a ≤ -9 / 10) ∧
      (9 / 10 ≤ profB b ∧ profB b ≤ 11 / 10) := by
  have hp : (0 : ℝ) < 1 + a := by linarith [ha.1]
  have hdiv : a / (1 + a) ∈ Icc (0 : ℝ) (1 / 100) :=
    ⟨div_nonneg ha.1 hp.le, by rw [div_le_iff₀ hp]; nlinarith [ha.1, ha.2]⟩
  have hinv : 1 / (1 + a) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hp]; linarith [ha.1]⟩
  refine ⟨⟨mul_nonneg hdiv.1 hinv.1, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_right hdiv.1 hinv.2).trans hdiv.2
  · change -1 ≤ 2 * (a / (1 + a)) - 1
    linarith [hdiv.1]
  · change 2 * (a / (1 + a)) - 1 ≤ -9 / 10
    linarith [hdiv.2]
  · have hB0 : profB 0 = 1 := by simp [profB, radius]
    obtain ⟨d, hd, he⟩ := exists_slope_eq (f := profB)
      (fun x hx => exists_hasDerivAt_profB (abs_le.2 hx)) (abs_le.1 hb)
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-(1 / 100) : ℝ) (1 / 100))
    rw [hB0, sub_zero] at he
    have hb' := abs_le.1 hb
    constructor <;> nlinarith [hd.1, hd.2, hb'.1, hb'.2]

/-! ### The family -/

/-- The second stage begins when the first one is complete. -/
def firstTime (t : ℝ) : ℝ := smoothTransition (2 * t)

/-- The time of the second stage. -/
def secondTime (t : ℝ) : ℝ := smoothTransition (2 * t - 1)

/-- The second stage begins when the first one is complete. -/
theorem firstTime_eq_one {t : ℝ} (h : secondTime t ≠ 0) : firstTime t = 1 := by
  refine smoothTransition.one_of_one_le ?_
  by_contra hlt
  exact h (smoothTransition.zero_of_nonpos (by linarith))

/-- The first coordinate of the family. -/
def stageFst (t x y : ℝ) : ℝ :=
  (1 - secondTime t) * squeeze (firstTime t) x +
    secondTime t * (profA (squeeze (firstTime t) x) * profB (squeeze (firstTime t) y))

/-- The second coordinate of the family. -/
def stageSnd (t x y : ℝ) : ℝ :=
  (1 - secondTime t) * squeeze (firstTime t) y +
    secondTime t * (profC (squeeze (firstTime t) x) * profB (squeeze (firstTime t) y))

/-- The first coordinate of the family keeps the half line. -/
theorem stageFst_nonneg (t : ℝ) {x : ℝ} (y : ℝ) (hx : 0 ≤ x) : 0 ≤ stageFst t x y := by
  have hp := squeeze_nonneg (firstTime t) hx
  have hA : 0 ≤ profA (squeeze (firstTime t) x) := by
    unfold profA
    positivity
  have hB : 0 < profB (squeeze (firstTime t) y) := by
    have := quarter_lt_radius (8 * squeeze (firstTime t) y)
    unfold profB
    linarith
  exact add_nonneg (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) hp)
    (mul_nonneg (smoothTransition.nonneg _) (mul_nonneg hA hB.le))

/-- The family of maps of the half-plane from the identity to the composite. -/
def stage (t : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[stageFst t (x.1 0) (x.1 1), stageSnd t (x.1 0) (x.1 1)],
    by simpa using stageFst_nonneg t (x.1 1) x.2⟩

/-- The first coordinate of a stage. -/
theorem stage_val_zero (t : ℝ) (x : EuclideanHalfSpace 2) :
    (stage t x).1 0 = stageFst t (x.1 0) (x.1 1) := rfl

/-- The second coordinate of a stage. -/
theorem stage_val_one (t : ℝ) (x : EuclideanHalfSpace 2) :
    (stage t x).1 1 = stageSnd t (x.1 0) (x.1 1) := rfl

/-- The family starts at the identity. -/
theorem stage_zero (x : EuclideanHalfSpace 2) : stage 0 x = x := by
  have h1 : firstTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have h2 : secondTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [stage, stageFst, h1, h2, squeeze_zero]
  · simp [stage, stageSnd, h1, h2, squeeze_zero]

/-- The family is smooth in time and point together. -/
theorem contMDiff_stage :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => stage p.1 p.2 := by
  refine Surface.HalfSpace.contMDiff_prod_of_contDiffOn
    (Ψ := fun z => !₂[stageFst z.1 (z.2 0) (z.2 1), stageSnd z.1 (z.2 0) (z.2 1)]) ?_
    fun t x => rfl
  set D : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := univ ×ˢ range (𝓡∂ 2) with hD
  have hz : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => z.2 i) D :=
    fun i => ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).contDiffOn
  have hs1 : ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => firstTime z.1) D :=
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).contDiffOn
  have hs2 : ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => secondTime z.1) D :=
    (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).contDiffOn
  have hp : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => squeeze (firstTime z.1) (z.2 i)) D :=
    fun i => contDiff_squeeze.comp_contDiffOn (hs1.prodMk (hz i))
  have hne : ∀ z ∈ D, (1 : ℝ) + squeeze (firstTime z.1) (z.2 0) ≠ 0 := fun z hzD => by
    have h := squeeze_nonneg (firstTime z.1) ((Surface.HalfSpace.mem_range_model_iff _).1 hzD.2)
    linarith
  have hd := (hp 0).div (contDiffOn_const.add (hp 0)) hne
  have hA : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => profA (squeeze (firstTime z.1) (z.2 0))) D :=
    hd.mul (contDiffOn_const.div (contDiffOn_const.add (hp 0)) hne)
  have hC : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => profC (squeeze (firstTime z.1) (z.2 0))) D :=
    (contDiffOn_const.mul hd).sub contDiffOn_const
  have hB : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => profB (squeeze (firstTime z.1) (z.2 1))) D :=
    contDiffOn_const.mul (contDiff_radius.comp_contDiffOn (contDiffOn_const.mul (hp 1)))
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((contDiffOn_const.sub hs2).mul (hp 0)).add (hs2.mul (hA.mul hB))
  · exact ((contDiffOn_const.sub hs2).mul (hp 1)).add (hs2.mul (hC.mul hB))

/-- Every stage is smooth. -/
theorem contMDiff_stage_apply (t : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (stage t) := by
  have h : ContMDiff (𝓡∂ 2) (𝓘(ℝ).prod (𝓡∂ 2)) ∞ fun x : EuclideanHalfSpace 2 => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  have h' := contMDiff_stage.comp h
  exact h'

/-- The two squeezed coordinates in the small square once the second stage has begun. -/
theorem squeeze_mem_square {t x : ℝ} (hx : 0 ≤ x) (y : ℝ) (ht : secondTime t ≠ 0) :
    squeeze (firstTime t) x ∈ Icc (0 : ℝ) (1 / 100) ∧ |squeeze (firstTime t) y| ≤ 1 / 100 := by
  rw [firstTime_eq_one ht]
  exact ⟨⟨squeeze_nonneg 1 hx, (le_abs_self _).trans (abs_squeeze_one_le x)⟩,
    abs_squeeze_one_le y⟩

/-- The bound of the mixed coefficient of the symmetrised differential. -/
theorem abs_le_of_bounds {A B β γ : ℝ} (hA : 0 ≤ A ∧ A ≤ 1 / 100) (hβ : β ∈ Icc (-2 : ℝ) (-19 / 10))
    (hγ : γ ∈ Icc (19 / 10 : ℝ) 2) (hB : 9 / 10 ≤ B ∧ B ≤ 11 / 10) :
    |A * β + γ * B| ≤ 22 / 10 := by
  have h1 : 0 ≤ γ * B := mul_nonneg (by linarith [hγ.1]) (by linarith [hB.1])
  have h2 : γ * B ≤ 2 * (11 / 10) := mul_le_mul hγ.2 hB.2 (by linarith [hB.1]) two_pos.le
  have h3 : A * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.1 (by linarith [hβ.2])
  have h4 : A * -β ≤ 1 / 100 * 2 :=
    mul_le_mul hA.2 (by linarith [hβ.1]) (by linarith [hβ.2]) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- The bound of the second square coefficient of the symmetrised differential. -/
theorem mul_le_mul_neg {C β : ℝ} (hC : -1 ≤ C ∧ C ≤ -9 / 10)
    (hβ : β ∈ Icc (-2 : ℝ) (-19 / 10)) : (9 / 10 : ℝ) * (19 / 10) ≤ C * β := by
  have h := mul_le_mul (a := (9 / 10 : ℝ)) (b := -C) (c := 19 / 10) (d := -β)
    (by linarith [hC.2]) (by linarith [hβ.2]) (by norm_num) (by linarith [hC.2])
  linarith

/-- A convex combination of the identity and a positive quadratic form vanishes only at zero. -/
theorem eq_zero_of_symmetrisation {s A X C u v : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : (9 / 10 : ℝ) * (9 / 10) ≤ A) (hX : |X| ≤ 22 / 10)
    (hC : (9 / 10 : ℝ) * (19 / 10) ≤ C)
    (h : (1 - s) * (u ^ 2 + v ^ 2) + s * (A * u ^ 2 + X * (u * v) + C * v ^ 2) = 0) :
    u = 0 ∧ v = 0 := by
  have hmix : -(22 / 10 * (|u| * |v|)) ≤ X * (u * v) := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hX (by positivity)
  have hform : 1 / 100 * (u ^ 2 + v ^ 2) ≤ A * u ^ 2 + X * (u * v) + C * v ^ 2 := by
    have hAu := mul_le_mul_of_nonneg_right hA (sq_nonneg u)
    have hCv := mul_le_mul_of_nonneg_right hC (sq_nonneg v)
    have hsq : 0 ≤ 8 / 10 * u ^ 2 - 22 / 10 * (|u| * |v|) + 17 / 10 * v ^ 2 := by
      have := sq_nonneg (|u| - 11 / 8 * |v|)
      nlinarith [sq_abs u, sq_abs v, sq_nonneg v]
    linarith
  have hN : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hle : (1 - s) * (u ^ 2 + v ^ 2) + s * (1 / 100 * (u ^ 2 + v ^ 2)) ≤ 0 :=
    h ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_left hform hs0)
  have hzero : u ^ 2 + v ^ 2 = 0 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg u]⟩

/-- Every stage is injective. -/
theorem stage_injective (t : ℝ) : Function.Injective (stage t) := by
  intro x x' h
  have h0 : stageFst t (x.1 0) (x.1 1) = stageFst t (x'.1 0) (x'.1 1) := by
    rw [← stage_val_zero, ← stage_val_zero, h]
  have h1 : stageSnd t (x.1 0) (x.1 1) = stageSnd t (x'.1 0) (x'.1 1) := by
    rw [← stage_val_one, ← stage_val_one, h]
  suffices hp : squeeze (firstTime t) (x.1 0) = squeeze (firstTime t) (x'.1 0) ∧
      squeeze (firstTime t) (x.1 1) = squeeze (firstTime t) (x'.1 1) by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact (strictMono_squeeze _).injective hp.1
    · exact (strictMono_squeeze _).injective hp.2
  rcases eq_or_ne (secondTime t) 0 with ht | ht
  · simp only [stageFst, stageSnd, ht] at h0 h1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ha, hb⟩ := squeeze_mem_square (t := t) x.2 (x.1 1) ht
  obtain ⟨ha', hb'⟩ := squeeze_mem_square (t := t) x'.2 (x'.1 1) ht
  simp only [stageFst, stageSnd] at h0 h1
  set s := secondTime t with hs
  set a := squeeze (firstTime t) (x.1 0)
  set b := squeeze (firstTime t) (x.1 1)
  set a' := squeeze (firstTime t) (x'.1 0)
  set b' := squeeze (firstTime t) (x'.1 1)
  obtain ⟨α, hα, eα⟩ := exists_slope_eq (fun _ => exists_hasDerivAt_profA) ha ha'
  obtain ⟨γ, hγ, eγ⟩ := exists_slope_eq (fun _ => exists_hasDerivAt_profC) ha ha'
  obtain ⟨β, hβ, eβ⟩ := exists_slope_eq (f := profB)
    (fun u hu => exists_hasDerivAt_profB (abs_le.2 hu)) (abs_le.1 hb) (abs_le.1 hb')
  obtain ⟨-, -, hB⟩ := prof_bounds ha hb
  obtain ⟨hA, hC, -⟩ := prof_bounds ha' hb'
  have hs0 : 0 ≤ s := smoothTransition.nonneg _
  have hs1 : s ≤ 1 := smoothTransition.le_one _
  -- the symmetrised differential of the composite is positive
  have key : (1 - s) * ((a - a') ^ 2 + (b - b') ^ 2) +
      s * (α * profB b * (a - a') ^ 2 +
        (profA a' * β + γ * profB b) * ((a - a') * (b - b')) +
        profC a' * β * (b - b') ^ 2) = 0 := by
    linear_combination (a - a') * h0 + (b - b') * h1 - s * profB b * (a - a') * eα -
      s * profA a' * (a - a') * eβ - s * profB b * (b - b') * eγ -
      s * profC a' * (b - b') * eβ
  obtain ⟨hu, hv⟩ := eq_zero_of_symmetrisation hs0 hs1
    (mul_le_mul (a := (9 / 10 : ℝ)) hα.1 hB.1 (by norm_num) (by linarith [hα.1]))
    (abs_le_of_bounds hA hβ hγ hB)
    (mul_le_mul_neg hC hβ) key
  exact ⟨sub_eq_zero.1 hu, sub_eq_zero.1 hv⟩

/-- A stage sends exactly the boundary line to the boundary line. -/
theorem stage_mem_boundary_iff (t : ℝ) (x : EuclideanHalfSpace 2) :
    stage t x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
      x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [Surface.HalfSpace.mem_boundary_iff, Surface.HalfSpace.mem_boundary_iff, stage_val_zero]
  have hp := squeeze_nonneg (firstTime t) x.2
  set s := secondTime t with hs
  have hs0 : 0 ≤ s := smoothTransition.nonneg _
  have hs1 : s ≤ 1 := smoothTransition.le_one _
  constructor
  · intro h
    refine (squeeze_eq_zero_iff (firstTime t) _).1 (le_antisymm ?_ hp)
    by_contra hlt
    rw [not_le] at hlt
    have hA : 0 < profA (squeeze (firstTime t) (x.1 0)) := by
      unfold profA
      positivity
    have hB : 0 < profB (squeeze (firstTime t) (x.1 1)) := by
      have := quarter_lt_radius (8 * squeeze (firstTime t) (x.1 1))
      unfold profB
      linarith
    simp only [stageFst, ← hs] at h
    rcases hs0.eq_or_lt with e | e
    · rw [← e] at h
      linarith
    · nlinarith [mul_pos e (mul_pos hA hB), mul_nonneg (sub_nonneg.2 hs1) hlt.le]
  · intro h
    simp [stageFst, profA, (squeeze_eq_zero_iff (firstTime t) _).2 h]

/-- The derivative of a coordinate of the family as a product of functions of one coordinate. -/
theorem hasFDerivAt_coord_combination (c s : ℝ) {P A B : ℝ → ℝ} {P' A' B' : ℝ}
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (hP : HasDerivAt P P' (v i))
    (hA : HasDerivAt A A' (v 0)) (hB : HasDerivAt B B' (v 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => c * P (u i) + s * (A (u 0) * B (u 1)))
      (c • (P' • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        s • (A (v 0) • (B' • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
          B (v 1) • (A' • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))) v :=
  ((hP.comp_hasFDerivAt v
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).const_mul c).add
    ((hasFDerivAt_mul_coord v hA hB).const_mul s)

/-- Every stage preserves the standard orientation. -/
theorem preserves_stage (t : ℝ) : halfPlaneOrientation.Preserves halfPlaneOrientation
    (stage t) := by
  intro x
  obtain ⟨p0, hp0, dp0⟩ := exists_hasDerivAt_squeeze (firstTime t) (x.1 0)
  obtain ⟨p1, hp1, dp1⟩ := exists_hasDerivAt_squeeze (firstTime t) (x.1 1)
  set a := squeeze (firstTime t) (x.1 0) with ha
  set b := squeeze (firstTime t) (x.1 1) with hb
  have hA : HasDerivAt profA ((1 - a) / (1 + a) ^ 3) a :=
    hasDerivAt_profA (squeeze_nonneg _ x.2)
  have hC : HasDerivAt profC (2 / (1 + a) ^ 2) a := hasDerivAt_profC (squeeze_nonneg _ x.2)
  have hB : HasDerivAt profB (-2 / (1 + (8 * b) ^ 2)) b := hasDerivAt_profB b
  have cA : HasDerivAt (fun u => profA (squeeze (firstTime t) u))
      ((1 - a) / (1 + a) ^ 3 * p0) (x.1 0) := by
    have hc := hA.comp (x.1 0) dp0
    exact hc
  have cC : HasDerivAt (fun u => profC (squeeze (firstTime t) u))
      (2 / (1 + a) ^ 2 * p0) (x.1 0) := by
    have hc := hC.comp (x.1 0) dp0
    exact hc
  have cB : HasDerivAt (fun u => profB (squeeze (firstTime t) u))
      (-2 / (1 + (8 * b) ^ 2) * p1) (x.1 1) := by
    have hc := hB.comp (x.1 1) dp1
    exact hc
  refine (preservesAt_halfPlane_of_hasFDerivAt (G := stage t)
    (Q := fun v => !₂[stageFst t (v 0) (v 1), stageSnd t (v 0) (v 1)]) (fun y => rfl) x
    (hasFDerivAt_coord_combination (1 - secondTime t) (secondTime t)
      (P := squeeze (firstTime t)) (A := fun u => profA (squeeze (firstTime t) u))
      (B := fun u => profB (squeeze (firstTime t) u)) x.1 0 dp0
      cA cB)
    (hasFDerivAt_coord_combination (1 - secondTime t) (secondTime t)
      (P := squeeze (firstTime t)) (A := fun u => profC (squeeze (firstTime t) u))
      (B := fun u => profB (squeeze (firstTime t) u)) x.1 1 dp1
      cC cB) ?_).2
  simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul,
    Fin.isValue, zero_ne_one, one_ne_zero, if_false, mul_zero, mul_one, add_zero,
    zero_add, if_true]
  rcases eq_or_ne (secondTime t) 0 with ht | ht
  · simp [ht, mul_pos hp0 hp1]
  obtain ⟨ha', hb'⟩ := squeeze_mem_square (t := t) x.2 (x.1 1) ht
  obtain ⟨hA0, hC0, hB0⟩ := prof_bounds ha' hb'
  rw [← ha] at ha' hA0 hC0
  rw [← hb] at hb' hB0
  have hs0 : 0 < secondTime t := lt_of_le_of_ne (smoothTransition.nonneg _) (Ne.symm ht)
  have hs1 : 0 ≤ 1 - secondTime t := sub_nonneg.2 (smoothTransition.le_one _)
  have hdA : 0 < (1 - a) / (1 + a) ^ 3 :=
    div_pos (by linarith [ha'.2]) (pow_pos (by linarith [ha'.1]) 3)
  have hdC : 0 < 2 / (1 + a) ^ 2 := div_pos two_pos (pow_pos (by linarith [ha'.1]) 2)
  have hdB : -2 / (1 + (8 * b) ^ 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  set dA := (1 - a) / (1 + a) ^ 3
  set dC := 2 / (1 + a) ^ 2
  set dB := -2 / (1 + (8 * b) ^ 2)
  set s := secondTime t
  have d00 : 0 < (1 - s) * p0 + s * (profB b * (dA * p0)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs1 hp0.le)
      (mul_pos hs0 (mul_pos (by linarith) (mul_pos hdA hp0)))
  have d11 : 0 < (1 - s) * p1 + s * (profC a * (dB * p1)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs1 hp1.le)
      (mul_pos hs0 (mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hdB hp1)))
  have d01 : s * (profA a * (dB * p1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs0.le
      (mul_nonpos_of_nonneg_of_nonpos hA0.1 (mul_neg_of_neg_of_pos hdB hp1).le)
  have d10 : 0 ≤ s * (profB b * (dC * p0)) :=
    mul_nonneg hs0.le (mul_nonneg (by linarith) (mul_pos hdC hp0).le)
  nlinarith [mul_pos d00 d11, mul_nonpos_of_nonpos_of_nonneg d01 d10]

/-- Every stage is an embedding of surfaces with boundary of the half-plane into itself. -/
theorem isMarkedEmbedding_stage (t : ℝ) :
    IsMarkedEmbedding halfPlaneOrientation halfPlaneOrientation
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (stage t) where
  contMDiff := contMDiff_stage_apply t
  injective := stage_injective t
  preserves := preserves_stage t
  boundary x hx := (stage_mem_boundary_iff t x).2 hx
  mapsTo x hx := (stage_mem_boundary_iff t x).2 hx
  component x hx y hy _ := by
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn hx,
      isPreconnected_boundary_halfPlane.connectedComponentIn hy]

/-! ### The embedding in the bigon -/

/-- The half-plane squeezed into a small square and put at the left edge of the bigon. -/
def toBigon (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × ℝ :=
  Bigon.leftChart 8 0 (stage (1 / 2) x)

/-- At half time the family is the full squeeze. -/
theorem times_half : firstTime (1 / 2) = 1 ∧ secondTime (1 / 2) = 0 :=
  ⟨smoothTransition.one_of_one_le (by norm_num), smoothTransition.zero_of_nonpos (by norm_num)⟩

/-- The half-plane lands at the left edge of the bigon. -/
theorem toBigon_fst_lt_one (x : EuclideanHalfSpace 2) : ((toBigon x).1 : ℝ) < 1 := by
  rw [toBigon, Bigon.leftChart_fst_coe, div_lt_one (by linarith [(stage (1 / 2) x).2])]
  linarith

/-- The embedding of the half-plane in the bigon is an embedding of surfaces with boundary. -/
theorem isMarkedEmbedding_toBigon :
    IsMarkedEmbedding halfPlaneOrientation Bigon.orientation
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) toBigon := by
  have hL := Bigon.isOrientedHalfDisc_leftChart (a := 8) (by norm_num) 0
  have hbd : ∀ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
      toBigon x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun x hx =>
    (hL.2.2.2 _).2 ((Surface.HalfSpace.mem_boundary_iff _).1 ((stage_mem_boundary_iff _ x).2 hx))
  refine ⟨hL.1.comp (contMDiff_stage_apply _), fun x y h => stage_injective (1 / 2) ?_, fun x => ?_,
    hbd, hbd, fun x hx y hy _ => ?_⟩
  · refine hL.2.2.1 ?_ ?_ h <;> intro k <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, stage_val_zero, stage_val_one, stageFst,
        stageSnd, times_half.1, times_half.2, one_mul, zero_mul, add_zero, sub_zero] <;>
      exact (abs_squeeze_one_le _).trans (by norm_num)
  · exact Manifold.Orientation.PreservesAt.comp (hL.2.1 _) (preserves_stage _ x)
      (hL.1.mdifferentiableAt (by simp)) ((contMDiff_stage_apply _).mdifferentiableAt (by simp))
  · rw [isPreconnected_boundary_halfPlane.connectedComponentIn hx,
      isPreconnected_boundary_halfPlane.connectedComponentIn hy]

/-- The bigon around the origin of the half-plane, without marked points. -/
theorem isMarkedEmbedding_bigonCorner :
    IsMarkedEmbedding Bigon.orientation halfPlaneOrientation ∅ ∅ bigonCorner where
  contMDiff := contMDiff_bigonCorner
  injective := bigonCorner_injective
  preserves := preserves_bigonCorner
  boundary b hb := (Surface.HalfSpace.mem_boundary_iff _).2
    ((bigonCorner_val_zero_eq_zero_iff b).2 ((mem_boundary_strip_iff b).1 hb))
  mapsTo _ h := absurd h (notMem_empty _)
  component _ h := absurd h (notMem_empty _)

/-- The composite is the end of the family. -/
theorem bigonCorner_toBigon (x : EuclideanHalfSpace 2) : bigonCorner (toBigon x) = stage 1 x := by
  have h1 : firstTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have h2 : secondTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hx : (0 : ℝ) ≤ squeeze 1 (x.1 0) := squeeze_nonneg 1 x.2
  have hne : (1 : ℝ) + squeeze 1 (x.1 0) ≠ 0 := by linarith
  have hy : ((toBigon x).1 : ℝ) = squeeze 1 (x.1 0) / (1 + squeeze 1 (x.1 0)) := by
    rw [toBigon, Bigon.leftChart_fst_coe, stage_val_zero, stageFst, times_half.1, times_half.2]
    ring
  have hy' : (toBigon x).2 = 8 * squeeze 1 (x.1 1) := by
    change 8 * (stage (1 / 2) x).1 1 + 0 = _
    rw [stage_val_one, stageSnd, times_half.1, times_half.2]
    ring
  apply Subtype.ext
  ext i
  fin_cases i
  · change (bigonCorner (toBigon x)).val 0 = (stage 1 x).1 0
    rw [bigonCorner_val_zero, stage_val_zero, hy, hy']
    simp only [stageFst, h1, h2, profA, profB, sub_self, zero_mul, zero_add, one_mul]
    field_simp
    ring
  · change (bigonCorner (toBigon x)).val 1 = (stage 1 x).1 1
    rw [bigonCorner_val_one, stage_val_one, hy, hy']
    simp only [stageSnd, h1, h2, profC, profB, sub_self, zero_mul, zero_add, one_mul]

/-- **A stated tangle of the half-plane is isotopic to its image through the bigon.** -/
theorem isotopicB_image {L : Type*}
    {T U : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L}
    (hU : U.1.1 = Prod.map (bigonCorner ∘ toBigon) id '' T.1.1)
    (hU' : ∀ l, U.1.2 l = Prod.map (bigonCorner ∘ toBigon) id '' T.1.2 l) : T.IsotopicB U := by
  have h := StatedTangle.isotopicB_mapEmbedding_of_family contMDiff_stage
    (fun t _ => isMarkedEmbedding_stage t) stage_zero T
  have e : bigonCorner ∘ toBigon = stage 1 := funext bigonCorner_toBigon
  have hUeq : U = T.mapEmbedding (isMarkedEmbedding_stage 1) := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hU, StatedTangle.mapEmbedding_fst, e]
    · rw [hU' l, StatedTangle.mapEmbedding_snd, e]
  rw [hUeq]
  exact h

end Skein.HalfPlaneSqueeze

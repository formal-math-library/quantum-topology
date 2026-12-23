import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Profiles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic

/-!
# Squeezing the plane towards the feet of bands

A path of embeddings of the plane starts at the identity, squeezes each foot at height one towards
its middle, then moves everything outside the middles of the feet below height `1 / 16`, and last
raises the feet to the levels of their bands by an affine change of height over the plane. The part
below height `1 / 32` rests.

## Main definitions

* `Canon.SlabModel.feetScale`, `Canon.SlabModel.levelTime`, `Canon.SlabModel.FeetSqueeze`

## Main results

* `Canon.SlabModel.exists_feetSqueeze`
-/

noncomputable section

open scoped ContDiff
open Set Filter Real

namespace Canon.SlabModel

/-- The factor by which the feet are squeezed at the time `u`. -/
def feetScale (u : ℝ) : ℝ := 1 - 7 / 8 * smoothTransition (3 * u)

/-- How far the levels have been reached at the time `u`. -/
def levelTime (u : ℝ) : ℝ := smoothTransition (3 * u - 2)

lemma feetScale_mem (u : ℝ) : feetScale u ∈ Icc (1 / 8 : ℝ) 1 := by
  have := smoothTransition.nonneg (3 * u)
  have := smoothTransition.le_one (3 * u)
  unfold feetScale
  constructor <;> linarith

lemma levelTime_mem (u : ℝ) : levelTime u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma contDiff_feetScale : ContDiff ℝ ∞ feetScale :=
  contDiff_const.sub (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

lemma contDiff_levelTime : ContDiff ℝ ∞ levelTime :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma feetScale_eq_of_levelTime_ne {u : ℝ} (hu : levelTime u ≠ 0) : feetScale u = 1 / 8 := by
  have : 2 / 3 < u := by
    by_contra hc
    exact hu (smoothTransition.zero_of_nonpos (by linarith))
  rw [feetScale, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The start of the heights of the band `j` at the time `u`. -/
def levelStart {h : ℕ} (j : Fin h) (u : ℝ) : ℝ :=
  levelTime u * (bandLevel j - bandLevelRadius h)

/-- The factor of the heights over a band at the time `u`. -/
def levelFactor (h : ℕ) (u : ℝ) : ℝ := 1 - levelTime u * (1 - 2 * bandLevelRadius h)

/-- Convex combinations of heights and levels are heights. -/
lemma level_coefficient_bounds {h : ℕ} (j : Fin h) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    0 ≤ k * (bandLevel j - bandLevelRadius h) ∧ 0 < 1 - k * (1 - 2 * bandLevelRadius h) ∧
      k * (bandLevel j - bandLevelRadius h) + (1 - k * (1 - 2 * bandLevelRadius h)) ≤ 1 := by
  have hr := bandLevelRadius_pos h
  obtain ⟨h1, h2⟩ := bandHeights_subset j
    (show bandLevel j ∈ bandHeights j from ⟨by linarith, by linarith⟩)
  have hr' : bandLevelRadius h ≤ 1 / 16 := by
    unfold bandLevelRadius
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
  refine ⟨mul_nonneg hk.1 (by linarith), by nlinarith [hk.1, hk.2], ?_⟩
  nlinarith [hk.1, hk.2]

/-- A path of embeddings of the plane with affine changes of height that squeezes towards the feet
at `P` of half width `w`. -/
structure FeetSqueeze {h : ℕ} (P : Fin h × Bool → ℝ) (w : ℝ) where
  /-- The path of embeddings. -/
  toFun : ℝ → ℂ → ℂ
  /-- Where the heights start. -/
  start : ℝ → ℂ → ℝ
  /-- The factor of the heights. -/
  factor : ℝ → ℂ → ℝ
  smooth : ContDiff ℝ ∞ fun q : ℝ × ℂ => toFun q.1 q.2
  smooth_start : ContDiff ℝ ∞ fun q : ℝ × ℂ => start q.1 q.2
  smooth_factor : ContDiff ℝ ∞ fun q : ℝ × ℂ => factor q.1 q.2
  injective : ∀ u, Function.Injective (toFun u)
  differential : ∀ u z, Function.Injective (fderiv ℝ (toFun u) z)
  bounds : ∀ u z, 0 ≤ start u z ∧ 0 < factor u z ∧ start u z + factor u z ≤ 1
  zero : ∀ z, toFun 0 z = z ∧ start 0 z = 0 ∧ factor 0 z = 1
  rests : ∀ u z, z.im ≤ 1 / 32 → toFun u z = z ∧ start u z = 0 ∧ factor u z = 1
  im_le : ∀ u z, (toFun u z).im ≤ max z.im (1 / 16)
  /-- Near the top of a foot the path only squeezes it and changes the heights to its level. -/
  near_foot : ∀ u a z, |z.re - P a| < w → 3 / 4 < z.im →
    toFun u z = ⟨P a + feetScale u * (z.re - P a), z.im⟩ ∧
      start u z = levelStart a.1 u ∧ factor u z = levelFactor h u
  re_eq : ∀ u z, z.im ≤ 2 / 3 → (toFun u z).re = z.re
  re_foot : ∀ u a z, |z.re - P a| < w →
    ∃ c ∈ Icc (0 : ℝ) 1, (toFun u z).re = P a + c * (z.re - P a)
  /-- Only what is squeezed moves down. -/
  moved_down : ∀ u z, (toFun u z).im = z.im ∨
    ∀ a, |z.re - P a| < w → 73 / 100 < z.im → |(toFun u z).re - P a| < w / 2
  /-- Above height `1 / 16` the heights change only in the middle of a foot. -/
  high : ∀ u z, 1 / 16 < (toFun u z).im → start u z = 0 ∧ factor u z = 1 ∨
    73 / 100 < z.im ∧ ∃ a, |(toFun u z).re - P a| < w / 2 ∧
      start u z = levelStart a.1 u ∧ factor u z = levelFactor h u
  /-- At the end what is above height `1 / 16` is in the middle of a foot, at its level. -/
  finish : ∀ z, (toFun 1 z).im ≤ 1 / 16 ∨ ∃ a, |(toFun 1 z).re - P a| < w / 2 ∧
    start 1 z = levelStart a.1 1 ∧ factor 1 z = levelFactor h 1

/-- A bump: `1` within `a`, `0` from `b` on. -/
private def bump (a b v : ℝ) : ℝ := smoothTransition ((b ^ 2 - v ^ 2) / (b ^ 2 - a ^ 2))

private lemma contDiff_bump (a b : ℝ) : ContDiff ℝ ∞ (bump a b) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private lemma bump_one {a b v : ℝ} (hab : a ^ 2 < b ^ 2) (hv : |v| ≤ a) : bump a b v = 1 := by
  refine smoothTransition.one_of_one_le ?_
  rw [one_le_div (by linarith)]
  nlinarith [sq_abs v, abs_nonneg v]

private lemma bump_zero {a b v : ℝ} (hab : a ^ 2 < b ^ 2) (hb : 0 ≤ b) (hv : b ≤ |v|) :
    bump a b v = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs v]) (by linarith))

private lemma abs_lt_of_bump_ne {a b v : ℝ} (hab : a ^ 2 < b ^ 2) (hb : 0 ≤ b)
    (hv : bump a b v ≠ 0) : |v| < b := by
  by_contra hc
  exact hv (bump_zero hab hb (not_lt.1 hc))

/-- A bump times the variable grows at most at the rate of the bump. -/
private lemma deriv_bump_mul_le {a b : ℝ} (hab : a ^ 2 < b ^ 2) (v : ℝ) :
    deriv (fun t => bump a b t * t) v ≤ bump a b v := by
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h : HasDerivAt (fun t => bump a b t * t)
      (deriv smoothTransition ((b ^ 2 - v ^ 2) / (b ^ 2 - a ^ 2)) *
        (-(((2 : ℕ) : ℝ) * v ^ (2 - 1) * 1) / (b ^ 2 - a ^ 2)) * v + bump a b v * 1) v :=
    (((hT.differentiable (by simp) _).hasDerivAt.comp v
      ((((hasDerivAt_id' v).pow 2).const_sub (b ^ 2)).div_const _)).mul (hasDerivAt_id' v))
  rw [h.deriv]
  have h1 : 0 ≤ deriv smoothTransition ((b ^ 2 - v ^ 2) / (b ^ 2 - a ^ 2)) :=
    smoothTransition.monotone.deriv_nonneg
  have h2 : 0 < b ^ 2 - a ^ 2 := by linarith
  have h3 : deriv smoothTransition ((b ^ 2 - v ^ 2) / (b ^ 2 - a ^ 2)) *
      (-(((2 : ℕ) : ℝ) * v ^ (2 - 1) * 1) / (b ^ 2 - a ^ 2)) * v ≤ 0 := by
    rw [mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos h1 ?_
    rw [div_mul_eq_mul_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ h2.le
    norm_num
    nlinarith [sq_nonneg v]
  linarith

/-- A map that moves each line of points at one height along itself is immersed. -/
private lemma injective_fderiv_horizontal {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ}
    (hd : 0 < deriv (fun t : ℝ => f ⟨t, z.im⟩) z.re) :
    Function.Injective (fderiv ℝ (fun v : ℂ => (⟨f v, v.im⟩ : ℂ)) z) := by
  have hF := (hf.differentiable (by simp) z).hasFDerivAt
  rw [show fderiv ℝ (fun v : ℂ => (⟨f v, v.im⟩ : ℂ)) z = _ from
    (Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      (hF.prodMk Complex.imCLM.hasFDerivAt)).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff] at hv
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have hv0 : v = v.re • (1 : ℂ) := Complex.ext (by simp) (by simpa using h2)
  have hline : HasDerivAt (fun t : ℝ => f ⟨t, z.im⟩) (fderiv ℝ f z 1) z.re := by
    have hγ : HasDerivAt (fun t : ℝ => (⟨t, z.im⟩ : ℂ)) 1 z.re :=
      (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt z.re
        (show HasDerivAt (fun t : ℝ => (t, z.im)) (1, 0) z.re from
          (hasDerivAt_id' z.re).prodMk (hasDerivAt_const z.re z.im))).congr_deriv
          (Complex.ext (by simp) (by simp))
    exact hF.comp_hasDerivAt z.re hγ
  rw [hv0, map_smul, smul_eq_mul, ← hline.deriv] at h1
  rw [hv0, (mul_eq_zero.1 h1).resolve_right hd.ne', zero_smul]

/-- A map that moves each line of points over one point along itself is immersed. -/
private lemma injective_fderiv_vertical {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ}
    (hd : 0 < deriv (fun t : ℝ => f ⟨z.re, t⟩) z.im) :
    Function.Injective (fderiv ℝ (fun v : ℂ => (⟨v.re, f v⟩ : ℂ)) z) := by
  have hF := (hf.differentiable (by simp) z).hasFDerivAt
  rw [show fderiv ℝ (fun v : ℂ => (⟨v.re, f v⟩ : ℂ)) z = _ from
    (Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      (Complex.reCLM.hasFDerivAt.prodMk hF)).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff] at hv
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have hv0 : v = v.im • Complex.I := Complex.ext (by simpa using h1) (by simp)
  have hline : HasDerivAt (fun t : ℝ => f ⟨z.re, t⟩) (fderiv ℝ f z Complex.I) z.im := by
    have hγ : HasDerivAt (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) Complex.I z.im :=
      (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt z.im
        (show HasDerivAt (fun t : ℝ => (z.re, t)) (0, 1) z.im from
          (hasDerivAt_const z.im z.re).prodMk (hasDerivAt_id' z.im))).congr_deriv
          (Complex.ext (by simp) (by simp))
    exact hF.comp_hasDerivAt z.im hγ
  rw [hv0, map_smul, smul_eq_mul, ← hline.deriv] at h2
  rw [hv0, (mul_eq_zero.1 h2).resolve_right hd.ne', zero_smul]

/-- Separated feet have room round them. -/
private lemma exists_room {ι : Type*} [Finite ι] {P : ι → ℝ} {w : ℝ}
    (hP : Pairwise fun a b => 2 * w < |P a - P b|) :
    ∃ R, w < R ∧ Pairwise fun a b => 2 * R ≤ |P a - P b| := by
  rcases isEmpty_or_nonempty {ab : ι × ι // ab.1 ≠ ab.2} with hE | hE
  · exact ⟨w + 1, by linarith, fun a b hab => hE.elim ⟨(a, b), hab⟩⟩
  · obtain ⟨m, hm⟩ := Finite.exists_min fun ab : {ab : ι × ι // ab.1 ≠ ab.2} =>
      |P ab.1.1 - P ab.1.2|
    exact ⟨|P m.1.1 - P m.1.2| / 2, by linarith [hP m.2],
      fun a b hab => by linarith [hm ⟨(a, b), hab⟩]⟩

/-- Separated feet have a squeeze. -/
theorem exists_feetSqueeze {h : ℕ} {P : Fin h × Bool → ℝ} {w : ℝ} (hw : 0 < w)
    (hP : Pairwise fun a b => 2 * w < |P a - P b|) : Nonempty (FeetSqueeze P w) := by
  obtain ⟨R, hwR, hR⟩ := exists_room hP
  have hR0 : 0 < R := hw.trans hwR
  have huniq : ∀ {y : ℝ} {a b : Fin h × Bool}, |y - P a| < R → |y - P b| < R → a = b := by
    intro y a b ha hb
    by_contra hab
    have h2 := abs_sub_le (P a) y (P b)
    rw [abs_sub_comm (P a) y] at h2
    linarith [hR hab]
  obtain ⟨g, hg, hgd, hgf, hgb⟩ := exists_bounded_squeeze (show (1 / 32 : ℝ) < 1 / 16 by norm_num)
  let T := smoothTransition
  have hT : ContDiff ℝ ∞ T := smoothTransition.contDiff
  have hbR : w ^ 2 < R ^ 2 := pow_lt_pow_left₀ hwR hw.le two_ne_zero
  have hbk : (w / 4) ^ 2 < (3 / 8 * w) ^ 2 := by nlinarith
  have hbm : (3 / 8 * w) ^ 2 < (w / 2) ^ 2 := by nlinarith
  -- the parts
  let κ : ℝ → ℝ := fun y => T ((y - 2 / 3) * 16)
  let e : ℝ → ℝ := fun y => T ((y - 735 / 1000) * 100)
  let μ : ℝ → ℝ := fun y => T (32 * y - 1)
  let l : ℝ → ℂ → ℝ := fun u z =>
    z.re - (1 - feetScale u) * κ z.im * ∑ a, bump w R (z.re - P a) * (z.re - P a)
  let L : ℝ → ℂ → ℂ := fun u z => ⟨l u z, z.im⟩
  let k : ℝ → ℝ := fun X => ∑ a, bump (w / 4) (3 / 8 * w) (X - P a)
  let m : ℝ → ℂ → ℝ := fun u z =>
    z.im - T (3 * u - 1) * ((1 - k z.re * e z.im) * (z.im - g z.im))
  let M : ℝ → ℂ → ℂ := fun u z => ⟨z.re, m u z⟩
  let D : ℝ → ℂ → ℂ := fun u z => M u (L u z)
  let β : Fin h × Bool → ℂ → ℝ := fun a z => μ z.im * bump (3 / 8 * w) (w / 2) (z.re - P a)
  let c : ℝ → ℂ → ℝ := fun u z =>
    levelTime u * ∑ a, β a (D u z) * (bandLevel a.1 - bandLevelRadius h)
  let d : ℝ → ℂ → ℝ := fun u z =>
    1 - levelTime u * ∑ a, β a (D u z) * (1 - 2 * bandLevelRadius h)
  -- sums of separated bumps have one term
  have hsum : ∀ {r R' : ℝ} {y : ℝ} (f : Fin h × Bool → ℝ), r ^ 2 < R' ^ 2 → 0 ≤ R' → R' ≤ R →
      ∀ a, |y - P a| < R → ∑ b, bump r R' (y - P b) * f b = bump r R' (y - P a) * f a :=
    fun {r R' y} f hr h0 hle a ha => Finset.sum_eq_single a (fun b _ hba => by
      rw [bump_zero hr h0 ?_, zero_mul]
      by_contra hc
      exact hba (huniq (lt_of_lt_of_le (not_le.1 hc) hle) ha))
      (fun hh => absurd (Finset.mem_univ a) hh)
  have hsum0 : ∀ {r R' : ℝ} {y : ℝ} (f : Fin h × Bool → ℝ), r ^ 2 < R' ^ 2 → 0 ≤ R' →
      (∀ b, R' ≤ |y - P b|) → ∑ b, bump r R' (y - P b) * f b = 0 :=
    fun {r R' y} f hr h0 hy => Finset.sum_eq_zero fun b _ => by
      rw [bump_zero hr h0 (hy b), zero_mul]
  have hk : ∀ y, k y ∈ Icc (0 : ℝ) 1 ∧ ∀ a, |y - P a| < R →
      k y = bump (w / 4) (3 / 8 * w) (y - P a) := by
    intro y
    have h1 : ∀ a, |y - P a| < R → k y = bump (w / 4) (3 / 8 * w) (y - P a) := fun a ha => by
      simpa [k] using hsum (fun _ => (1 : ℝ)) hbk (by linarith) (by linarith) a ha
    refine ⟨?_, h1⟩
    by_cases hy : ∃ a, |y - P a| < R
    · obtain ⟨a, ha⟩ := hy
      rw [h1 a ha]
      exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    · push Not at hy
      have := hsum0 (fun _ => (1 : ℝ)) hbk (by linarith) fun b => le_trans (by linarith) (hy b)
      simp only [mul_one] at this
      simp [k, this]
  have hke : ∀ y y', k y * e y' ∈ Icc (0 : ℝ) 1 := fun y y' =>
    ⟨mul_nonneg (hk y).1.1 (smoothTransition.nonneg _),
      mul_le_one₀ (hk y).1.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
  -- the stages are increasing
  have hcoef : ∀ u y, (1 - feetScale u) * κ y ∈ Icc (0 : ℝ) (7 / 8) := fun u y => by
    obtain ⟨h1, h2⟩ := feetScale_mem u
    have h3 : 0 ≤ κ y := smoothTransition.nonneg _
    have h4 : κ y ≤ 1 := smoothTransition.le_one _
    constructor <;> nlinarith
  have hsumd : ∀ y, deriv (fun t => ∑ a, bump w R (t - P a) * (t - P a)) y ≤ 1 := by
    intro y
    have hone : ∀ a, HasDerivAt (fun t => bump w R (t - P a) * (t - P a))
        (deriv (fun t => bump w R t * t) (y - P a)) y := fun a => by
      have hd : Differentiable ℝ fun t => bump w R t * t :=
        ((contDiff_bump w R).mul contDiff_id).differentiable (by simp)
      exact ((hd _).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const (P a))).congr_deriv
        (mul_one _)
    rw [(HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hone a).deriv]
    refine (Finset.sum_le_sum fun a _ => deriv_bump_mul_le hbR _).trans ?_
    by_cases hy : ∃ a, |y - P a| < R
    · obtain ⟨a, ha⟩ := hy
      have := hsum (fun _ => (1 : ℝ)) hbR hR0.le le_rfl a ha
      simp only [mul_one] at this
      rw [this]
      exact smoothTransition.le_one _
    · push Not at hy
      have := hsum0 (fun _ => (1 : ℝ)) hbR hR0.le hy
      simp only [mul_one] at this
      rw [this]
      norm_num
  have hl : ∀ u y X, 0 < deriv (fun t : ℝ => l u ⟨t, y⟩) X := fun u y X => by
    have hS : DifferentiableAt ℝ (fun t => ∑ a, bump w R (t - P a) * (t - P a)) X :=
      (ContDiff.sum fun a _ => ((contDiff_bump w R).comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_id.sub contDiff_const) :
        ContDiff ℝ ∞ fun t => ∑ a, bump w R (t - P a) * (t - P a)).differentiable (by simp) X
    have hd : HasDerivAt (fun t : ℝ => l u ⟨t, y⟩)
        (1 - (1 - feetScale u) * κ y * deriv (fun t => ∑ a, bump w R (t - P a) * (t - P a)) X)
        X :=
      (hasDerivAt_id' X).sub (hS.hasDerivAt.const_mul ((1 - feetScale u) * κ y))
    rw [hd.deriv]
    obtain ⟨h1, h2⟩ := hcoef u y
    nlinarith [hsumd X]
  have hm : ∀ u X y, 0 < deriv (fun t : ℝ => m u ⟨X, t⟩) y := fun u X y => by
    have he : ContDiff ℝ ∞ e := hT.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
    have hd : HasDerivAt (fun t : ℝ => m u ⟨X, t⟩)
        (1 - T (3 * u - 1) * (-(k X * deriv e y) * (y - g y) +
          (1 - k X * e y) * (1 - deriv g y))) y :=
      (hasDerivAt_id' y).sub (((((he.differentiable (by simp) y).hasDerivAt.const_mul
        (k X)).const_sub 1).mul ((hasDerivAt_id' y).sub
          (hg.differentiable (by simp) y).hasDerivAt)).const_mul _)
    rw [hd.deriv]
    have h1 : 0 ≤ deriv e y := by
      refine Monotone.deriv_nonneg fun a b hab => smoothTransition.monotone ?_
      nlinarith
    have h2 : 0 ≤ k X * deriv e y * (y - g y) := by
      rcases le_or_gt (y - g y) 0 with hle | hgt
      · have hy : y < 1 / 16 := by linarith [hgb y]
        have : e =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [eventually_lt_nhds (show y < 735 / 1000 by linarith)] with t ht
          exact smoothTransition.zero_of_nonpos (by nlinarith)
        simp [this.deriv_eq]
      · exact mul_nonneg (mul_nonneg (hk X).1.1 h1) hgt.le
    have hs0 : 0 ≤ T (3 * u - 1) := smoothTransition.nonneg _
    have hs1 : T (3 * u - 1) ≤ 1 := smoothTransition.le_one _
    obtain ⟨h3, h4⟩ := hke X y
    have hs : T (3 * u - 1) * (1 - k X * e y) ≤ 1 :=
      mul_le_one₀ hs1 (by linarith) (by linarith)
    have hs' : 0 ≤ T (3 * u - 1) * (1 - k X * e y) := mul_nonneg hs0 (by linarith)
    have := mul_nonneg hs0 h2
    rcases hs.lt_or_eq with hlt | heq
    · nlinarith [mul_nonneg hs' (hgd y).le]
    · nlinarith [hgd y]
  -- smoothness
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hls : ContDiff ℝ ∞ fun q : ℝ × ℂ => l q.1 q.2 :=
    hre.sub (((contDiff_const.sub (contDiff_feetScale.comp contDiff_fst)).mul
      (hT.comp ((him.sub contDiff_const).mul contDiff_const))).mul (ContDiff.sum fun a _ =>
        ((contDiff_bump w R).comp (hre.sub contDiff_const)).mul (hre.sub contDiff_const)))
  have hLs : ContDiff ℝ ∞ fun q : ℝ × ℂ => L q.1 q.2 :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hls.prodMk him)
  have hms : ContDiff ℝ ∞ fun q : ℝ × ℂ => m q.1 q.2 :=
    him.sub ((hT.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
      ((contDiff_const.sub ((ContDiff.sum fun a _ =>
        (contDiff_bump (w / 4) (3 / 8 * w)).comp (hre.sub contDiff_const)).mul
          (hT.comp ((him.sub contDiff_const).mul contDiff_const)))).mul (him.sub (hg.comp him))))
  have hMs : ContDiff ℝ ∞ fun q : ℝ × ℂ => M q.1 q.2 :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk hms)
  have hDs : ContDiff ℝ ∞ fun q : ℝ × ℂ => D q.1 q.2 :=
    hMs.comp (f := fun q : ℝ × ℂ => (q.1, L q.1 q.2)) (contDiff_fst.prodMk hLs)
  have hβs : ∀ a, ContDiff ℝ ∞ fun q : ℝ × ℂ => β a (D q.1 q.2) := fun a =>
    ((hT.comp ((contDiff_const.mul (Complex.imCLM.contDiff.comp hDs)).sub contDiff_const))).mul
      ((contDiff_bump _ _).comp ((Complex.reCLM.contDiff.comp hDs).sub contDiff_const))
  -- coefficients of the heights
  have hco : ∀ u z, (c u z = 0 ∧ d u z = 1) ∨ ∃ a, levelTime u ≠ 0 ∧ β a (D u z) ≠ 0 ∧
      c u z = levelTime u * β a (D u z) * (bandLevel a.1 - bandLevelRadius h) ∧
      d u z = 1 - levelTime u * β a (D u z) * (1 - 2 * bandLevelRadius h) := by
    intro u z
    by_cases hz : ∃ a, levelTime u * β a (D u z) ≠ 0
    · obtain ⟨a, ha⟩ := hz
      obtain ⟨hu, hb⟩ := mul_ne_zero_iff.1 ha
      have hother : ∀ b, b ≠ a → β b (D u z) = 0 := fun b hba => by
        by_contra hc
        exact hba (huniq
          ((abs_lt_of_bump_ne hbm (by linarith) (right_ne_zero_of_mul hc)).trans (by linarith))
          ((abs_lt_of_bump_ne hbm (by linarith) (right_ne_zero_of_mul hb)).trans (by linarith)))
      refine Or.inr ⟨a, hu, hb, ?_, ?_⟩ <;> simp only [c, d] <;>
        rw [Finset.sum_eq_single a (fun b _ hba => by rw [hother b hba, zero_mul])
          (fun hh => absurd (Finset.mem_univ a) hh)] <;> ring
    · push Not at hz
      refine Or.inl ⟨?_, ?_⟩ <;> simp only [c, d, Finset.mul_sum, ← mul_assoc, hz, zero_mul,
        Finset.sum_const_zero, sub_zero]
  have hlow : ∀ u z, z.im ≤ 1 / 32 → D u z = z := fun u z hz => by
    have h1 : L u z = z := Complex.ext (by
      simp [L, l, κ, T, smoothTransition.zero_of_nonpos
        (show (z.im - 2 / 3) * 16 ≤ 0 by linarith)]) rfl
    simp only [D, h1]
    exact Complex.ext rfl (by simp [M, m, hgf _ hz])
  have hDre : ∀ u z, (D u z).re = l u z := fun _ _ => rfl
  have hfoot : ∀ u a z, |z.re - P a| < w →
      l u z = P a + (1 - (1 - feetScale u) * κ z.im) * (z.re - P a) := fun u a z ha => by
    simp only [l]
    rw [hsum (fun b => z.re - P b) hbR hR0.le le_rfl a (ha.trans hwR),
      bump_one hbR ha.le]
    ring
  have hκ1 : ∀ y : ℝ, 73 / 100 ≤ y → κ y = 1 := fun y hy =>
    smoothTransition.one_of_one_le (by linarith)
  refine ⟨⟨D, c, d, hDs, ?_, ?_, fun u => ?_, fun u z => ?_, fun u z => ?_, fun z => ?_,
    fun u z hz => ?_, fun u z => ?_, fun u a z ha hz => ?_, fun u z hz => ?_,
    fun u a z ha => ?_, fun u z => ?_, fun u z hz => ?_, fun z => ?_⟩⟩
  · exact (contDiff_levelTime.comp contDiff_fst).mul (ContDiff.sum fun a _ =>
      (hβs a).mul contDiff_const)
  · exact contDiff_const.sub ((contDiff_levelTime.comp contDiff_fst).mul (ContDiff.sum fun a _ =>
      (hβs a).mul contDiff_const))
  · intro z z' hzz
    have hX : (L u z).re = (L u z').re := (congrArg Complex.re hzz :)
    have hY : m u (L u z) = m u (L u z') := congrArg Complex.im hzz
    have hy : z.im = z'.im := by
      have := (strictMono_of_deriv_pos (hm u (L u z).re)).injective
        (show m u ⟨(L u z).re, z.im⟩ = m u ⟨(L u z).re, z'.im⟩ from
          hY.trans (by rw [hX]))
      exact this
    exact Complex.ext ((strictMono_of_deriv_pos (hl u z.im)).injective
      (show l u ⟨z.re, z.im⟩ = l u ⟨z'.re, z.im⟩ from hX.trans (by rw [hy]))) hy
  · have hL : ContDiff ℝ ∞ (L u) := hLs.comp (contDiff_const.prodMk contDiff_id)
    have hM : ContDiff ℝ ∞ (M u) := hMs.comp (contDiff_const.prodMk contDiff_id)
    rw [show D u = M u ∘ L u from rfl,
      fderiv_comp z (hM.differentiable (by simp) _) (hL.differentiable (by simp) _)]
    exact (injective_fderiv_vertical (f := m u) (hms.comp (contDiff_const.prodMk contDiff_id))
      (hm u _ _)).comp (injective_fderiv_horizontal (f := l u)
        (hls.comp (contDiff_const.prodMk contDiff_id)) (hl u _ _))
  · rcases hco u z with ⟨h1, h2⟩ | ⟨a, -, -, h1, h2⟩
    · simp [h1, h2]
    · rw [h1, h2]
      exact level_coefficient_bounds a.1 ⟨mul_nonneg (levelTime_mem u).1
        (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)),
        mul_le_one₀ (levelTime_mem u).2 (mul_nonneg (smoothTransition.nonneg _)
          (smoothTransition.nonneg _)) (mul_le_one₀ (smoothTransition.le_one _)
            (smoothTransition.nonneg _) (smoothTransition.le_one _))⟩
  · have h0 : levelTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have h1 : feetScale 0 = 1 := by simp [feetScale, smoothTransition.zero]
    have h2 : T (3 * 0 - 1) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    refine ⟨Complex.ext ?_ ?_, ?_, ?_⟩
    · simp [D, M, L, l, h1]
    · show z.im - T (3 * 0 - 1) * ((1 - k (l 0 z) * e z.im) * (z.im - g z.im)) = z.im
      rw [h2, zero_mul, sub_zero]
    · simp [c, h0]
    · simp [d, h0]
  · have hD := hlow u z hz
    have hβ : ∀ a, β a (D u z) = 0 := fun a => by
      simp [β, hD, μ, T, smoothTransition.zero_of_nonpos (show 32 * z.im - 1 ≤ 0 by linarith)]
    exact ⟨hD, by simp [c, hβ], by simp [d, hβ]⟩
  · show z.im - T (3 * u - 1) * ((1 - k (L u z).re * e z.im) * (z.im - g z.im)) ≤ _
    have h1 : 0 ≤ T (3 * u - 1) := smoothTransition.nonneg _
    have h2 : T (3 * u - 1) ≤ 1 := smoothTransition.le_one _
    obtain ⟨h3, h4⟩ := hke (L u z).re z.im
    set s := T (3 * u - 1) * (1 - k (L u z).re * e z.im) with hs
    have hs0 : 0 ≤ s := mul_nonneg h1 (by linarith)
    have hs1 : s ≤ 1 := mul_le_one₀ h2 (by linarith) (by linarith)
    rw [← mul_assoc, ← hs]
    rcases le_or_gt (g z.im) z.im with hle | hgt
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith [hgb z.im])
  · have hκ := hκ1 z.im (by linarith)
    have hlz : l u z = P a + feetScale u * (z.re - P a) := by rw [hfoot u a z ha, hκ]; ring
    have he : e z.im = 1 := smoothTransition.one_of_one_le (by nlinarith)
    have hmz : m u (L u z) = z.im := by
      by_cases hs : T (3 * u - 1) = 0
      · simp [m, L, hs]
      · have h8 : feetScale u = 1 / 8 := by
          have : 1 / 3 < u := by
            by_contra hc
            exact hs (smoothTransition.zero_of_nonpos (by linarith))
          rw [feetScale, smoothTransition.one_of_one_le (by linarith)]
          norm_num
        have hab : |l u z - P a| ≤ w / 4 := by
          rw [hlz, add_sub_cancel_left, h8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          linarith
        show z.im - T (3 * u - 1) * ((1 - k (l u z) * e z.im) * (z.im - g z.im)) = z.im
        rw [(hk (l u z)).2 a (by linarith), bump_one hbk hab, he]
        ring
    have hD : D u z = ⟨P a + feetScale u * (z.re - P a), z.im⟩ := Complex.ext hlz hmz
    refine ⟨hD, ?_⟩
    by_cases hu : levelTime u = 0
    · simp [c, d, levelStart, levelFactor, hu]
    have hre8 : |(D u z).re - P a| ≤ 3 / 8 * w := by
      rw [hD, feetScale_eq_of_levelTime_ne hu]
      simp only [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith
    have hμ : μ (D u z).im = 1 := by
      rw [hD]; exact smoothTransition.one_of_one_le (by simp only; linarith)
    simp only [c, d, β, hμ, one_mul]
    rw [hsum (fun b => bandLevel b.1 - bandLevelRadius h) hbm (by linarith) (by linarith) a
      (by linarith), hsum (fun _ => 1 - 2 * bandLevelRadius h) hbm (by linarith) (by linarith) a
      (by linarith), bump_one hbm hre8, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  · simp [hDre, l, κ, T, smoothTransition.zero_of_nonpos
      (show (z.im - 2 / 3) * 16 ≤ 0 by linarith)]
  · refine ⟨_, ⟨?_, ?_⟩, (hDre u z).trans (hfoot u a z ha)⟩ <;>
      linarith [(hcoef u z.im).1, (hcoef u z.im).2]
  · by_cases hs : T (3 * u - 1) = 0
    · exact Or.inl (by simp [D, M, m, L, hs])
    · refine Or.inr fun a ha hz => ?_
      have : 1 / 3 < u := by
        by_contra hc
        exact hs (smoothTransition.zero_of_nonpos (by linarith))
      rw [hDre, hfoot u a z ha, hκ1 _ hz.le, feetScale,
        smoothTransition.one_of_one_le (by linarith), add_sub_cancel_left]
      norm_num [abs_mul]
      linarith
  · rcases hco u z with h0 | ⟨a, hu, hb, h1, h2⟩
    · exact Or.inl h0
    refine Or.inr ?_
    have hu' : 2 / 3 < u := by
      by_contra hc
      exact hu (smoothTransition.zero_of_nonpos (by linarith))
    have hm1 : T (3 * u - 1) = 1 := smoothTransition.one_of_one_le (by linarith)
    have hne : k (L u z).re ≠ 0 ∧ e z.im ≠ 0 := by
      refine mul_ne_zero_iff.1 fun h0 => ?_
      have : (D u z).im = g z.im := by simp [D, M, m, L, hm1, h0]
      linarith [hgb z.im]
    have hz' : 73 / 100 < z.im := by
      by_contra hc
      exact hne.2 (smoothTransition.zero_of_nonpos (by linarith))
    obtain ⟨a', ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.1
    have hlt : |(D u z).re - P a'| < 3 / 8 * w := abs_lt_of_bump_ne hbk (by linarith) ha'.2
    obtain rfl : a = a' := huniq
      ((abs_lt_of_bump_ne hbm (by linarith) (right_ne_zero_of_mul hb)).trans (by linarith))
      (hlt.trans (by linarith))
    have hβ : β a (D u z) = 1 := by
      simp only [β]
      rw [bump_one hbm hlt.le, mul_one]
      exact smoothTransition.one_of_one_le (by linarith)
    refine ⟨hz', a, hlt.trans (by linarith), ?_, ?_⟩
    · rw [h1, hβ, mul_one]; rfl
    · rw [h2, hβ, mul_one]; rfl
  · rcases le_or_gt (D 1 z).im (1 / 16) with hle | hgt
    · exact Or.inl hle
    refine Or.inr ?_
    have hu : levelTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    have hm1 : T (3 * 1 - 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
    have hne : k (L 1 z).re ≠ 0 := fun h0 => by
      have : (D 1 z).im = g z.im := by
        show z.im - T (3 * 1 - 1) * ((1 - k (L 1 z).re * e z.im) * (z.im - g z.im)) = _
        rw [hm1, h0]; ring
      linarith [hgb z.im]
    obtain ⟨a, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hlt : |(D 1 z).re - P a| < 3 / 8 * w := abs_lt_of_bump_ne hbk (by linarith) ha.2
    refine ⟨a, hlt.trans (by linarith), ?_⟩
    have hμ : μ (D 1 z).im = 1 := smoothTransition.one_of_one_le (by linarith)
    simp only [c, d, β, hμ, one_mul, levelStart, levelFactor]
    rw [hsum (fun b => bandLevel b.1 - bandLevelRadius h) hbm (by linarith) (by linarith) a
      (by linarith), hsum (fun _ => 1 - 2 * bandLevelRadius h) hbm (by linarith) (by linarith) a
      (by linarith), bump_one hbm hlt.le, one_mul, one_mul]
    exact ⟨rfl, rfl⟩

end Canon.SlabModel

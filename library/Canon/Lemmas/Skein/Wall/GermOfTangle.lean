/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TangleParamOpens
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Every stated tangle is the thin band of a germ

The bands with ends of a boundary tangle are given on the rectangle `[0, 1] × [-1, 1]` only, while
a germ of a tangle (`Skein.KRel.IsTangleGerm`) lives on the whole strip `[0, 1] × ℝ`.  Clamping
the transversal variable by a smooth function `Skein.KRel.bandClamp`, the identity on
`[-1/2, 1/2]` with values in `[-1, 1]`, turns a tangle param into a germ; its thin bands of
width at most `1/2` are the thin bands of the param, and these are isotopic to the param, the
width shrinking along a smooth path.

## Main statements

* `Skein.KRel.deriv_snd_ne_zero_of_injective_mfderivWithin`: along a vertical segment of a band
  with injective differential the height has nonzero derivative.
* `Skein.IsTangleParam.isTangleGerm_clampArc`: a tangle param, with the transversal variable of
  its bands with ends clamped, is a germ of a tangle.
* `Skein.IsTangleParam.thinBand`: the bands of a tangle param made thinner are a tangle param.
* `Skein.IsTangleParam.isotopicB_thinBand`: a stated tangle is isotopic to its thinner bands.
* `Skein.StatedTangle.exists_isTangleGerm`: every stated tangle is isotopic to the thin bands, of
  every width at most `1/2`, of a germ of a tangle.
* `Skein.StatedTangle.IsotopicB.exists_isTangleGermFamily`: an isotopy of stated tangles gives a
  smooth family of germs of tangles whose thin bands at the two ends are isotopic to the two
  tangles.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

/-! ### The clamp -/

/-- A smooth clamp of the line into `[-1, 1]`: the identity on `[-1/2, 1/2]`, zero outside
`[-1, 1]`. -/
def bandClamp (s : ℝ) : ℝ :=
  s * Real.smoothTransition ((1 - s ^ 2) / (3 / 4))

/-- The clamp is smooth. -/
theorem contDiff_bandClamp : ContDiff ℝ ∞ bandClamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

/-- The clamp is the identity on `[-1/2, 1/2]`. -/
theorem bandClamp_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) : bandClamp s = s := by
  have h1 : s ^ 2 ≤ 1 / 4 := by
    have := abs_le.1 hs
    nlinarith
  unfold bandClamp
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith)), mul_one]

/-- The clamp vanishes at `0`. -/
@[simp]
theorem bandClamp_zero : bandClamp 0 = 0 := by
  simp [bandClamp]

/-- The clamp takes its values in `[-1, 1]`. -/
theorem abs_bandClamp_le (s : ℝ) : |bandClamp s| ≤ 1 := by
  unfold bandClamp
  rcases lt_or_ge |s| 1 with h | h
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc |s| * Real.smoothTransition _ ≤ |s| * 1 :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg s)
      _ ≤ 1 := by rw [mul_one]; exact h.le
  · have h1 : 1 ≤ s ^ 2 := by
      rw [← sq_abs s]
      exact one_le_pow₀ h
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero, abs_zero]
    exact zero_le_one

/-- The clamp takes its values in `[-1, 1]`. -/
theorem bandClamp_mem_Icc (s : ℝ) : bandClamp s ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_bandClamp_le s)

/-- Near `0` the clamp is the identity. -/
theorem bandClamp_eventuallyEq : bandClamp =ᶠ[𝓝 0] id := by
  have h : Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [h] with s hs
  exact bandClamp_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The height along a vertical end -/

/-- If a map of the rectangle into `S × ℝ` has injective differential at the point `(t, 0)` and
its first component is constant along the segment `{t} × [-1, 1]`, its height has nonzero
derivative along that segment at `0`. -/
theorem deriv_snd_ne_zero_of_injective_mfderivWithin {f : ℝ × ℝ → S × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f bandRect (t, 0))
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f bandRect (t, 0)))
    (hconst : ∀ s ∈ Icc (-1 : ℝ) 1, (f (t, s)).1 = (f (t, 0)).1) :
    deriv (fun s => (f (t, s)).2) 0 ≠ 0 := by
  set D := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f bandRect (t, 0) with hD
  have hDf : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f bandRect (t, 0) D :=
    hf.hasMFDerivWithinAt
  -- the vertical line through `(t, 0)`
  set γ : ℝ → ℝ × ℝ := fun s => (t, s) with hγ
  have hγd : HasFDerivAt γ (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
  have hγm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Icc (-1 : ℝ) 1) 0
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    hγd.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : Icc (-1 : ℝ) 1 ⊆ γ ⁻¹' bandRect := fun s hs => ⟨ht, hs⟩
  have hcomp := HasMFDerivWithinAt.comp (0 : ℝ) hDf hγm hmaps
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) (0 : ℝ) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc (by norm_num) 0 h0)
  -- the first component is constant along the line
  have hfst := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (f (γ 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) hcomp
  have hfstc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (Prod.fst ∘ f ∘ γ) (Icc (-1 : ℝ) 1) 0 0 :=
    (hasMFDerivWithinAt_const (f (t, 0)).1 (Icc (-1 : ℝ) 1) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_inf_of_right fun s hs => hconst s hs) rfl
  have e1 := hu.eq hfst hfstc
  -- the height along the line
  have hsnd := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (f (γ 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) hcomp
  set D' : ℝ × ℝ →L[ℝ] E × ℝ := D with hD'
  have hsnd' : HasFDerivWithinAt (Prod.snd ∘ f ∘ γ)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (D'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)))
      (Icc (-1 : ℝ) 1) 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hsnd
  have hderiv : HasDerivAt (fun s => (f (t, s)).2) ((D' ((0 : ℝ), (1 : ℝ))).2) 0 := by
    have h1 := (hsnd'.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    exact h1
  have e1' : (D' ((0 : ℝ), (1 : ℝ))).1 = 0 := by
    have h1 := DFunLike.congr_fun e1 (1 : ℝ)
    have h2 : (D' ((0 : ℝ), (1 : ℝ))).1 =
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (D'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1 := by
      simp
    rw [h2]
    exact h1
  intro hzero
  rw [hderiv.deriv] at hzero
  have hv : D' ((0 : ℝ), (1 : ℝ)) = D' 0 := by
    rw [map_zero]
    exact Prod.ext e1' hzero
  have h3 : ((0 : ℝ), (1 : ℝ)) = (0 : ℝ × ℝ) := hinj hv
  have h4 := congrArg Prod.snd h3
  simp at h4


/-! ### Clamped arcs -/

section ClampArc

variable {M : Type*} {m : ℕ}

/-- The bands with ends `a j` with the transversal variable clamped into `[-1, 1]`: they are
defined by the values of `a j` on the strip over `[-1, 1]`, and agree with `a j` for
`|s| ≤ 1/2`. -/
def clampArc (a : Fin m → ℝ × ℝ → M) (j : Fin m) (p : ℝ × ℝ) : M :=
  a j (p.1, bandClamp p.2)

/-- The points of the clamped bands. -/
theorem clampArc_apply (a : Fin m → ℝ × ℝ → M) (j : Fin m) (t s : ℝ) :
    clampArc a j (t, s) = a j (t, bandClamp s) :=
  rfl

/-- The clamped bands agree with the bands for `|s| ≤ 1/2`. -/
theorem clampArc_of_abs_le (a : Fin m → ℝ × ℝ → M) (j : Fin m) (t : ℝ) {s : ℝ}
    (hs : |s| ≤ 1 / 2) : clampArc a j (t, s) = a j (t, s) := by
  rw [clampArc_apply, bandClamp_of_abs_le hs]

/-- The clamped bands agree with the bands on the cores. -/
@[simp]
theorem clampArc_zero (a : Fin m → ℝ × ℝ → M) (j : Fin m) (t : ℝ) :
    clampArc a j (t, 0) = a j (t, 0) := by
  rw [clampArc_apply, bandClamp_zero]

/-- The clamp of the transversal variable is a smooth map of the plane. -/
theorem contDiff_prodMap_bandClamp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, bandClamp p.2) :=
  contDiff_fst.prodMk (contDiff_bandClamp.comp contDiff_snd)

/-- The clamp of the transversal variable sends the strip over `[0, 1]` into the rectangle. -/
theorem prodMap_bandClamp_mem_bandRect {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (p.1, bandClamp p.2) ∈ bandRect :=
  ⟨hp.1, bandClamp_mem_Icc _⟩

/-- For widths at most `1/2` the thin bands of the clamped bands are those of the bands, on the
strip `|s| ≤ 1`. -/
theorem thinBand_clampArc (a : Fin m → ℝ × ℝ → M) {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (j : Fin m) {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    thinBand w (clampArc a) j p = thinBand w a j p := by
  obtain ⟨t, s⟩ := p
  rw [thinBand_apply, thinBand_apply]
  refine clampArc_of_abs_le a j t ?_
  rw [abs_mul, abs_of_pos hw]
  calc w * |s| ≤ w * 1 := mul_le_mul_of_nonneg_left (abs_le.2 hp) hw.le
    _ ≤ 1 / 2 := by rwa [mul_one]

end ClampArc

/-! ### Sets swept out by bands with ends -/

section Sets

variable {M : Type*} {m : ℕ} {L : Type*}

/-- The set swept out by bands with ends depends only on their values on the rectangle. -/
theorem arcBandSet_congr {a a' : Fin m → ℝ × ℝ → M} (h : ∀ j, ∀ p ∈ bandRect, a' j p = a j p) :
    arcBandSet a' = arcBandSet a :=
  iUnion_congr fun j => image_congr (h j)

/-- The ends with a given label depend only on the values of the bands on the rectangle. -/
theorem bandEnds_congr {a a' : Fin m → ℝ × ℝ → M} (h : ∀ j, ∀ p ∈ bandRect, a' j p = a j p)
    (σ : Fin m → Bool → L) : bandEnds a' σ = bandEnds a σ := by
  funext l
  have h0 : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, a' j (0, s) = a j (0, s) := fun j s hs =>
    h j _ ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, a' j (1, s) = a j (1, s) := fun j s hs =>
    h j _ ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  ext p
  constructor
  · rintro ⟨j, s, hs, hp⟩
    rw [h0 j s hs, h1 j s hs] at hp
    exact ⟨j, s, hs, hp⟩
  · rintro ⟨j, s, hs, hp⟩
    rw [← h0 j s hs, ← h1 j s hs] at hp
    exact ⟨j, s, hs, hp⟩

end Sets

variable {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

/-! ### A tangle param is a germ of a tangle -/

/-- **A tangle param is a germ.**  The closed bands of a boundary tangle and its bands with
ends, with the transversal variable clamped, form a germ of a tangle. -/
theorem _root_.Skein.IsTangleParam.isTangleGerm_clampArc (h : IsTangleParam I X c a) :
    IsTangleGerm I X c (clampArc a) := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hcore : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, h0⟩
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨hc.isBandGerm, fun j => ?_, fun j t ht => ?_, fun j j' t ht t' ht' e => ?_,
    fun i s j t ht e => ?_, fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' hcomp hheq => ?_⟩
  · exact (hsm j).comp contDiff_prodMap_bandClamp.contMDiff.contMDiffOn
      fun p hp => prodMap_bandClamp_mem_bandRect hp
  · have hN : (univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
      prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hset : (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩
        ((univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) =
        bandRect ∩ ((univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
      ext p
      constructor
      · rintro ⟨hp1, hp2⟩
        exact ⟨⟨hp1.1, ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩⟩, hp2⟩
      · rintro ⟨hp1, hp2⟩
        exact ⟨⟨hp1.1, mem_univ _⟩, hp2⟩
    have hcongr : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩
        ((univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)), clampArc a j p = a j p := by
      rintro ⟨t', s⟩ ⟨-, hp2⟩
      exact clampArc_of_abs_le a j t' (abs_le.2 ⟨hp2.2.1.le, hp2.2.2.le⟩)
    rw [← mfderivWithin_inter hN, mfderivWithin_congr hcongr (clampArc_zero a j t), hset,
      mfderivWithin_inter hN]
    exact hder j (t, 0) (hcore t ht)
  · rw [clampArc_zero, clampArc_zero] at e
    obtain ⟨hj, hp⟩ := hinj j j' (t, 0) (hcore t ht) (t', 0) (hcore t' ht') e
    exact ⟨hj, congrArg Prod.fst hp⟩
  · rw [clampArc_zero] at e
    refine disjoint_left.1 hdisj ⟨i, s, 0, by simp, rfl⟩ ?_
    rw [e]
    exact mem_iUnion.2 ⟨j, (t, 0), hcore t ht, rfl⟩
  · exact hbd j (t, bandClamp s) ⟨ht, bandClamp_mem_Icc s⟩
  · rw [clampArc_apply, clampArc_zero]
    exact ⟨(hends j t ht (bandClamp s) (bandClamp_mem_Icc s)).2, by
      simpa using (hends j t ht 0 h0).1⟩
  · have ht' := hend t ht
    have heq : (fun s => (clampArc a j (t, s)).2) =ᶠ[𝓝 0] fun s => (a j (t, s)).2 := by
      filter_upwards [bandClamp_eventuallyEq] with s hs
      rw [clampArc_apply, hs, id]
    rw [heq.deriv_eq]
    have hne : deriv (fun s => (a j (t, s)).2) 0 ≠ 0 :=
      deriv_snd_ne_zero_of_injective_mfderivWithin ht'
        ((hsm j).mdifferentiableOn (by simp) (t, 0) (hcore t ht')) (hder j (t, 0) (hcore t ht'))
        fun s hs => (hends j t ht s hs).2
    have hnn : 0 ≤ deriv (fun s => (a j (t, s)).2) 0 := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num) :
        Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ))]
      exact (hmono j t ht).monotoneOn.derivWithin_nonneg
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  · rw [clampArc_zero, clampArc_zero] at hcomp hheq
    have hp : a j (t, 0) ∈ bandSystemSet c a :=
      Or.inr (mem_iUnion.2 ⟨j, (t, 0), hcore t (hend t ht), rfl⟩)
    have hq : a j' (t', 0) ∈ bandSystemSet c a :=
      Or.inr (mem_iUnion.2 ⟨j', (t', 0), hcore t' (hend t' ht'), rfl⟩)
    have e := hheight _ hp _ hq ((hbd j (t, 0) (hcore t (hend t ht))).2 ht)
      ((hbd j' (t', 0) (hcore t' (hend t' ht'))).2 ht') hcomp hheq
    obtain ⟨hj, hpp⟩ := hinj j j' (t, 0) (hcore t (hend t ht)) (t', 0) (hcore t' (hend t' ht')) e
    exact ⟨hj, congrArg Prod.fst hpp⟩

/-! ### Thin bands of a tangle param -/

/-- The change of width `(t, s) ↦ (t, w * s)`, `0 < w ≤ 1`, sends the rectangle into itself. -/
theorem widthAffine_mem_bandRect {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : widthAffine 0 w p ∈ bandRect := by
  obtain ⟨t, s⟩ := p
  rw [widthAffine_apply, zero_add]
  have hs : |s| ≤ 1 := abs_le.2 hp.2
  have : |w * s| ≤ 1 := by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le hs).trans hw1
  exact ⟨hp.1, abs_le.1 this⟩

/-- **Thin bands of a tangle param.**  The bands of a boundary tangle made thinner by a factor
`0 < w ≤ 1` are the bands of a boundary tangle. -/
theorem _root_.Skein.IsTangleParam.thinBand (h : IsTangleParam I X c a) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) : IsTangleParam I X (thinBand w c) (thinBand w a) := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := h
  have hmem : ∀ p ∈ bandRect, widthAffine 0 w p ∈ bandRect := fun p hp =>
    widthAffine_mem_bandRect hw hw1 hp
  have hrect : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hsubc : bandSet (Skein.thinBand w c) ⊆ bandSet c := by
    rintro x ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine ⟨i, s, w * t, ?_, rfl⟩
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hw1
  have hsuba : arcBandSet (Skein.thinBand w a) ⊆ arcBandSet a := by
    intro x hx
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨j, widthAffine 0 w p, hmem p hp, rfl⟩
  have hsub : bandSystemSet (Skein.thinBand w c) (Skein.thinBand w a) ⊆ bandSystemSet c a :=
    union_subset_union hsubc hsuba
  refine ⟨⟨hc.thinBand hw hw1, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_,
    fun j p hp => ?_, hdisj.mono hsubc hsuba⟩, fun j t ht s hs => ?_, fun j t ht => ?_,
    fun p hp q hq => hheight p (hsub hp) q (hsub hq)⟩
  · exact (hsm j).comp (contDiff_widthAffine 0 w).contMDiff.contMDiffOn hmem
  · have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w) p :=
      (contDiff_widthAffine 0 w).contMDiff.mdifferentiableAt (by simp)
    have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
        (widthAffine 0 w p) :=
      (hsm j).mdifferentiableOn (by simp) _ (hmem p hp)
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j ∘ widthAffine 0 w) bandRect p =
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (widthAffine 0 w p)).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w) bandRect p) :=
      mfderivWithin_comp p hg hA.mdifferentiableWithinAt hmem hu
    have hAd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w) bandRect p =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      rw [mfderivWithin_eq_mfderiv hu hA, mfderiv_eq_fderiv]
      exact (hasFDerivAt_widthAffine 0 w p).fderiv
    show Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j ∘ widthAffine 0 w) bandRect p)
    rw [hcomp, hAd]
    exact (hder j _ (hmem p hp)).comp (injective_fderiv_widthAffine hw.ne')
  · obtain ⟨hj, hpp⟩ := hinj j j' _ (hmem p hp) _ (hmem p' hp') e
    refine ⟨hj, ?_⟩
    obtain ⟨t, s⟩ := p
    obtain ⟨t', s'⟩ := p'
    rw [widthAffine_apply, widthAffine_apply, zero_add, zero_add, Prod.mk.injEq] at hpp
    exact Prod.ext hpp.1 (mul_left_cancel₀ hw.ne' hpp.2)
  · exact hbd j _ (hmem p hp)
  · rw [thinBand_apply, thinBand_apply, mul_zero]
    have hs' : w * s ∈ Icc (-1 : ℝ) 1 := by
      have := hmem (t, s) (hrect t ht s hs)
      rw [widthAffine_apply, zero_add] at this
      exact this.2
    exact hends j t ht (w * s) hs'
  · have hmul : StrictMonoOn (fun s : ℝ => w * s) (Icc (-1 : ℝ) 1) :=
      (strictMono_mul_left_of_pos hw).strictMonoOn _
    have hmaps : MapsTo (fun s : ℝ => w * s) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
      intro s hs
      have := hmem (t, s) (hrect t ht s hs)
      rw [widthAffine_apply, zero_add] at this
      exact this.2
    have := (hmono j t ht).comp hmul hmaps
    refine this.congr fun s _ => ?_
    rw [thinBand_apply]
    rfl

/-! ### The isotopy by the width -/

/-- A smooth path of widths from `1` at time `0` to `w` at time `1`, with values between `w`
and `1` at all times. -/
def widthPath (w u : ℝ) : ℝ :=
  1 - (1 - w) * Real.smoothTransition u

@[simp]
theorem widthPath_zero (w : ℝ) : widthPath w 0 = 1 := by
  simp [widthPath, Real.smoothTransition.zero]

@[simp]
theorem widthPath_one (w : ℝ) : widthPath w 1 = w := by
  simp [widthPath, Real.smoothTransition.one]

/-- The path of widths is smooth. -/
theorem contDiff_widthPath (w : ℝ) : ContDiff ℝ ∞ (widthPath w) :=
  contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)

/-- The widths of the path are positive. -/
theorem widthPath_pos {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (u : ℝ) : 0 < widthPath w u := by
  have h1 := Real.smoothTransition.le_one u
  have h2 := Real.smoothTransition.nonneg u
  unfold widthPath
  nlinarith

/-- The widths of the path are at most `1`. -/
theorem widthPath_le_one {w : ℝ} (hw1 : w ≤ 1) (u : ℝ) : widthPath w u ≤ 1 := by
  have h2 := Real.smoothTransition.nonneg u
  unfold widthPath
  nlinarith

/-- **The isotopy by the width.**  A stated tangle is isotopic to the stated tangle of its bands
made thinner by a factor `0 < w ≤ 1`: the width shrinks along a smooth path. -/
theorem _root_.Skein.IsTangleParam.isotopicB_thinBand (h : IsTangleParam I X c a)
    (σ : Fin m → Bool → L) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {T T' : StatedTangle I X L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ)) :
    T.IsotopicB T' := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, widthPath w p.1 * p.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_widthPath w).comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  have hfun : ∀ {M : Type _} {k : ℕ} (b : Fin k → ℝ × ℝ → M) (i : Fin k),
      (fun p : ℝ × ℝ × ℝ => thinBand (widthPath w p.1) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, widthPath w p.1 * p.2.2) := by
    intro M k b i
    funext p
    simp [thinBand, widthAffine]
  refine ⟨n, m, fun u => thinBand (widthPath w u) c, fun u => thinBand (widthPath w u) a, σ,
    ⟨fun i => ?_, fun j => ?_⟩,
    fun u _ => h.thinBand (widthPath_pos hw hw1 u) (widthPath_le_one hw1 u), ?_, ?_⟩
  · rw [hfun c i]
    exact (h.1.1.1 i).comp hφ.contMDiff
  · rw [hfun a j]
    refine (h.1.2.1 j).comp hφ.contMDiff.contMDiffOn ?_
    rintro ⟨u, t, s⟩ ⟨-, hp⟩
    have := widthAffine_mem_bandRect (widthPath_pos hw hw1 u) (widthPath_le_one hw1 u) hp
    rwa [widthAffine_apply, zero_add] at this
  · simp only [hT, widthPath_zero, thinBand_one]
  · simp only [hT', widthPath_one]

/-- A stated tangle is isotopic to the thin bands, of width at most `1/2`, of its bands with
the transversal variable of the bands with ends clamped. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_thinBand_clampArc (h : IsTangleParam I X c a)
    (σ : Fin m → Bool → L) {T : StatedTangle I X L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) :
    ∃ h' : IsTangleParam I X (thinBand w c) (thinBand w (clampArc a)),
      T.IsotopicB (StatedTangle.ofParam h' σ) := by
  have hw1 : w ≤ 1 := hw2.trans (by norm_num)
  have hcongr : ∀ j, ∀ p ∈ bandRect, thinBand w (clampArc a) j p = thinBand w a j p :=
    fun j p hp => thinBand_clampArc a hw hw2 j hp.2
  refine ⟨(h.thinBand hw hw1).congr_arcs hcongr, h.isotopicB_thinBand σ hw hw1 hT ?_⟩
  show (bandSystemSet (thinBand w c) (thinBand w (clampArc a)),
    bandEnds (thinBand w (clampArc a)) σ) = _
  rw [bandSystemSet, arcBandSet_congr hcongr, bandEnds_congr hcongr]
  rfl

/-! ### Germs of stated tangles and of their isotopies -/

/-- Every stated tangle is isotopic to the thin bands of a germ. -/
theorem _root_.Skein.StatedTangle.exists_isTangleGerm (T : StatedTangle I X L) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L), IsTangleGerm I X c a ∧
      ∀ w : ℝ, 0 < w → w ≤ 1 / 2 → ∃ h : IsTangleParam I X (thinBand w c) (thinBand w a),
        T.IsotopicB (StatedTangle.ofParam h σ) := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  exact ⟨n, m, c, clampArc a, σ, h.isTangleGerm_clampArc, fun w hw hw2 =>
    h.exists_isotopicB_thinBand_clampArc σ (Prod.ext hB he) hw hw2⟩

/-- An isotopy of stated tangles gives a family of germs whose thin bands at the two
ends are isotopic to the two tangles. -/
theorem _root_.Skein.StatedTangle.IsotopicB.exists_isTangleGermFamily {T T' : StatedTangle I X L}
    (h : T.IsotopicB T') :
    ∃ (n m : ℕ) (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L), IsTangleGermFamily I X C A ∧
      ∀ w : ℝ, 0 < w → w ≤ 1 / 2 →
        ∃ (h₀ : IsTangleParam I X (thinBand w (C 0)) (thinBand w (A 0)))
          (h₁ : IsTangleParam I X (thinBand w (C 1)) (thinBand w (A 1))),
          T.IsotopicB (StatedTangle.ofParam h₀ σ) ∧ T'.IsotopicB (StatedTangle.ofParam h₁ σ) := by
  obtain ⟨n, m, c, a, σ, hdef, hpar, hT, hT'⟩ := h
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, bandClamp q.2.2) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_bandClamp.comp (contDiff_snd.comp contDiff_snd)))
  refine ⟨n, m, c, fun u => clampArc (a u), σ, ⟨hdef.1, fun j => ?_, fun u hu =>
    (hpar u hu).isTangleGerm_clampArc⟩, fun w hw hw2 => ?_⟩
  · refine (hdef.2 j).comp hφ.contMDiff.contMDiffOn ?_
    rintro ⟨u, t, s⟩ ⟨-, hp⟩
    exact ⟨mem_univ _, prodMap_bandClamp_mem_bandRect hp⟩
  · obtain ⟨h₀, e₀⟩ := (hpar 0 (left_mem_Icc.2 zero_le_one)).exists_isotopicB_thinBand_clampArc
      σ hT hw hw2
    obtain ⟨h₁, e₁⟩ := (hpar 1 (right_mem_Icc.2 zero_le_one)).exists_isotopicB_thinBand_clampArc
      σ hT' hw hw2
    exact ⟨h₀, h₁, e₀, e₁⟩

end KRel

end Skein

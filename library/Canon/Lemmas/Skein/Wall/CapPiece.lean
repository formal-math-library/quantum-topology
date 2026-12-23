/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StandardPicture
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cap piece

The standard cap of the picture of an exchange of states is the ribbon over the curve
`q ↦ (3/2 + q², capCoord q)` (`Skein.KRel.capRibbon`).  Where `q² ≥ 1/2` it is one of the two
standard strands, over `x₀ = 3/2 + q²`.  To glue the cap to two rectangles which run along the
strands with constant speeds, the cap is run through by a *lengthwise parameter*: an increasing
smooth function `q` of a variable `w` such that `x₀ = 3/2 + q w ^ 2` is the affine function
`9/4 - κu w` of `w` for `w ≤ 0` and `9/4 + κl (w - 1/2)` for `w ≥ 1/2`
(`Skein.KRel.exists_capParam`).  The *cap piece* `Skein.KRel.capPiece ψ f q` is the cap read in
the variable `w`: it is the upper strand up to `w = 0`, where `x₀ = 9/4`, and the lower strand
from `w = 1/2` on, where `x₀ = 9/4` again; between these two parameters it sweeps the part
`x₀ ≤ 9/4` of the cap (`Skein.KRel.image_capPiece`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- **The lengthwise parameter of the cap.**  An increasing smooth function `q` with
`3/2 + q w ^ 2 = 9/4 - κu w` for `w ≤ 0` and `3/2 + q w ^ 2 = 9/4 + κl (w - 1/2)` for
`w ≥ 1/2`: the cap `w ↦ capRibbon ψ f (q w, ·)` runs through the upper strand with the speed
`-κu` up to `w = 0`, where `x₀ = 9/4`, turns, and runs through the lower strand with the speed
`κl` from `w = 1/2` on, where `x₀ = 9/4` again. -/
theorem exists_capParam {κu κl : ℝ} (hκu : 0 < κu) (hκu1 : κu ≤ 1) (hκl : 0 < κl)
    (hκl1 : κl ≤ 1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ w, 0 < deriv q w) ∧
      (∀ w ≤ 0, q w = -√(3 / 4 - κu * w)) ∧
      ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + κl * (w - 1 / 2)) := by
  -- the two germs, on the half-lines where the square roots are those of positive numbers
  have hpos₀ : ∀ w ∈ Iio (3 / (4 * κu)), 0 < 3 / 4 - κu * w := by
    intro w hw
    have h1 : κu * w < κu * (3 / (4 * κu)) := mul_lt_mul_of_pos_left hw hκu
    have h2 : κu * (3 / (4 * κu)) = 3 / 4 := by
      field_simp
    linarith
  have hpos₁ : ∀ w ∈ Ioi (1 / 2 - 3 / (4 * κl)), 0 < 3 / 4 + κl * (w - 1 / 2) := by
    intro w hw
    have hw' : -(3 / (4 * κl)) < w - 1 / 2 := by
      have : 1 / 2 - 3 / (4 * κl) < w := hw
      linarith
    have h1 : κl * -(3 / (4 * κl)) < κl * (w - 1 / 2) := mul_lt_mul_of_pos_left hw' hκl
    have h2 : κl * -(3 / (4 * κl)) = -(3 / 4) := by
      field_simp
    linarith
  have hd₀ : ∀ w ∈ Iio (3 / (4 * κu)), HasDerivAt (fun w => -√(3 / 4 - κu * w))
      (-(-κu / (2 * √(3 / 4 - κu * w)))) w := by
    intro w hw
    have h1 : HasDerivAt (fun w : ℝ => 3 / 4 - κu * w) (-κu) w := by
      simpa using ((hasDerivAt_id w).const_mul κu).const_sub (3 / 4 : ℝ)
    exact (h1.sqrt (hpos₀ w hw).ne').neg
  have hd₁ : ∀ w ∈ Ioi (1 / 2 - 3 / (4 * κl)), HasDerivAt (fun w => √(3 / 4 + κl * (w - 1 / 2)))
      (κl / (2 * √(3 / 4 + κl * (w - 1 / 2)))) w := by
    intro w hw
    have h1 : HasDerivAt (fun w : ℝ => 3 / 4 + κl * (w - 1 / 2)) κl w := by
      simpa using (((hasDerivAt_id w).sub_const (1 / 2 : ℝ)).const_mul κl).const_add (3 / 4 : ℝ)
    exact h1.sqrt (hpos₁ w hw).ne'
  have hc₀ : ContDiffOn ℝ ∞ (fun w => -√(3 / 4 - κu * w)) (Iio (3 / (4 * κu))) :=
    ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt
      fun w hw => (hpos₀ w hw).ne').neg
  have hc₁ : ContDiffOn ℝ ∞ (fun w => √(3 / 4 + κl * (w - 1 / 2)))
      (Ioi (1 / 2 - 3 / (4 * κl))) :=
    (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))).sqrt
      fun w hw => (hpos₁ w hw).ne'
  have hb₀ : Iic (1 / 2 : ℝ) ⊆ Iio (3 / (4 * κu)) := by
    intro w hw
    have h1 : (1 / 2 : ℝ) < 3 / (4 * κu) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt hw h1
  have ha₁ : Ici (0 : ℝ) ⊆ Ioi (1 / 2 - 3 / (4 * κl)) := by
    intro w hw
    have h1 : (1 / 2 : ℝ) < 3 / (4 * κl) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hw' : (0 : ℝ) ≤ w := hw
    show 1 / 2 - 3 / (4 * κl) < w
    linarith
  obtain ⟨q, hq, hq', hq0, hq1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 0) (b := 1 / 2) (by norm_num) isOpen_Iio isOpen_Ioi hb₀ ha₁ hc₀ hc₁
    (fun w hw => by
      rw [(hd₀ w hw).deriv, neg_div, neg_neg]
      exact div_pos hκu (mul_pos two_pos (Real.sqrt_pos.2 (hpos₀ w hw))))
    (fun w hw => by
      rw [(hd₁ w hw).deriv]
      exact div_pos hκl (mul_pos two_pos (Real.sqrt_pos.2 (hpos₁ w hw))))
    (fun w _ => (neg_nonpos.2 (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _))
  exact ⟨q, hq, hq', hq0, hq1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The cap piece: the standard cap run through by the lengthwise parameter `q`. -/
def capPiece (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (q : ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  capRibbon ψ f (q p.1, p.2)

section CapPiece

variable {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {q : ℝ → ℝ} {κu κl : ℝ}

/-- The cap piece is smooth. -/
theorem contMDiff_capPiece (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hq : ContDiff ℝ ∞ q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (capPiece ψ f q) :=
  (contMDiff_capRibbon hψ hf).comp ((hq.comp contDiff_fst).prodMk contDiff_snd).contMDiff

/-- The differential of the cap piece is injective at every point. -/
theorem injective_mfderiv_capPiece (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ)
    (hψd : ∀ x, Injective (mfderiv (𝓡∂ 2) I ψ x)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ h, 0 < deriv f h) (hq : ContDiff ℝ ∞ q) (hq' : ∀ w, 0 < deriv q w) (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (capPiece ψ f q) p) := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (q p.1, p.2) :=
    (hq.comp contDiff_fst).prodMk contDiff_snd
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (q p.1, p.2)) p :=
    hg.contMDiff.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (capRibbon ψ f) (q p.1, p.2) :=
    (contMDiff_capRibbon hψ hf).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hcd hgd
  change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
    (capRibbon ψ f ∘ fun p : ℝ × ℝ => (q p.1, p.2)) p)
  rw [hcomp, mfderiv_eq_fderiv]
  refine (injective_mfderiv_capRibbon hψ hψd hf hf' _).comp ?_
  have hq1 : HasDerivAt q (deriv q p.1) p.1 := (hq.differentiable (by simp) p.1).hasDerivAt
  have hΦ : HasFDerivAt (fun p : ℝ × ℝ => (q p.1, p.2))
      ((deriv q p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hq1.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).prodMk
      hasFDerivAt_snd
  rw [hΦ.fderiv]
  intro v w hvw
  have e1 : deriv q p.1 * v.1 = deriv q p.1 * w.1 := congrArg (fun z : ℝ × ℝ => z.1) hvw
  have e2' := congrArg (fun z : ℝ × ℝ => z.2) hvw
  have e2 : v.2 = w.2 := e2'
  exact Prod.ext (mul_left_cancel₀ (hq' p.1).ne' e1) e2

omit [TopologicalSpace S] in
/-- Up to `w = 0` the cap piece is the upper strand. -/
theorem capPiece_eq_upperStrand (hκu : 0 ≤ κu) (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - κu * w))
    {w : ℝ} (hw : w ≤ 0) (s : ℝ) :
    capPiece ψ f q (w, s) = upperStrand ψ f (9 / 4 - κu * w, s) := by
  have h1 : (0 : ℝ) ≤ -(κu * w) := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hκu hw)
  have h34 : (0 : ℝ) < 3 / 4 - κu * w := by linarith
  have hsq : q w ^ 2 = 3 / 4 - κu * w := by
    rw [hq0 w hw, neg_sq, Real.sq_sqrt h34.le]
  have hneg : q w < 0 := by
    rw [hq0 w hw]
    exact neg_lt_zero.2 (Real.sqrt_pos.2 h34)
  show capRibbon ψ f (q w, s) = _
  rw [capRibbon_eq_upperStrand ψ f hneg (by rw [hsq]; linarith) s, hsq]
  congr 2
  ring

omit [TopologicalSpace S] in
/-- From `w = 1/2` on the cap piece is the lower strand. -/
theorem capPiece_eq_lowerStrand (hκl : 0 ≤ κl)
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + κl * (w - 1 / 2))) {w : ℝ} (hw : 1 / 2 ≤ w)
    (s : ℝ) : capPiece ψ f q (w, s) = lowerStrand ψ f (9 / 4 + κl * (w - 1 / 2), s) := by
  have h1 : (0 : ℝ) ≤ κl * (w - 1 / 2) := mul_nonneg hκl (by linarith)
  have h34 : (0 : ℝ) < 3 / 4 + κl * (w - 1 / 2) := by linarith
  have hsq : q w ^ 2 = 3 / 4 + κl * (w - 1 / 2) := by
    rw [hq1 w hw, Real.sq_sqrt h34.le]
  have hpos : 0 < q w := by
    rw [hq1 w hw]
    exact Real.sqrt_pos.2 h34
  show capRibbon ψ f (q w, s) = _
  rw [capRibbon_eq_lowerStrand ψ f hpos (by rw [hsq]; linarith) s, hsq]
  congr 2
  ring

omit [TopologicalSpace S] in
/-- The cap piece in coordinates. -/
theorem capPiece_eq_halfChart (p : ℝ × ℝ) :
    capPiece ψ f q p = halfChart ψ f (capCurve (q p.1, p.2)) :=
  rfl

/-- The cap piece lies over `x₀ < 9/4` exactly for `0 < w < 1/2`. -/
theorem capCurve_capParam_lt_iff (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - κu * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + κl * (w - 1 / 2))) (w s : ℝ) :
    (capCurve (q w, s)).1.1 < 9 / 4 ↔ 0 < w ∧ w < 1 / 2 := by
  have hmono : StrictMono q := strictMono_of_deriv_pos hq'
  have hq00 : q 0 = -√(3 / 4) := by
    rw [hq0 0 le_rfl, mul_zero, sub_zero]
  have hq12 : q (1 / 2) = √(3 / 4) := by
    rw [hq1 (1 / 2) le_rfl, sub_self, mul_zero, add_zero]
  have hs : (0 : ℝ) ≤ √(3 / 4) := Real.sqrt_nonneg _
  have hss : √(3 / 4) ^ 2 = (3 / 4 : ℝ) := Real.sq_sqrt (by norm_num)
  show 3 / 2 + q w ^ 2 < 9 / 4 ↔ 0 < w ∧ w < 1 / 2
  constructor
  · intro h
    have h1 : q w ^ 2 < √(3 / 4) ^ 2 := by
      rw [hss]
      linarith
    have h2 := abs_lt_of_sq_lt_sq h1 hs
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    rw [← hq00] at h3
    rw [← hq12] at h4
    exact ⟨hmono.lt_iff_lt.1 h3, hmono.lt_iff_lt.1 h4⟩
  · rintro ⟨h3, h4⟩
    have h3' := hmono h3
    have h4' := hmono h4
    rw [hq00] at h3'
    rw [hq12] at h4'
    have h5 : q w ^ 2 < √(3 / 4) ^ 2 := sq_lt_sq' h3' h4'
    rw [hss] at h5
    linarith

/-- The curve of the cap sends the rectangle of its parameters into the box of the
half-ball. -/
theorem capCurve_mem_halfBox {p : ℝ × ℝ} (hp : p ∈ capRect) : capCurve p ∈ halfBox := by
  have h1 : capCurve p ∈ halfZoneCoord '' (endCap ∩ standardHalfBall) := by
    rw [halfZoneCoord_image_endCap]
    exact mem_image_of_mem _ hp
  rw [← halfZoneCoord_image_standardHalfBall]
  exact image_mono inter_subset_right h1

/-- The curve of the cap is injective. -/
theorem injective_capCurve : Injective capCurve := by
  rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
  have e1 : 3 / 2 + q₁ ^ 2 = 3 / 2 + q₂ ^ 2 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) h
  have e2 : capCoord q₁ = capCoord q₂ := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) h
  have e3 : s₁ / 4 = s₂ / 4 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) h
  have hs : s₁ = s₂ := by linarith
  have hq : q₁ = q₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_left_cancel e1) with h1 | h1
    · exact h1
    · rw [h1, capCoord_neg] at e2
      have h2 : capCoord q₂ = 0 := by linarith
      have h3 : q₂ = 0 := capCoord_eq_zero_iff.1 h2
      rw [h1, h3, neg_zero]
  rw [hq, hs]

omit [TopologicalSpace S] in
/-- The cap piece is injective where it lies in the half-ball. -/
theorem injOn_capPiece (hψ : InjOn ψ standardHalfDisc) (hf' : ∀ h, 0 < deriv f h)
    (hq' : ∀ w, 0 < deriv q w) :
    InjOn (capPiece ψ f q) {p | q p.1 ^ 2 ≤ 3 / 2 ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by
  have hmem : ∀ p ∈ {p : ℝ × ℝ | q p.1 ^ 2 ≤ 3 / 2 ∧ p.2 ∈ Icc (-1 : ℝ) 1},
      ((q p.1, p.2) : ℝ × ℝ) ∈ capRect := by
    rintro p ⟨h1, h2⟩
    exact ⟨abs_le.1 (Real.abs_le_sqrt h1), h2⟩
  intro p hp p' hp' h
  have h1 := injective_capCurve (injOn_halfChart hψ hf' (capCurve_mem_halfBox (hmem p hp))
    (capCurve_mem_halfBox (hmem p' hp')) h)
  have e1 : q p.1 = q p'.1 := (Prod.mk.inj h1).1
  have e2 : p.2 = p'.2 := (Prod.mk.inj h1).2
  exact Prod.ext ((strictMono_of_deriv_pos hq').injective e1) e2

omit [TopologicalSpace S] in
/-- The part of the cap piece between the two junctions is the part `x₀ ≤ 9/4` of the standard
cap. -/
theorem image_capPiece (hq : ContDiff ℝ ∞ q) (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - κu * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + κl * (w - 1 / 2))) :
    capPiece ψ f q '' (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1) =
      Prod.map ψ f '' (endCap ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ 9 / 4}) := by
  have hmono : StrictMono q := strictMono_of_deriv_pos hq'
  have hq00 : q 0 = -√(3 / 4) := by
    rw [hq0 0 le_rfl, mul_zero, sub_zero]
  have hq12 : q (1 / 2) = √(3 / 4) := by
    rw [hq1 (1 / 2) le_rfl, sub_self, mul_zero, add_zero]
  have hs : (0 : ℝ) ≤ √(3 / 4) := Real.sqrt_nonneg _
  have hss : √(3 / 4) ^ 2 = (3 / 4 : ℝ) := Real.sq_sqrt (by norm_num)
  have hle : √(3 / 4 : ℝ) ≤ √(3 / 2) := Real.sqrt_le_sqrt (by norm_num)
  -- the values of the lengthwise parameter between the two junctions
  have hval : ∀ x : ℝ, x ^ 2 ≤ 3 / 4 ↔ ∃ w ∈ Icc (0 : ℝ) (1 / 2), q w = x := by
    intro x
    constructor
    · intro hx
      have h1 : x ^ 2 ≤ √(3 / 4) ^ 2 := by rwa [hss]
      obtain ⟨h2, h3⟩ := abs_le.1 (abs_le_of_sq_le_sq h1 hs)
      have hx' : x ∈ Icc (q 0) (q (1 / 2)) := by
        rw [hq00, hq12]
        exact ⟨h2, h3⟩
      exact intermediate_value_Icc (by norm_num) hq.continuous.continuousOn hx'
    · rintro ⟨w, ⟨h0, h1⟩, rfl⟩
      have h2 := hmono.monotone h0
      have h3 := hmono.monotone h1
      rw [hq00] at h2
      rw [hq12] at h3
      have h4 : q w ^ 2 ≤ √(3 / 4) ^ 2 := sq_le_sq' h2 h3
      rwa [hss] at h4
  -- the part `x₀ ≤ 9/4` of the cap in coordinates
  have hcoord : halfZoneCoord '' (endCap ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ 9 / 4}) =
      capCurve '' {p : ℝ × ℝ | p.1 ^ 2 ≤ 3 / 4 ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy94⟩, rfl⟩
      have h1 : halfZoneCoord y ∈ capCurve '' capRect := by
        rw [← halfZoneCoord_image_endCap]
        exact mem_image_of_mem _ hy
      obtain ⟨p, hp, hpe⟩ := h1
      refine ⟨p, ⟨?_, hp.2⟩, hpe⟩
      have h2 : (capCurve p).1.1 ≤ 9 / 4 := by
        rw [hpe]
        exact hy94
      have h3 : 3 / 2 + p.1 ^ 2 ≤ 9 / 4 := h2
      linarith
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      have hpr : p ∈ capRect := by
        refine ⟨abs_le.1 (Real.abs_le_sqrt ?_), hp2⟩
        linarith
      have h1 : capCurve p ∈ halfZoneCoord '' (endCap ∩ standardHalfBall) := by
        rw [halfZoneCoord_image_endCap]
        exact mem_image_of_mem _ hpr
      obtain ⟨y, hy, hye⟩ := h1
      refine ⟨y, ⟨hy, ?_⟩, hye⟩
      have h2 : (halfZoneCoord y).1.1 = 3 / 2 + p.1 ^ 2 := by rw [hye]; rfl
      have h3 : y.1.1 0 = 3 / 2 + p.1 ^ 2 := h2
      show y.1.1 0 ≤ 9 / 4
      rw [h3]
      linarith
  rw [image_prodMap_eq_image_halfChart, hcoord, image_image]
  ext y
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨(q p.1, p.2), ⟨(hval _).2 ⟨p.1, hp1, rfl⟩, hp2⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    obtain ⟨w, hw, hwe⟩ := (hval _).1 hp1
    refine ⟨(w, p.2), ⟨hw, hp2⟩, ?_⟩
    show halfChart ψ f (capCurve (q w, p.2)) = halfChart ψ f (capCurve p)
    rw [hwe]

end CapPiece

end Skein.KRel

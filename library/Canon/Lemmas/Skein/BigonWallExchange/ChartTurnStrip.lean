/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.ChartCoords
import Canon.Lemmas.Skein.BigonWallExchange.ChartTurnImplant
import Canon.Lemmas.Skein.BigonWallExchange.StripChart
import Canon.Lemmas.Skein.BigonRules.Transversal
import Canon.Lemmas.Skein.Embedding

/-!
# The cap of an exchange of the strip, moved to the wall of its chart

The collar of a germ of a tangle of the thickened strip `[0, 1] × ℝ × ℝ` squeezes the strip onto
its middle third (`Skein.Bigon.collarPt`).  For the chart `(ψ, f)` of a picture at a wall of
the strip, this file reads the squeezed chart in the three coordinates of the thickened strip
(`Skein.Bigon.collarChart`) and shows that it is smooth, an immersion off the wall and
injective on the zone of the picture between the two lines of the strands.  So the cap of an
exchange of states, squeezed by the collar, is moved to the wall of its chart by the implant
of `Skein.KRel.IsImplantWindow.exists_chartTurn`, in the wall chart of the strip which is the
identity over the middle levels (`Skein.Bigon.stripChart`).

## Main definitions

* `Skein.Bigon.collarChart ψ f`: the chart `(ψ, f)` followed by the squeeze, in coordinates.

## Main statements

* `Skein.Bigon.stripChart_collarChart`: through the wall chart of the strip it is the chart of
  the picture followed by the squeeze.
* `Skein.Bigon.contDiffOn_collarChart`, `Skein.Bigon.injective_fderiv_collarChart`,
  `Skein.Bigon.injOn_collarChart`: smooth, immersed off the wall, injective on the zone.
* `Skein.Bigon.isImplantWindow_capRibbon`: the window of the cap in the collar of a germ is an
  implant window.
* `Skein.Bigon.exists_isImplantWindow_chartTurn`: the cap of an exchange of the strip is moved
  to the wall of its chart by a family of germs; the window and its free region are kept.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The chart `(ψ, f)` of a picture at a wall of the thickened strip, followed by the squeeze of
the strip onto its middle third, in the three coordinates of the thickened strip: the point
`((x₀, x₁), h)` goes to `((x + 1) / 3, y, f h)`, where `(x, y) = ψ (x₀, x₁)`. -/
def collarChart (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(chartLevel ψ z.1 + 1) / 3, chartSecond ψ z.1, f z.2]

theorem collarChart_apply_zero (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) : collarChart ψ f z 0 = (chartLevel ψ z.1 + 1) / 3 :=
  rfl

theorem collarChart_apply_one (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) : collarChart ψ f z 1 = chartSecond ψ z.1 :=
  rfl

theorem collarChart_apply_two (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) : collarChart ψ f z 2 = f z.2 :=
  rfl

/-- The first coordinate of a point of the squeezed chart lies in the middle third. -/
theorem collarChart_apply_zero_mem (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) : collarChart ψ f z 0 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  rw [collarChart_apply_zero]
  have h := chartLevel_mem ψ z.1
  constructor <;> linarith [h.1, h.2]

/-- The squeezed chart, read through the wall chart of the strip which is the identity over the
middle levels, is the chart of the picture followed by the squeeze. -/
theorem stripChart_collarChart {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
    stripChart (stripMid ε) (collarChart ψ f z) = collarPt (halfChart ψ f z) := by
  have hm := collarChart_apply_zero_mem ψ f z
  rw [stripChart_stripMid_of_mem hε ⟨by linarith [hm.1], by linarith [hm.2]⟩,
    collarChart_apply_zero, collarChart_apply_one, collarChart_apply_two]
  simp only [collarPt, stripPt, halfChart, squeeze, chartLevel, chartSecond]
  norm_num

/-- The squeezed chart is smooth on the thickened closed half-plane. -/
theorem contDiffOn_collarChart (hψ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ψ)
    (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (collarChart ψ f) halfZone := by
  have h2 := contDiffOn_coords_halfChart hψ hf
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_fst.comp_contDiffOn h2).add contDiffOn_const).div_const 3
  · exact (contDiff_fst.comp contDiff_snd).comp_contDiffOn h2
  · exact (contDiff_snd.comp contDiff_snd).comp_contDiffOn h2

/-- The differential of the squeezed chart is injective off the wall. -/
theorem injective_fderiv_collarChart (hψ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ψ)
    (hψd : ∀ x, Injective (mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ψ x)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ h, 0 < deriv f h) {z : (ℝ × ℝ) × ℝ} (hz : 0 < z.1.1) :
    Injective (fderiv ℝ (collarChart ψ f) z) := by
  set U : Set ((ℝ × ℝ) × ℝ) := {z | 0 < z.1.1} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
  have hzU : z ∈ U := hz
  have hUsub : U ⊆ halfZone := fun w (hw : 0 < w.1.1) => (le_of_lt hw : (0 : ℝ) ≤ w.1.1)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) U z := hU.uniqueMDiffWithinAt hzU
  -- the lift to the thickened half-plane has an injective differential
  have hliftd : MDifferentiableWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) halfZonePt U z :=
    ((contMDiffOn_halfZonePt.mono hUsub) z hzU).mdifferentiableWithinAt (by simp)
  have hcoord : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) halfZoneCoord
      (halfZonePt z) := contMDiff_halfZoneCoord.mdifferentiableAt (by simp)
  have hcomp := mfderivWithin_comp z (hcoord.mdifferentiableWithinAt (s := univ)) hliftd
    (fun q _ => mem_univ _) hu
  have hcongr : mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (halfZoneCoord ∘ halfZonePt) U z =
      mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) id U z :=
    mfderivWithin_congr_of_mem (fun q hq => halfZoneCoord_halfZonePt (hUsub hq)) hzU
  rw [hcongr, mfderivWithin_id hu] at hcomp
  have hliftinj : Injective (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      halfZonePt U z) := by
    intro v w hvw
    have h1 := DFunLike.congr_fun hcomp v
    have h2 := DFunLike.congr_fun hcomp w
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1 h2
    rw [hvw] at h1
    exact h1.trans h2.symm
  -- the chain rule for the chart
  have hchart : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Prod.map ψ f) (halfZonePt z) := (contMDiff_prodMap_chart hψ hf).mdifferentiableAt (by simp)
  have hcomp2 := mfderivWithin_comp z (hchart.mdifferentiableWithinAt (s := univ)) hliftd
    (fun q _ => mem_univ _) hu
  rw [mfderivWithin_univ] at hcomp2
  have hGd : MDifferentiableWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (halfChart ψ f) U z :=
    hchart.comp_mdifferentiableWithinAt z hliftd
  have hGinj : Injective (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (halfChart ψ f) U z) := by
    change Injective (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Prod.map ψ f ∘ halfZonePt) U z)
    rw [hcomp2]
    exact (injective_mfderiv_prodMap_chart hψ hψd hf hf' _).comp hliftinj
  -- in coordinates
  have hcinj : Injective (fderiv ℝ (fun q => coords (halfChart ψ f q)) z) := by
    have h := (injective_mfderivWithin_iff_coords hGd hu).1 hGinj
    rwa [fderivWithin_of_isOpen hU hzU] at h
  -- the coordinates are an affine function of the squeezed chart
  set L : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun q => (3 * q 0 - 1, q 1, q 2) with hL
  have hLd : DifferentiableAt ℝ L (collarChart ψ f z) := by
    rw [hL]
    fun_prop
  have hΦd : DifferentiableAt ℝ (collarChart ψ f) z :=
    ((contDiffOn_collarChart hψ hf).contDiffAt
      (mem_nhds_iff.2 ⟨U, hUsub, hU, hzU⟩)).differentiableAt (by simp)
  have hLΦ : (fun q => coords (halfChart ψ f q)) = L ∘ collarChart ψ f := by
    funext q
    rw [coords_halfChart]
    simp only [hL, Function.comp_apply, collarChart_apply_zero, collarChart_apply_one,
      collarChart_apply_two]
    refine Prod.ext ?_ rfl
    change chartLevel ψ q.1 = 3 * ((chartLevel ψ q.1 + 1) / 3) - 1
    ring
  rw [hLΦ, fderiv_comp z hLd hΦd] at hcinj
  exact Function.Injective.of_comp hcinj

/-- The squeezed chart is injective on the part of depth at most `d ≤ 3` of the zone between the
two lines of the strands. -/
theorem injOn_collarChart (hψ : InjOn ψ standardHalfDisc) (hf' : ∀ h, 0 < deriv f h) {d : ℝ}
    (hd : d ≤ 3) : InjOn (collarChart ψ f) (turnZone d) := by
  rintro ⟨⟨x₀, x₁⟩, h⟩ ⟨hx0, hxd, hx1, -⟩ ⟨⟨x₀', x₁'⟩, h'⟩ ⟨hx0', hxd', hx1', -⟩ e
  simp only at hx0 hxd hx1 hx0' hxd' hx1'
  have e0 : collarChart ψ f ((x₀, x₁), h) 0 = collarChart ψ f ((x₀', x₁'), h') 0 := by rw [e]
  have e1 : collarChart ψ f ((x₀, x₁), h) 1 = collarChart ψ f ((x₀', x₁'), h') 1 := by rw [e]
  have e2 : collarChart ψ f ((x₀, x₁), h) 2 = collarChart ψ f ((x₀', x₁'), h') 2 := by rw [e]
  rw [collarChart_apply_zero, collarChart_apply_zero] at e0
  rw [collarChart_apply_one, collarChart_apply_one] at e1
  rw [collarChart_apply_two, collarChart_apply_two] at e2
  simp only [chartLevel, chartSecond] at e0 e1 e2
  have hψe : ψ (halfPlanePt x₀ x₁) = ψ (halfPlanePt x₀' x₁') :=
    Prod.ext (Subtype.ext (by linarith)) e1
  have hp := hψ (halfPlanePt_mem_standardHalfDisc (by linarith) (by linarith))
    (halfPlanePt_mem_standardHalfDisc (by linarith) (by linarith)) hψe
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) hp
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) hp
  simp only [halfPlanePt_val_zero, halfPlanePt_val_one, max_eq_left hx0.le,
    max_eq_left hx0'.le] at h0 h1
  have hh : h = h' := (strictMono_of_deriv_pos hf').injective e2
  rw [h0, h1, hh]

/-- The image in the thickened strip of the part of depth at most `d ≤ 3` of the zone between
the two lines lies in the squeeze of the part of depth at most `d` of the half-ball of the
picture. -/
theorem image_collarChart_turnZone_subset {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) {d : ℝ} (hd : d ≤ 3) :
    stripChart (stripMid ε) '' (collarChart ψ f '' turnZone d) ⊆
      collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ d})) := by
  rintro _ ⟨_, ⟨z, ⟨hz0, hzd, hz1, hzh⟩, rfl⟩, rfl⟩
  rw [stripChart_collarChart hε hε3]
  refine mem_image_of_mem _ ⟨halfZonePt z, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
  · exact halfPlanePt_mem_standardHalfDisc (by linarith) (by linarith)
  · exact ⟨le_trans (by norm_num) hzh.1, hzh.2.trans (by norm_num)⟩
  · change (halfPlanePt z.1.1 z.1.2).val 0 ≤ d
    rw [halfPlanePt_val_zero, max_eq_left hz0.le]
    exact hzd

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **The window of the cap in the collar is an implant window.**  Let the band of the
component `k₀` of the germ `(c, a)` be, at the parameters of `[t₀, t₁]` and for `|s| ≤ 1/2`, the
squeeze of the standard cap of the picture `(ψ, f)`, at the cap parameter `ρ t`, and let every
point of the cores in the region `P` be a point of this window.  Then the germ has, in the wall
chart of the strip which is the identity over the middle levels, the implant window
`[t₀, t₁]` (at the speed `1`) whose model is the squeeze of the cap in coordinates, with the
free region `P`. -/
theorem isImplantWindow_capRibbon {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hψ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ψ) (hf : ContDiff ℝ ∞ f) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hlt : t₁ - t₀ < 1)
    (hmem : Icc t₀ t₁ ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hwin : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Sum.elim c a k₀ (t, s) = collarPt (capRibbon ψ f (ρ t, s)))
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ P →
      ∃ t ∈ Icc t₀ t₁, SameParam k k₀ s t) :
    IsImplantWindow (stripChart (stripMid ε)) c a k₀ 0 1 t₀ t₁ (1 / 2)
      (fun p => collarChart ψ f (capCurve (ρ p.1, p.2))) P where
  pos := one_pos
  lt := by rwa [one_mul]
  tau_pos := by norm_num
  lt_x := ht
  mem := by simpa only [zero_add, one_mul] using hmem
  smooth := by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => capCurve (ρ p.1, p.2) :=
      contDiff_capCurve.comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)
    exact (contDiffOn_collarChart hψ hf).comp_contDiff h0 fun p => capCurve_mem_halfZone _
  std := fun x hx t ht => by
    rw [zero_add, one_mul, stripChart_collarChart hε hε3, hwin x hx t (abs_le.1 ht)]
    rfl
  free := fun k s hs hP => by
    obtain ⟨t, ht, hsame⟩ := hfree k s hs hP
    exact ⟨t, ht, by rwa [zero_add, one_mul]⟩

/-- **The cap of an exchange of the strip is moved to the wall of its chart.**  Let `(ψ, f)` be
the chart of a picture at a wall of the thickened strip, and let the germ `(c, a)` have, in the
wall chart of the strip which is the identity over the middle levels, an implant window whose
model is the squeeze of the cap of the picture, run through by a monotone or antitone parameter
`ρ`, with nonvanishing derivative on the window, from `-9/10` to `9/10` or back, and whose free
region contains the squeeze of the part `x₀ ≤ 231/100` of the half-ball of the picture.  Then
for `0 < ξ ≤ 3/2` and `0 < μ ≤ 1` there is a family of germs from `(c, a)` to a germ which
coincides with `(c, a)` off an inner window and has the implant window with the same
parameters, a third of the width, the same free region, and the squeeze of the turn
`chartTurn ξ μ 1` of the chart of the picture as its model: its tip is at the depth `ξ` of the
chart, and its turning part at the depths up to `ξ + μ / 2`. -/
theorem exists_isImplantWindow_chartTurn {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    {W X : Set (Icc (0 : ℝ) 1 × ℝ)}
    {e : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) (EuclideanSpace ℝ (Fin 2))}
    (hW : IsWallChart orientation W e (stripChart (stripMid ε)))
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X c a) (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {s₀ ℓ x₁ x₂ τ : ℝ}
    (hρ' : ∀ x ∈ Icc x₁ x₂, deriv ρ x ≠ 0)
    (hends : (Monotone ρ ∧ ρ x₁ = -(9 / 10) ∧ ρ x₂ = 9 / 10) ∨
      (Antitone ρ ∧ ρ x₁ = 9 / 10 ∧ ρ x₂ = -(9 / 10)))
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hw : IsImplantWindow (stripChart (stripMid ε)) c a k₀ s₀ ℓ x₁ x₂ τ
      (fun p => collarChart ψ f (capCurve (ρ p.1, p.2))) P)
    (hP : collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ⊆ P)
    {ξ μ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    ∃ (y₁ y₂ : ℝ) (C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂ ∧ IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X C A ∧
      C 0 = c ∧ A 0 = a ∧ EqOffArc (C 1) c (A 1) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      IsImplantWindow (stripChart (stripMid ε)) (C 1) (A 1) k₀ s₀ ℓ x₁ x₂ (τ / 3)
        (fun p => collarChart ψ f (chartTurn ξ μ 1 (ρ p.1, p.2))) P := by
  obtain ⟨hψs, hψo, hψinj, -⟩ := hψ
  have hψd := injective_mfderiv_of_preserves hψo
  have hcont : ContinuousOn ρ (Icc x₁ x₂) := hρ.continuous.continuousOn
  have hΦ : ContDiffOn ℝ ∞ (collarChart ψ f) {z | 0 < z.1.1} :=
    (contDiffOn_collarChart hψs hf.1).mono fun z (hz : 0 < z.1.1) =>
      (le_of_lt hz : (0 : ℝ) ≤ z.1.1)
  have hΦP : stripChart (stripMid ε) '' (collarChart ψ f '' turnZone (231 / 100)) ⊆ P :=
    (image_collarChart_turnZone_subset hε hε3 ψ f (by norm_num)).trans hP
  -- the parameter is injective on the window
  have hinj : InjOn ρ (Icc x₁ x₂) := by
    have hlt : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ Icc x₁ x₂, x < y → ρ x ≠ ρ y := by
      intro x hx y hy hxy hEq
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hxy hρ.continuous.continuousOn hEq
      exact hρ' z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hz0
    intro x hx y hy hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt x hx y hy h hEq
    · exact hlt y hy x hx h hEq.symm
  -- the inner window: the parameters of the cap between `-7/8` and `7/8`
  have key : ∀ y₁ y₂ : ℝ, x₁ < y₁ → y₁ < y₂ → y₂ < x₂ →
      (∀ x, x ∉ Ioo y₁ y₂ → 49 / 64 ≤ ρ x ^ 2) → (∀ x ∈ Icc x₁ x₂, ρ x ^ 2 ≤ 81 / 100) →
      ∃ (y₁ y₂ : ℝ) (C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
        (A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
        x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂ ∧ IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X C A ∧
        C 0 = c ∧ A 0 = a ∧ EqOffArc (C 1) c (A 1) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
        IsImplantWindow (stripChart (stripMid ε)) (C 1) (A 1) k₀ s₀ ℓ x₁ x₂ (τ / 3)
          (fun p => collarChart ψ f (chartTurn ξ μ 1 (ρ p.1, p.2))) P := by
    intro y₁ y₂ h1 h12 h2 hout hd
    obtain ⟨C, A, hfam, hC, hA, hoff, hwin⟩ := hw.exists_chartTurn hW hg ⟨h1, h12, h2⟩ hΦ
      (fun z hz => injective_fderiv_collarChart hψs hψd hf.1 hf.2 hz)
      (injOn_collarChart hψinj hf.2 (by norm_num)) hΦP hρ hinj
      (fun x hx => hρ' x ⟨h1.le.trans hx.1, hx.2.trans h2.le⟩) hout
      (fun x hx => by linarith [hd x hx]) hξ hξ' hμ hμ'
    exact ⟨y₁, y₂, C, A, h1, h12, h2, hfam, hC, hA, hoff, hwin⟩
  rcases hends with ⟨hmono, h₁, h₂⟩ | ⟨hanti, h₁, h₂⟩
  · -- the cap is run through from its upper to its lower end
    obtain ⟨y₁, hy₁, hρy₁⟩ : (-(7 / 8) : ℝ) ∈ ρ '' Ioo x₁ x₂ :=
      intermediate_value_Ioo hw.lt_x.le hcont ⟨by rw [h₁]; norm_num, by rw [h₂]; norm_num⟩
    obtain ⟨y₂, hy₂, hρy₂⟩ : (7 / 8 : ℝ) ∈ ρ '' Ioo x₁ x₂ :=
      intermediate_value_Ioo hw.lt_x.le hcont ⟨by rw [h₁]; norm_num, by rw [h₂]; norm_num⟩
    have h12 : y₁ < y₂ := by
      by_contra hle
      have := hmono (not_lt.1 hle)
      rw [hρy₁, hρy₂] at this
      norm_num at this
    refine key y₁ y₂ hy₁.1 h12 hy₂.2 (fun x hx => ?_) fun x hx => ?_
    · rcases le_or_gt x y₁ with h | h
      · have := hmono h
        rw [hρy₁] at this
        nlinarith
      · have hx2 : y₂ ≤ x := not_lt.1 fun h' => hx ⟨h, h'⟩
        have := hmono hx2
        rw [hρy₂] at this
        nlinarith
    · have ha := hmono hx.1
      have hb := hmono hx.2
      rw [h₁] at ha
      rw [h₂] at hb
      nlinarith
  · -- the cap is run through from its lower to its upper end
    obtain ⟨y₁, hy₁, hρy₁⟩ : (7 / 8 : ℝ) ∈ ρ '' Ioo x₁ x₂ :=
      intermediate_value_Ioo' hw.lt_x.le hcont ⟨by rw [h₂]; norm_num, by rw [h₁]; norm_num⟩
    obtain ⟨y₂, hy₂, hρy₂⟩ : (-(7 / 8) : ℝ) ∈ ρ '' Ioo x₁ x₂ :=
      intermediate_value_Ioo' hw.lt_x.le hcont ⟨by rw [h₂]; norm_num, by rw [h₁]; norm_num⟩
    have h12 : y₁ < y₂ := by
      by_contra hle
      have := hanti (not_lt.1 hle)
      rw [hρy₁, hρy₂] at this
      norm_num at this
    refine key y₁ y₂ hy₁.1 h12 hy₂.2 (fun x hx => ?_) fun x hx => ?_
    · rcases le_or_gt x y₁ with h | h
      · have := hanti h
        rw [hρy₁] at this
        nlinarith
      · have hx2 : y₂ ≤ x := not_lt.1 fun h' => hx ⟨h, h'⟩
        have := hanti hx2
        rw [hρy₂] at this
        nlinarith
    · have ha := hanti hx.1
      have hb := hanti hx.2
      rw [h₁] at ha
      rw [h₂] at hb
      nlinarith

end Skein.Bigon

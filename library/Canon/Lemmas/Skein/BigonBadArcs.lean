/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.BadArcEmbedding
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Skein.BigonSpanTop
import Canon.Lemmas.Skein.StateGrading
import Canon.Lemmas.Skein.StripCornerOrder
import Canon.Lemmas.Skein.ThreeEdgesCorner

/-!
# The bad arcs of the bigon

The bigon is the strip `[0, 1] × ℝ`.  The map `Skein.StripCorner.chart` is a smooth chart at its
upper end which preserves the orientations, and it carries the standard corner arc to the arc
across the strip; so this arc with the state `-` on the left and `+` on the right is a bad arc,
and so is, by the rotation of the strip, the arc with the other two different states.  Conversely
a bad arc of the strip has different state sums over the two edges, and the part of the stated
skein algebra of such a degree is spanned by products with a single arc with two different
states.  So a homomorphism of algebras kills the bad arcs as soon as it kills these two arcs.

## Main statements

* `Skein.StripCorner.isOrientedCorner_chart`: the chart at the upper end of the strip.
* `Skein.Bigon.arcs_single_mem_badArcIdeal`: the two arcs with different states.
* `Skein.Bigon.map_mk_eq_zero_of_isBadArc`: a homomorphism that kills them kills all bad arcs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace StripCorner

open Skein.PuncturedHalfPlane Skein.StripBoundary

/-- The inverse of the chart, with values in the half-plane without the origin. -/
def backPunctured (z : Icc (0 : ℝ) 1 × ℝ) : puncturedHalfPlane :=
  ⟨back z, back_ne_zero z⟩

/-- The inverse of the chart is smooth. -/
theorem contMDiff_backPunctured :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ backPunctured := by
  have hcoord : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[Real.exp (-q.2) * (1 - (2 * q.1 - 1) ^ 2) / 4, Real.exp (-q.2) * (2 * q.1 - 1)] :
        EuclideanSpace ℝ (Fin 2)) :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
  intro z
  refine contMDiffWithinAt_of_coe (contMDiff_halfPlane_of_val
    ((hf.comp_contMDiff hcoord).congr fun p => ?_) z)
  ext i
  fin_cases i <;> simp [backPunctured, back]

/-- The chart is smooth away from the origin. -/
theorem contMDiff_chart_comp_val :
    ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ fun w : puncturedHalfPlane => chart w.1 := by
  have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun w : puncturedHalfPlane => w.1.val :=
    (ModelWithCorners.contMDiff (𝓡∂ 2)).comp contMDiff_subtype_val
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | 0 < 4 * v 0 ^ 2 + v 1 ^ 2 ∧ 0 < 2 * v 0 + Real.sqrt (4 * v 0 ^ 2 + v 1 ^ 2)}
  have hmem : ∀ w : puncturedHalfPlane, w.1.val ∈ U := by
    intro w
    refine ⟨?_, scale_pos w.2⟩
    rcases val_ne_zero_of_ne w.2 with h | h <;> positivity
  have hp : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v i) U := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
  have hs : ContDiffOn ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 2) => 2 * v 0 + Real.sqrt (4 * v 0 ^ 2 + v 1 ^ 2)) U :=
    (contDiffOn_const.mul (hp 0)).add
      (((contDiffOn_const.mul ((hp 0).pow 2)).add ((hp 1).pow 2)).sqrt fun v hv => hv.1.ne')
  have hfst : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      fun w : puncturedHalfPlane => (w.1.val 1 / scale w.1 + 1) / 2 :=
    ((((hp 1).div hs fun v hv => hv.2.ne').add contDiffOn_const).div_const
      2).contMDiffOn.comp_contMDiff hval hmem
  have hsnd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun w : puncturedHalfPlane => -Real.log (scale w.1) :=
    ((hs.log fun v hv => hv.2.ne').neg).contMDiffOn.comp_contMDiff hval hmem
  refine ContMDiff.prodMk (contMDiffOn_projIcc.comp_contMDiff hfst fun w => ?_) hsnd
  have h := abs_le.1 (abs_val_one_le_scale w.1)
  have hpos := scale_pos w.2
  constructor
  · have : -1 ≤ w.1.val 1 / scale w.1 := by rw [le_div_iff₀ hpos]; linarith [h.1]
    linarith
  · have : w.1.val 1 / scale w.1 ≤ 1 := by rw [div_le_one hpos]; exact h.2
    linarith

/-- The inverse of the chart is a diffeomorphism of the strip onto the half-plane without the
origin. -/
def backDiffeomorph :
    (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ puncturedHalfPlane where
  toFun := backPunctured
  invFun w := chart w.1
  left_inv := chart_back
  right_inv w := Subtype.ext (back_chart w.2)
  contMDiff_toFun := contMDiff_backPunctured
  contMDiff_invFun := contMDiff_chart_comp_val

/-- The inverse of the chart preserves the orientations: at the point `(0, 0)`, read in the chart
of the left edge, its differential is `(v₀, v₁) ↦ (v₀, 2 v₀ + v₁)`. -/
theorem preserves_backPunctured :
    Bigon.orientation.Preserves (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      backPunctured := by
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph Bigon.orientation
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane) backDiffeomorph with h | h
  · exact h
  exfalso
  let G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    (backPunctured (Bigon.leftChart 1 0 x) : EuclideanHalfSpace 2)
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    !₂[Real.exp (-v 1) * (1 - (2 * (v 0 / (1 + v 0)) - 1) ^ 2) / 4,
      Real.exp (-v 1) * (2 * (v 0 / (1 + v 0)) - 1)]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    p₀.smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
    ((2 : ℝ) • p₀ + p₁).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
  have hFd : HasFDerivAt F D 0 := by
    have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v 0) p₀ 0 := p₀.hasFDerivAt
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v 1) p₁ 0 := p₁.hasFDerivAt
    have hs : HasDerivAt (fun t : ℝ => t / (1 + t)) 1 ((0 : EuclideanSpace ℝ (Fin 2)) 0) := by
      have := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
      simpa [Pi.div_def] using this
    have hu : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => 2 * (v 0 / (1 + v 0)) - 1)
        ((2 : ℝ) • p₀) 0 := by
      simpa using ((hs.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) h0).const_mul
        (2 : ℝ)).sub_const 1
    refine (hasFDerivWithinAt_piLp 2).2 (fun i => ?_) |> hasFDerivWithinAt_univ.1
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine (((h1.neg.exp).mul ((hu.pow 2).const_sub 1)).mul_const (4 : ℝ)⁻¹).congr_fderiv ?_
      ext v
      simp [D, p₀, p₁]
      ring
    · refine ((h1.neg.exp).mul hu).congr_fderiv ?_
      ext v
      simp [D, p₀, p₁]
  have hlc := Bigon.isOrientedHalfDisc_leftChart one_pos 0
  have hpres : halfPlaneOrientation.Preserves (-halfPlaneOrientation) G := by
    have h2 := Manifold.Orientation.restrictOpens_preserves halfPlaneOrientation puncturedHalfPlane
    intro x
    exact Manifold.Orientation.PreservesAt.comp
      (g := (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2))
      (f := fun x => backPunctured (Bigon.leftChart 1 0 x))
      ((Manifold.Orientation.preserves_neg_neg_iff).2 h2 _)
      (Manifold.Orientation.PreservesAt.comp (g := backPunctured) (f := Bigon.leftChart 1 0) (h _)
        (hlc.2.1 x) (contMDiff_backPunctured.mdifferentiableAt (by simp))
        (hlc.1.mdifferentiableAt (by simp)))
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((contMDiff_backPunctured.comp hlc.1).mdifferentiableAt (by simp))
  have hGs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G :=
    contMDiff_subtype_val.comp (contMDiff_backPunctured.comp hlc.1)
  have hval : ∀ x : EuclideanHalfSpace 2, (G x).val = F x.val := by
    intro x
    ext i
    have h : ((projIcc 0 1 zero_le_one (x.val 0 / (1 + x.val 0)) : Icc (0 : ℝ) 1) : ℝ) =
        x.val 0 / (1 + x.val 0) := Bigon.leftChart_fst_coe 1 0 x
    fin_cases i <;> simp [G, F, backPunctured, back, Bigon.leftChart, h]
  have hmf : mfderiv (𝓡∂ 2) (𝓡∂ 2) G 0 = D := by
    rw [Manifold.mfderiv_modelSpace_eq_fderivWithin (hGs.mdifferentiableAt (by simp))]
    have hz : (𝓡∂ 2) (0 : EuclideanHalfSpace 2) = 0 := rfl
    rw [hz]
    refine HasFDerivWithinAt.fderivWithin (hFd.hasFDerivWithinAt.congr ?_ ?_)
      ((𝓡∂ 2).uniqueDiffOn _ ⟨0, hz⟩)
    · rintro _ ⟨x, rfl⟩
      show (G ((𝓡∂ 2).symm ((𝓡∂ 2) x))).val = _
      rw [(𝓡∂ 2).left_inv]
      exact hval x
    · show (G ((𝓡∂ 2).symm 0)).val = _
      rw [← hz, (𝓡∂ 2).left_inv]
      exact hval 0
  have hdet : 0 < LinearMap.det
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, D, p₀, p₁]
  exact (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (o := halfPlaneOrientation)
    (o₂ := halfPlaneOrientation) rfl rfl hmf hdet).not_neg (hpres 0)

/-- The chart at the upper end preserves the orientations. -/
theorem preserves_chart_comp_val :
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane).Preserves Bigon.orientation
      fun w : puncturedHalfPlane => chart w.1 := by
  intro y
  have h := Manifold.Orientation.PreservesAt.of_comp_right
    (ψ := fun w : puncturedHalfPlane => chart w.1) (preserves_backPunctured (chart y.1))
    (by
      rw [show (fun w : puncturedHalfPlane => chart w.1) ∘ backPunctured = id from
        funext chart_back]
      exact Manifold.Orientation.preservesAt_id _ _)
    (contMDiff_chart_comp_val.mdifferentiableAt (by simp))
    (contMDiff_backPunctured.mdifferentiableAt (by simp))
  rwa [show backPunctured (chart y.1) = y from Subtype.ext (back_chart y.2)] at h

/-- The chart at the upper end of the strip, as a function on the half-plane whose value at the
origin plays no role. -/
def upperChart (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × ℝ :=
  chart (incl x).1

/-- Away from the origin the function is the chart. -/
theorem upperChart_apply {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : upperChart x = chart x := by
  rw [upperChart, coe_incl hx]

/-- The standard curve does not pass through the origin. -/
theorem ne_zero_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) :
    x ≠ 0 := by
  rintro rfl
  have h : 4 * (0 : EuclideanHalfSpace 2).1 0 = 1 - (0 : EuclideanHalfSpace 2).1 1 ^ 2 := hx
  rw [show (0 : EuclideanHalfSpace 2).1 0 = 0 from rfl,
    show (0 : EuclideanHalfSpace 2).1 1 = 0 from rfl] at h
  norm_num at h

/-- **The upper end of the strip is a boundary puncture**, with the chart
`Skein.StripCorner.upperChart`. -/
theorem isOrientedCorner_chart : IsOrientedCorner Bigon.orientation upperChart := by
  refine ⟨contMDiff_chart_comp_val.comp_contMDiffOn contMDiffOn_incl,
    fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (g := fun w : puncturedHalfPlane => chart w.1)
      (f := incl) (preserves_chart_comp_val _) (preservesAt_incl halfPlaneOrientation hx)
      (contMDiff_chart_comp_val.mdifferentiableAt (by simp))
      (((contMDiffOn_incl _ hx).contMDiffAt
        (isOpen_compl_zero.mem_nhds hx)).mdifferentiableAt (by simp))
  · have e : (standardHalfDisc \ {0}).domRestrict upperChart =
        (standardHalfDisc \ {0}).domRestrict chart := funext fun x => upperChart_apply x.2.2
    rw [e]
    have : T2Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    exact isClosedEmbedding_chart TwoPunctures.isCompact_standardHalfDisc.isClosed
  · rw [upperChart_apply hx]
    exact chart_mem_boundary_iff hx
  · rintro ⟨ψ', hψ', he⟩
    have himg : upperChart '' cornerCurve = crossSegment := by
      rw [← chart_image_cornerCurve]
      exact image_congr fun x hx => upperChart_apply (ne_zero_of_mem_cornerCurve hx)
    rw [himg] at he
    let B := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)
    have hsub : ∀ h : Icc (0 : ℝ) 1 × ℝ, h ∈ crossSegment → h ∈ B →
        h ∈ range fun t : ℝ => ψ' (bd t) := by
      intro z hz hzB
      rw [← he] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x.1 1, congrArg ψ' (ext_val (by simp [bd, (hψ'.2.2.2 x).1 hzB]) (by simp [bd]))⟩
    have hr : range (fun t : ℝ => ψ' (bd t)) ⊆ B := by
      rintro _ ⟨t, rfl⟩
      exact (hψ'.2.2.2 _).2 (by simp [bd])
    have hpre : IsPreconnected (range fun t : ℝ => ψ' (bd t)) :=
      isPreconnected_range (hψ'.1.continuous.comp continuous_bd)
    have hl : leftPt 0 ∈ B := (mem_boundary_strip_iff _).2 (Or.inl rfl)
    have hr' : rightPt 0 ∈ B := (mem_boundary_strip_iff _).2 (Or.inr rfl)
    have h := hpre.subset_connectedComponentIn (hsub _ rfl hl) hr (hsub _ rfl hr')
    rw [connectedComponentIn_boundary_strip hl] at h
    have h' : ((rightPt 0).1 : ℝ) = ((leftPt 0).1 : ℝ) := h
    exact one_ne_zero h'

end StripCorner

namespace Bigon

open StripCorner HalfPlaneBoundary StripBoundary

/-- The arc across the strip rising from the height `0` to the height `1` is the image of the
standard corner arc under the chart at the upper end. -/
theorem isCornerArc_stripTangle (μ ν : ℤˣ) :
    (stripTangle 0 1 (1 / 4) (by norm_num) μ ν).IsCornerArc orientation μ ν := by
  refine ⟨upperChart, id, isOrientedCorner_chart, ⟨contDiff_id, fun h => by simp⟩, ?_,
    funext fun l => ?_⟩
  · ext q
    rw [mem_stripTangle_bands]
    constructor
    · rintro ⟨hy, hq⟩
      have hc : back q.1 ∈ cornerCurve := by
        change 4 * (back q.1).val 0 = 1 - (back q.1).val 1 ^ 2
        simp [back, hy]
        ring
      refine ⟨(back q.1, q.2), ⟨hc, ?_⟩, Prod.ext ?_ rfl⟩
      · change |q.2 - (1 + (back q.1).val 1) / 2| ≤ 1 / 4
        simpa [back, hy] using hq
      · exact (upperChart_apply (back_ne_zero _)).trans (chart_back _)
    · rintro ⟨p, ⟨hp, hh⟩, rfl⟩
      have hs : scale p.1 = 1 := scale_eq_one_of_mem_cornerCurve hp
      change (upperChart p.1).2 = 0 ∧ |p.2 - (0 + (1 - 0) * ((upperChart p.1).1 : ℝ))| ≤ 1 / 4
      rw [upperChart_apply (ne_zero_of_mem_cornerCurve hp), chart_snd, chart_fst, hs]
      refine ⟨by simp, ?_⟩
      convert hh using 2
      ring
  · ext q
    rw [mem_stripTangle_ends]
    have hne : ∀ b : ℝ, b ≠ 0 → bpt b ≠ 0 := fun b hb h => hb (by
      rw [← bpt_val_one b, h]
      rfl)
    have hcl : upperChart (bpt (-1)) = leftPt 0 := by
      rw [upperChart_apply (hne (-1) (by norm_num)), chart_bpt_neg (by norm_num)]
      simp
    have hcr : upperChart (bpt 1) = rightPt 0 := by
      rw [upperChart_apply (hne 1 one_ne_zero), chart_bpt_pos one_pos]
      simp
    constructor
    · rintro ⟨hy, ⟨hl, hx, hq⟩ | ⟨hl, hx, hq⟩⟩
      · refine Or.inl (Or.inr ⟨⟨(bpt (-1), q.2), ⟨bpt_val_zero _, bpt_val_one _, by simpa using hq⟩,
          Prod.ext (hcl.trans (Prod.ext (Subtype.ext hx.symm) hy.symm)) rfl⟩, hl⟩)
      · refine Or.inr ⟨⟨(bpt 1, q.2), ⟨bpt_val_zero _, bpt_val_one _, by simpa using hq⟩,
          Prod.ext (hcr.trans (Prod.ext (Subtype.ext hx.symm) hy.symm)) rfl⟩, hl⟩
    · rintro ((hq | ⟨⟨p, ⟨h0, h1, hh⟩, rfl⟩, hl⟩) | ⟨⟨p, ⟨h0, h1, hh⟩, rfl⟩, hl⟩)
      · exact absurd hq (notMem_empty _)
      · have hp : p.1 = bpt (-1) := PuncturedHalfPlane.ext_val (by simp [h0, bpt_val_zero]) (by simp [h1, bpt_val_one])
        change (upperChart p.1).2 = 0 ∧ _
        rw [hp]
        refine ⟨by rw [hcl]; rfl, Or.inl ⟨hl, ?_, by simpa using hh⟩⟩
        change ((upperChart p.1).1 : ℝ) = 0
        rw [hp, hcl]
        rfl
      · have hp : p.1 = bpt 1 := PuncturedHalfPlane.ext_val (by simp [h0, bpt_val_zero]) (by simp [h1, bpt_val_one])
        change (upperChart p.1).2 = 0 ∧ _
        rw [hp]
        refine ⟨by rw [hcr]; rfl, Or.inr ⟨hl, ?_, by simpa using hh⟩⟩
        change ((upperChart p.1).1 : ℝ) = 1
        rw [hp, hcr]
        rfl

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The single horizontal arc has the class of the arc rising across the strip. -/
theorem mk_stripTangle_eq_arcs_single (s t : ℤˣ) :
    StatedSkein.mk orientation R r (stripTangle 0 1 (1 / 4) (by norm_num) s t) =
      arcs R r ![s] ![t] := by
  have hinj : ∀ y : Fin 1 → ℝ, Function.Injective y := fun _ => Function.injective_of_subsingleton _
  have hsep : ∀ (h : Fin 1 → ℝ) (i j : Fin 1), i ≠ j → 1 ≤ |h i - h j| := fun _ i j hij =>
    absurd (Subsingleton.elim i j) hij
  have e : stripTangle 0 1 (1 / 4) (by norm_num) s t =
      levelTangle (fun _ => 0) (fun _ => 0) (fun _ => 1) (hinj _) (hsep _) (hsep _)
        (endLabels ![s] ![t]) := by
    refine (eq_stripTangle (by norm_num) (Set.ext fun q => ?_) fun l => Set.ext fun q => ?_).symm
    · simp only [levelTangle, mem_bandSystemSet_levelBand, Fin.exists_fin_one]
      simp
    · simp only [levelTangle, mem_bandEnds_levelBand, Fin.exists_fin_one]
      simp [endLabels]
  rw [e, arcs, arcs_one_eq_levelTangle]
  exact (StatedSkein.mk_eq_of_isotopic
      (isotopic_levelTangle _ _ _ _ _ _ (fun i j => by simp [Subsingleton.elim i j])
        (fun i j => by simp [Subsingleton.elim i j]) (fun i j => by simp [Subsingleton.elim i j]) _))

/-- **The two single arcs with different states lie in the ideal of bad arcs.** -/
theorem arcs_single_mem_badArcIdeal (η : ℤˣ) :
    arcs R r ![η] ![-η] ∈ StatedSkein.badArcIdeal orientation R r := by
  have h : arcs R r ![-1] ![1] ∈ StatedSkein.badArcIdeal orientation R r := by
    rw [← mk_stripTangle_eq_arcs_single]
    exact TwoSidedIdeal.subset_span
      ⟨_, (isCornerArc_stripTangle (-1) 1).isBadArc, rfl⟩
  rcases Int.units_eq_one_or η with rfl | rfl
  · obtain ⟨F, hF⟩ := StatedSkein.exists_algHom_mapEmbedding R r isMarkedEmbedding_rotate
    have := StatedSkein.apply_mem_badArcIdeal isMarkedEmbedding_rotate isMarkedEmbedding_rotate
      rotate_rotate rotate_rotate hF h
    rwa [arcs, hF, mapEmbedding_rotate_arcs] at this
  · rwa [neg_neg]

/-- The state sum of parallel arcs over the left edge is the sum of their left states, and over
the right edge the sum of their right states. -/
theorem stateSum_arcs {n : ℕ} (η μ : Fin n → ℤˣ) :
    (arcs.tangle 1 η μ).stateSum {z | (z.1 : ℝ) = 0} = ∑ j, (η j : ℤ) ∧
      (arcs.tangle 1 η μ).stateSum {z | (z.1 : ℝ) = 1} = ∑ j, (μ j : ℤ) := by
  have hp := isTangleParam_band (hl := fun j : Fin n => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
    (hr := fun j : Fin n => ((j : ℕ) : ℝ)) (fun _ _ h => one_le_abs_units_mul_sub 1 h)
    (fun _ _ h => one_le_abs_sub h) fun i => i.elim0
  have e0 : ∀ y : ℝ, ((path y 0).1 : ℝ) = 0 := fun y =>
    path_fst_coe y (left_mem_Icc.2 zero_le_one)
  have e1 : ∀ y : ℝ, ((path y 1).1 : ℝ) = 1 := fun y =>
    path_fst_coe y (right_mem_Icc.2 zero_le_one)
  constructor
  · rw [(arcs.tangle 1 η μ).stateSum_eq hp (σ := endLabels η μ) rfl, paramStateSum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, band, verticalBand, endParam, endLabels, mem_ofPred_eq,
      cond_true, cond_false, e0, e1]
    norm_num
  · rw [(arcs.tangle 1 η μ).stateSum_eq hp (σ := endLabels η μ) rfl, paramStateSum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, band, verticalBand, endParam, endLabels, mem_ofPred_eq,
      cond_true, cond_false, e0, e1]
    norm_num

/-- A homomorphism that kills the two single arcs with different states kills every family of
parallel arcs one of which has two different states. -/
theorem map_arcs_eq_zero {A : Type*} [Ring A] [Algebra R A]
    (Φ : StatedSkein orientation R r →ₐ[R] A) (hΦ : ∀ η : ℤˣ, Φ (arcs R r ![η] ![-η]) = 0) :
    ∀ {n : ℕ} {η μ : Fin n → ℤˣ}, η ≠ μ → Φ (arcs R r η μ) = 0 := by
  intro n
  induction n with
  | zero => exact fun h => absurd (funext fun j => j.elim0) h
  | succ n ih =>
    intro η μ hne
    rw [arcs, mk_arcs_one_succ, map_mul]
    by_cases hlast : η (Fin.last n) = μ (Fin.last n)
    · have hrest : (fun j : Fin n => η j.castSucc) ≠ fun j : Fin n => μ j.castSucc := fun h =>
        hne (funext fun j => Fin.lastCases hlast (fun i => congrFun h i) j)
      rw [show StatedSkein.mk orientation R r
          (arcs.tangle 1 (fun j : Fin n => η j.castSucc) fun j : Fin n => μ j.castSucc) =
        arcs R r (fun j : Fin n => η j.castSucc) (fun j : Fin n => μ j.castSucc) from rfl, ih hrest, mul_zero]
    · rw [Int.units_ne_iff_eq_neg.1 (Ne.symm hlast)]
      rw [show StatedSkein.mk orientation R r
          (arcs.tangle 1 ![η (Fin.last n)] ![-η (Fin.last n)]) =
        arcs R r ![η (Fin.last n)] ![-η (Fin.last n)] from rfl, hΦ, zero_mul]

/-- **The homomorphisms that kill the bad arcs of the bigon**: a homomorphism of algebras that
kills the two single arcs with different states kills the class of every bad arc, as this class
has different state sums over the two edges. -/
theorem map_mk_eq_zero_of_isBadArc {A : Type*} [Ring A] [Algebra R A]
    (Φ : StatedSkein orientation R r →ₐ[R] A) (hΦ : ∀ η : ℤˣ, Φ (arcs R r ![η] ![-η]) = 0)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ}
    (hT : T.IsBadArc orientation) : Φ (StatedSkein.mk orientation R r T) = 0 := by
  obtain ⟨ψ, hψ, hsum⟩ := hT.exists_stateSum_eq
  let C : Fin 2 → Set (Icc (0 : ℝ) 1 × ℝ) :=
    fun i => {z | (z.1 : ℝ) = ((i : ℕ) : ℝ)}
  have hC : ∀ i, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ), x ∈ C i →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x ⊆ C i := by
    intro i x hx hxi y hy
    rw [connectedComponentIn_boundary_strip hx] at hy
    exact (show (y.1 : ℝ) = x.1 from hy).trans hxi
  have hne : T.stateSum (C 0) ≠ T.stateSum (C 1) := by
    rw [hsum _ (hC 0), hsum _ (hC 1)]
    -- the two ends of the corner arc lie on different edges
    let χ : EuclideanHalfSpace 2 → puncturedHalfPlane := fun x => toPunctured (ψ x)
    have hb : ∀ x ≠ 0, (χ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0) := fun x hx => by
      rw [← hψ.2.2.2.1 x hx, PuncturedHalfPlane.mem_boundary_iff, (toPunctured_val (ψ x)).1,
        mem_boundary_strip_iff, mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]
      constructor
      · intro h
        rcases (ψ x).1.2.1.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        rcases (ψ x).1.2.2.eq_or_lt with h1 | h1
        · exact Or.inr h1
        · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
            (by nlinarith [Real.pi_pos])).ne'
      · rintro (h | h) <;> simp [h]
    have hcl : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict χ) :=
      puncturedDiffeomorph.toHomeomorph.isClosedEmbedding.comp hψ.2.2.1
    have hedges := PuncturedHalfPlane.not_pos_iff_pos_of_isClosedEmbedding hcl hb
    have hside : ∀ b : ℝ, b ≠ 0 → ((ψ (PuncturedHalfPlane.bd b)).1 : ℝ) = 0 ∧
          0 < (χ (PuncturedHalfPlane.bd b) : EuclideanHalfSpace 2).val 1 ∨
        ((ψ (PuncturedHalfPlane.bd b)).1 : ℝ) = 1 ∧
          ¬0 < (χ (PuncturedHalfPlane.bd b) : EuclideanHalfSpace 2).val 1 := by
      intro b hb'
      have hm := (hψ.2.2.2.1 _ (PuncturedHalfPlane.bd_ne_zero hb')).2
        (by simp [PuncturedHalfPlane.bd])
      have hv := (toPunctured_val (ψ (PuncturedHalfPlane.bd b))).2
      rcases (mem_boundary_strip_iff _).1 hm with h | h
      · refine Or.inl ⟨h, ?_⟩
        rw [show (χ (PuncturedHalfPlane.bd b) : EuclideanHalfSpace 2).val 1 = _ from hv, h]
        simp [Real.exp_pos]
      · refine Or.inr ⟨h, ?_⟩
        rw [show (χ (PuncturedHalfPlane.bd b) : EuclideanHalfSpace 2).val 1 = _ from hv, h]
        simp [Real.exp_nonneg]
    rcases hside 1 one_ne_zero with ⟨h1, g1⟩ | ⟨h1, g1⟩ <;>
      rcases hside (-1) (neg_ne_zero.2 one_ne_zero) with ⟨h2, g2⟩ | ⟨h2, g2⟩
    · exact absurd (iff_of_true g1 g2) hedges
    · simp only [C, mem_ofPred_eq, h1, h2]
      norm_num
    · simp only [C, mem_ofPred_eq, h1, h2]
      norm_num
    · exact absurd (iff_of_false g1 g2) hedges
  obtain ⟨ε, hε⟩ := exists_counit R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  have hspan := span_arcs_eq_top R r ε hε Δ hΔ
  rw [← StatedSkein.stateSumPart_mk_self orientation R r C hC T]
  have hker : ⊤ ≤ LinearMap.ker (Φ.toLinearMap.comp
      (StatedSkein.stateSumPart orientation R r C hC (StatedTangle.stateDegree C T))) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨n, η, μ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, arcs,
      StatedSkein.stateSumPart_mk]
    split_ifs with hd
    · refine map_arcs_eq_zero R r Φ hΦ fun he => hne ?_
      subst he
      have h0 := congrFun hd 0
      have h1 := congrFun hd 1
      simp only [StatedTangle.stateDegree, C, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one] at h0 h1 ⊢
      rw [← h0, ← h1, (stateSum_arcs η η).1, (stateSum_arcs η η).2]
    · exact map_zero _
  exact hker Submodule.mem_top

end Bigon

end Skein

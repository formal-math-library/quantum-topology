/-
Vertical bands over an embedded arc with its ends over the end locus: the curve and the height
recovered from the band, and the isotopy class.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.TangleEnds

/-!
# Vertical bands over an embedded arc

A vertical band over an arc `γ` that is a boundary tangle determines the arc up to isotopy of
tangles, when the arc is injective and its two end points lie over different connected
components of the end locus: the height function can be changed to `0` and the half-width to `1`
along a straight line.

## Main results

* `Skein.VerticalArcTangle.contMDiffOn_curve`, `Skein.VerticalArcTangle.contDiffOn_height`,
  `Skein.VerticalArcTangle.mfderivWithin_curve_ne_zero`,
  `Skein.VerticalArcTangle.curve_mem_boundary_iff`, `Skein.VerticalArcTangle.curve_mem`: the
  properties of the curve and of the height function of a vertical band that is a boundary
  tangle with one rectangle.
* `Skein.isotopic_arcTangle_verticalBand_zero_one`: the tangle of the band is isotopic to the
  tangle of the band of height `0` and half-width `1` over the same arc.
* `Skein.class_arcTangle_verticalBand_eq`: two vertical bands over the same arc have the same
  isotopy class.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

namespace VerticalArcTangle

variable {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}

/-- A point `(t, 0)` with `t ∈ [0, 1]` lies in the rectangle `[0, 1] × [-1, 1]`. -/
theorem mk_zero_mem_bandRect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ bandRect :=
  ⟨ht, by norm_num, by norm_num⟩

/-- The curve of a vertical band that is a boundary tangle with one rectangle is smooth on
`[0, 1]`. -/
theorem contMDiffOn_curve
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 1) :=
    (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
  exact contMDiff_fst.comp_contMDiffOn ((h.1.2.1 0).comp h1 fun _ ht => mk_zero_mem_bandRect ht)

/-- The height function of a vertical band that is a boundary tangle with one rectangle is
smooth on `[0, 1]`. -/
theorem contDiffOn_height
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r)) :
    ContDiffOn ℝ ∞ η (Icc 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 1) :=
    (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => η t + r * 0) (Icc 0 1) :=
    contMDiff_snd.comp_contMDiffOn ((h.1.2.1 0).comp h1 fun _ ht => mk_zero_mem_bandRect ht)
  have h3 : (fun t : ℝ => η t + r * 0) = η := by
    funext t
    simp
  rw [h3] at h2
  exact contMDiffOn_iff_contDiffOn.1 h2

/-- The curve of a vertical band that is a boundary tangle with one rectangle has nonzero
velocity at the first coordinate of every point of the rectangle. -/
theorem mfderivWithin_curve_fst_ne_zero
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) p.1 ≠ 0 := by
  intro h0
  have hr : r ≠ 0 := by
    rintro rfl
    have hmono := h.2.2.1 0 0 (by simp)
    have := hmono (a := -1) (b := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    simp [verticalBand] at this
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc 0 1) p.1 :=
    (contMDiffOn_curve h).mdifferentiableOn (by simp) p.1 hp.1
  have hη : DifferentiableWithinAt ℝ η (Icc 0 1) p.1 :=
    (contDiffOn_height h).differentiableOn (by simp) p.1 hp.1
  have hζ : HasFDerivWithinAt (fun q : ℝ × ℝ => η q.1 + r * q.2)
      ((fderivWithin ℝ η (Icc 0 1) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        r • ContinuousLinearMap.snd ℝ ℝ ℝ) bandRect p :=
    (hη.hasFDerivWithinAt.comp p hasFDerivWithinAt_fst bandRect_subset_fst).add
      (hasFDerivWithinAt_snd.const_mul r)
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand γ η r) bandRect p _ :=
    hasMFDerivWithinAt_curve_height (I := I) bandRect_subset_fst hγ.hasMFDerivWithinAt hζ
  have hinj := h.1.2.2.1 0 p hp
  rw [hd.mfderivWithin (uniqueMDiffOn_bandRect p hp), h0] at hinj
  have hinj' : Function.Injective
      ((((0 : ℝ →L[ℝ] E).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((fderivWithin ℝ η (Icc 0 1) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          r • ContinuousLinearMap.snd ℝ ℝ ℝ)) : ℝ × ℝ → E × ℝ) := hinj
  have e : ((r, -fderivWithin ℝ η (Icc 0 1) p.1 1) : ℝ × ℝ) = 0 := by
    apply hinj'
    refine Prod.ext ?_ ?_
    · simp
    · have hlin : fderivWithin ℝ η (Icc 0 1) p.1 r = r * fderivWithin ℝ η (Icc 0 1) p.1 1 := by
        have := (fderivWithin ℝ η (Icc 0 1) p.1).map_smul r 1
        simpa using this
      simp [hlin]
  exact hr (congrArg Prod.fst e)

/-- The curve of a vertical band that is a boundary tangle with one rectangle has nonzero
velocity on `[0, 1]`. -/
theorem mfderivWithin_curve_ne_zero
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0 :=
  mfderivWithin_curve_fst_ne_zero h (mk_zero_mem_bandRect ht)

/-- The curve of a vertical band that is a boundary tangle with one rectangle meets the boundary
of the surface exactly at its two end points. -/
theorem curve_mem_boundary_iff
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1 := by
  have key := h.1.2.2.2.2.1 0 (t, 0) (mk_zero_mem_bandRect ht)
  rw [ModelWithCorners.boundary_of_boundaryless_right] at key
  exact ⟨fun hb => key.1 ⟨hb, mem_univ _⟩, fun h01 => (key.2 h01).1⟩

/-- The two end points of the curve of a vertical band that is a boundary tangle with one
rectangle lie in the end locus. -/
theorem curve_mem
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r)) :
    γ 0 ∈ X ∧ γ 1 ∈ X :=
  ⟨(h.2.1 0 0 (by simp) 0 ⟨by norm_num, by norm_num⟩).1,
    (h.2.1 0 1 (by simp) 0 ⟨by norm_num, by norm_num⟩).1⟩

end VerticalArcTangle

/-- The vertical band of height `0` and half-width `1` over a curve, taken over the rectangle
`[0, 1] × [-1, 1]`, sweeps out the product of the curve with the segment `[-1, 1]`. -/
theorem image_verticalBand_zero_one {F : Type*} (γ : ℝ → F) :
    verticalBand γ (fun _ => 0) 1 '' bandRect = (γ '' Icc 0 1) ×ˢ Icc (-1 : ℝ) 1 := by
  rw [image_verticalBand_bandRect _ _ one_pos]
  ext p
  simp only [mem_ofPred_eq, sub_zero, mem_prod, mem_image, mem_Icc, abs_le]
  constructor
  · rintro ⟨t, ht, e, hp⟩
    exact ⟨⟨t, ht, e.symm⟩, hp⟩
  · rintro ⟨⟨t, ht, e⟩, hp⟩
    exact ⟨t, ht, e.symm, hp⟩

/-- **The vertical bands over an embedded arc are isotopic.**  Let the vertical band over an arc
`γ`, with height function `η` and half-width `r > 0`, be a boundary tangle with one rectangle,
the arc being injective on `[0, 1]` with its two end points over different connected components
of the end locus.  Then the band of height `0` and half-width `1` over `γ` is a boundary tangle
as well, and the tangles of the two bands, with the same labels, are isotopic. -/
theorem isotopic_arcTangle_verticalBand_zero_one {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : InjOn γ (Icc 0 1))
    (hcomp : connectedComponentIn X (γ 0) ≠ connectedComponentIn X (γ 1)) (ε₁ ε₂ : L) :
    ∃ h' : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1),
      (arcTangle h ε₁ ε₂).IsotopicB (arcTangle h' ε₁ ε₂) := by
  have hγ := VerticalArcTangle.contMDiffOn_curve h
  have hη := VerticalArcTangle.contDiffOn_height h
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ (fun t => (1 - u) * η t) ((1 - u) * r + u)) := by
    intro u hu
    have hpos : 0 < (1 - u) * r + u := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hr
      · have : 0 ≤ (1 - u) * r := mul_nonneg (by linarith [hu.2]) hr.le
        linarith
    exact isTangleParam_verticalArc _ hγ
      (fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero h ht)
      (contDiffOn_const.mul hη) hpos hinj
      (fun t ht => VerticalArcTangle.curve_mem_boundary_iff h ht)
      (VerticalArcTangle.curve_mem h).1 (VerticalArcTangle.curve_mem h).2
      (fun e => absurd e hcomp)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e1 : (fun _ : Fin 1 => verticalBand γ (fun t => (1 - (1 : ℝ)) * η t)
      ((1 - (1 : ℝ)) * r + 1)) = fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1 := by
    simp only [sub_self, zero_mul, zero_add]
  have e0 : (fun _ : Fin 1 => verticalBand γ (fun t => (1 - (0 : ℝ)) * η t)
      ((1 - (0 : ℝ)) * r + 0)) = fun _ : Fin 1 => verticalBand γ η r := by
    simp only [sub_zero, one_mul, add_zero]
  have h' : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) := by
    have := hfam 1 h1
    rwa [e1] at this
  refine ⟨h', 0, 1, fun _ i => i.elim0,
    fun u _ => verticalBand γ (fun t => (1 - u) * η t) ((1 - u) * r + u),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, hfam, ?_, ?_⟩
  · have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
      fun p hp => hp.2.1
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => γ p.2.1)
        (univ ×ˢ bandRect) :=
      hγ.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hsub
    have hη' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η p.2.1) (univ ×ˢ bandRect) :=
      hη.comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * η p.2.1 + ((1 - p.1) * r + p.1) * p.2.2) (univ ×ˢ bandRect) := by
      have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.1) := by fun_prop
      have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((1 - p.1) * r + p.1) * p.2.2) := by fun_prop
      exact (ha.contDiffOn.mul hη').add hb.contDiffOn
    exact hfst.prodMk hsnd.contMDiffOn
  · simp only [sub_zero, one_mul, add_zero]
    rfl
  · simp only [sub_self, zero_mul, zero_add]
    rfl

/-- **The class of a vertical band over an embedded arc depends only on the arc.**  Two vertical
bands over the same arc `γ`, injective on `[0, 1]` with its two end points over different
connected components of the end locus, which are boundary tangles with one rectangle, have the
same isotopy class, whatever their height functions and half-widths. -/
theorem class_arcTangle_verticalBand_eq {γ : ℝ → S} {η η' : ℝ → ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r')
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η' r'))
    (hinj : InjOn γ (Icc 0 1))
    (hcomp : connectedComponentIn X (γ 0) ≠ connectedComponentIn X (γ 1)) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle h ε₁ ε₂) : StatedTangle.Class I X L) =
      Quot.mk _ (arcTangle h' ε₁ ε₂) := by
  obtain ⟨h₀, hi⟩ := isotopic_arcTangle_verticalBand_zero_one hr h hinj hcomp ε₁ ε₂
  obtain ⟨h₀', hi'⟩ := isotopic_arcTangle_verticalBand_zero_one hr' h' hinj hcomp ε₁ ε₂
  exact (Quot.sound hi).trans (Quot.sound hi').symm

end Skein

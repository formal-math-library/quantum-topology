/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonStrip.HalfBallNhds
import Canon.Lemmas.Skein.BigonWallExchange.ChartCoords

/-!
# A box at the wall inside the near part of the half-ball of a chart of the strip

For a chart `ψ` of the strip `[0, 1] × ℝ` at a wall and a change of heights `f`, the image under
`ψ × f` of the part `x₀ ≤ 1` of the standard half-ball contains a box at the wall along the
whole segment of the wall between the images of the two points `(0, 1)` and `(0, -1)`, at all
the heights of `[f (-1), f 2]`.

The image of the half-ball is a neighbourhood of the images of the points of the wall
(`Skein.Bigon.image_standardHalfBall_mem_nhds`).  The map `ψ × f` is injective on the half-ball,
which is compact, so that the image of the part `x₀ ≥ 1` is a closed set which does not contain
these points: the image of the part `x₀ ≤ 1` is a neighbourhood of them as well.  The segment of
the wall at the heights `[f (-1), f 2]` is compact and consists of such images, by the
intermediate value theorem along the wall and along the heights; so one width serves for all
its points.

## Main statements

* `Skein.Bigon.image_standardHalfBall_inter_le_one_mem_nhds`: the image of the part `x₀ ≤ 1` of
  the half-ball is a neighbourhood of the images of the points of the wall.
* `Skein.Bigon.exists_wallBox_subset_image`: the box at the wall.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The image of the part `x₀ ≤ 1` of the standard half-ball under the product of a chart of the
strip at a wall and a change of heights is a neighbourhood of the image of every point
`((0, b), h)` of the wall with `|b| < 3` and `|h| < 3`. -/
theorem image_standardHalfBall_inter_le_one_mem_nhds (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {b h : ℝ} (hb : |b| < 3) (hh : |h| < 3) :
    Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 1}) ∈
      𝓝 (Prod.map ψ f (halfPlanePt 0 b, h)) := by
  set q : EuclideanHalfSpace 2 × ℝ := (halfPlanePt 0 b, h) with hq_def
  have hq : ∀ k, |q.1.val k| < 3 := by
    intro k
    fin_cases k
    · change |max (0 : ℝ) 0| < 3
      norm_num
    · exact hb
  have hqB : q ∈ standardHalfBall :=
    ⟨fun k => (hq k).le, ⟨(abs_lt.1 hh).1.le, (abs_lt.1 hh).2.le⟩⟩
  have hB : IsCompact (standardHalfBall : Set (EuclideanHalfSpace 2 × ℝ)) :=
    TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc
  have hcont : Continuous (Prod.map ψ f) := hψ.1.continuous.prodMap hf.1.continuous
  have hinj : InjOn (Prod.map ψ f) standardHalfBall := fun x hx y hy hxy =>
    Prod.ext (hψ.2.2.1 hx.1 hy.1 (congrArg Prod.fst hxy))
      ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd hxy))
  -- the far part of the half-ball is compact and its image does not contain the point
  set C : Set (EuclideanHalfSpace 2 × ℝ) := standardHalfBall ∩ {z | 1 ≤ z.1.1 0} with hC_def
  have hCc : IsCompact C := by
    refine hB.inter_right (isClosed_le continuous_const ?_)
    exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hCn : (Prod.map ψ f '' C)ᶜ ∈ 𝓝 (Prod.map ψ f q) := by
    refine (hCc.image hcont).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨y, hy, hyq⟩
    have h1 : y = q := hinj hy.1 hqB hyq
    have h2 : (1 : ℝ) ≤ q.1.1 0 := h1 ▸ hy.2
    have h3 : q.1.1 0 = max (0 : ℝ) 0 := rfl
    rw [h3, max_self] at h2
    exact absurd h2 (by norm_num)
  refine Filter.mem_of_superset
    (Filter.inter_mem (image_standardHalfBall_mem_nhds hψ hf (q := q) hq hh) hCn) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hxC⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  by_contra hlt
  have hlt' : ¬ x.1.1 0 ≤ 1 := hlt
  exact hxC ⟨x, ⟨hx, show (1 : ℝ) ≤ x.1.1 0 from (not_le.1 hlt').le⟩, rfl⟩

/-- **A box at the wall inside the half-ball, along the segment between the two strands.**  For
a chart `ψ` of the strip at a wall and a change of heights `f` there is `ε > 0` such that every
point of the thickened strip whose level is within `ε` of the wall, whose second coordinate is
within `ε` of the interval between the second coordinates of the two points `(0, 1)`, `(0, -1)`
of the wall, and whose height lies in `[f (-1), f 2]`, is the image of a point of the part
`x₀ ≤ 1` of the standard half-ball. -/
theorem exists_wallBox_subset_image (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - ((ψ 0).1 : ℝ)| ≤ ε →
      min (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1)) - ε ≤ p.1.2 →
      p.1.2 ≤ max (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1)) + ε →
      p.2 ∈ Icc (f (-1)) (f 2) →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 1}) := by
  set V : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 1}) with hV_def
  set g : ℝ → ℝ := fun u => (ψ (halfPlanePt 0 u)).2 with hg_def
  have hgc : Continuous g := continuous_snd.comp (hψ.1.continuous.comp
    (continuous_halfPlanePt.comp (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), u))))
  have hg1 : chartSecond ψ (0, 1) = g 1 := rfl
  have hg2 : chartSecond ψ (0, -1) = g (-1) := rfl
  set lo : ℝ := min (g 1) (g (-1)) with hlo
  set hi : ℝ := max (g 1) (g (-1)) with hhi
  have hlohi : lo ≤ hi := min_le_max
  -- the compact segment of the wall between the strands, at the heights `[f (-1), f 2]`
  set K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    (({(ψ 0).1} : Set (Icc (0 : ℝ) 1)) ×ˢ Icc lo hi) ×ˢ Icc (f (-1)) (f 2) with hK_def
  have hKc : IsCompact K := (isCompact_singleton.prod isCompact_Icc).prod isCompact_Icc
  have hKV : K ⊆ interior V := by
    rintro k ⟨⟨hk1, hk2⟩, hk3⟩
    rw [mem_interior_iff_mem_nhds]
    -- the second coordinate is a value of `g` on `[-1, 1]`, the height a value of `f` on `[-1, 2]`
    have hk2' : k.1.2 ∈ uIcc (g (-1)) (g 1) := by
      rw [mem_uIcc]
      rcases le_total (g (-1)) (g 1) with hle | hle
      · left
        rw [hlo, hhi, min_eq_right hle, max_eq_left hle] at hk2
        exact hk2
      · right
        rw [hlo, hhi, min_eq_left hle, max_eq_right hle] at hk2
        exact hk2
    obtain ⟨b, hb, hbk⟩ := intermediate_value_uIcc hgc.continuousOn hk2'
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hb
    obtain ⟨h, hh, hhk⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2)
      hf.1.continuous.continuousOn hk3
    have hb3 : |b| < 3 := by
      rw [abs_lt]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hh3 : |h| < 3 := by
      rw [abs_lt]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hk : k = Prod.map ψ f (halfPlanePt 0 b, h) := by
      refine Prod.ext (Prod.ext (Subtype.ext ?_) hbk.symm) hhk.symm
      have h1 : k.1.1 = (ψ 0).1 := hk1
      rw [h1]
      exact (fst_halfPlanePt_eq hψ b).symm
    rw [hk]
    exact image_standardHalfBall_inter_le_one_mem_nhds hψ hf hb3 hh3
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_thickening_subset_open isOpen_interior hKV
  refine ⟨δ / 2, half_pos hδ, fun p h1 h2 h3 h4 => interior_subset (hδV ?_)⟩
  rw [hg1, hg2] at h2 h3
  -- the point of the segment nearest to `p`
  set y : ℝ := max lo (min p.1.2 hi) with hy_def
  have hy : y ∈ Icc lo hi := ⟨le_max_left _ _, max_le hlohi (min_le_right _ _)⟩
  have hyp : |p.1.2 - y| ≤ δ / 2 := by
    rw [abs_le]
    constructor
    · have : y ≤ p.1.2 + δ / 2 := max_le (by linarith) (by linarith [min_le_left p.1.2 hi])
      linarith
    · have : min p.1.2 hi ≤ y := le_max_right _ _
      rcases min_cases p.1.2 hi with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm] at this
        linarith
      · rw [hm] at this
        linarith
  rw [Metric.mem_thickening_iff]
  refine ⟨(((ψ 0).1, y), p.2), ⟨⟨rfl, hy⟩, h4⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Subtype.dist_eq, Real.dist_eq,
    Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
  exact ⟨⟨by linarith, by linarith⟩, hδ⟩

end Skein.Bigon

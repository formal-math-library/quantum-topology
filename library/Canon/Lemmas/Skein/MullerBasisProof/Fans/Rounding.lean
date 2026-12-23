/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Chords

/-!
# Rounding the strands in the fans

The chords of the strands are rounded at their ends along the lifts of given crossing arcs.  The
rounded strands are a drawing without crossings, and each of them is an arc of its triangle from
a crossing arc to a crossing arc.

## Main statement

* `Surface.ClosurePattern.IsEndParam.exists_isFanDrawing`: the rounded strands.
-/

universe u t

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e} {m : ℕ}
  {γ : Fin m → ℝ → IdealRealization side₀} {e : Fin m × Bool ≃ P.End} {σ : P.End → ℝ}

/-- **Rounding the strands.**  Let crossing arcs `W s β` be given which lift, on their first
halves, to paths starting at the ends of the chords.  Then there are a drawing without crossings
`A` and a margin `ε` such that every strand `A s` joins the two ends of its chord and is an arc
of its triangle from the one crossing arc to the other. -/
theorem IsEndParam.exists_isFanDrawing (hσ : P.IsEndParam hsurj γ e σ)
    {W : P.StrandArc × Bool → ℝ → IdealRealization P.side}
    {Y : P.StrandArc × Bool → ℝ → Fin 3 → ℝ} (hW : ∀ q, (P.triangulation hsurj).IsCrossingArc (W q))
    (hY : ∀ q, (P.triangulation hsurj).IsWhiskerLift (Sum.inr q.1.1) (P.strandSide q)
      (P.strandParam σ q) (W q) (Y q)) :
    ∃ (A : P.StrandArc → ℝ → Fin 3 → ℝ) (ε : ℝ), P.IsFanDrawing A ∧
      (∀ s, (P.triangulation hsurj).IsFaceArc (Sum.inr s.1) (A s) (W (s, false)) (W (s, true))
        ε) ∧
      (∀ s, A s 0 = P.strandPt σ (s, false)) ∧ ∀ s, A s 1 = P.strandPt σ (s, true) := by
  obtain ⟨r, hr, hr₁, hr₂⟩ := hσ.exists_radius
  have key : ∀ q : P.StrandArc × Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      HalfArc.IsData (P.strandSide q) (P.strandPt σ q) (P.strandPt σ (q.1, !q.2)) (Y q) ε ∧
      ∀ u ∈ Icc (0 : ℝ) ε, dist (Y q u) (P.strandPt σ q) < r ∧
        dist (P.strandPt σ q + (Y q u (P.strandSide q + 2) /
            P.strandPt σ (q.1, !q.2) (P.strandSide q + 2)) •
          (P.strandPt σ (q.1, !q.2) - P.strandPt σ q)) (P.strandPt σ q) < r := by
    intro q
    have hQ : 0 < P.strandPt σ (q.1, !q.2) (P.strandSide q + 2) := by
      have h1 := hσ.strandPt_other_pos (q.1, !q.2)
      rwa [Bool.not_not] at h1
    exact HalfArc.exists_pos_forall_isData (hσ.strandPt_mem q) (hσ.strandPt_mem _)
      (sideAt_add_two _ _) hQ (hY q).contDiffOn (hY q).zero
      (fun x hx => ((hY q).lift x hx).1) (hY q).pos (hY q).deriv_pos hr
  choose δ hδ hall using key
  obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_forall_le δ hδ
  set ε := min ε₀ (1 / 4) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  have hεq : ∀ q, ε ≤ δ q := fun q => (min_le_left _ _).trans (hle q)
  have hk : ∀ s, HalfArc.IsData 2 (P.strandPt σ (s, false)) (P.strandPt σ (s, true))
      (Y (s, false)) ε := fun s => (hall (s, false) ε hε (hεq _)).1
  have hl : ∀ s, HalfArc.IsData (P.strandSide (s, true)) (P.strandPt σ (s, true))
      (P.strandPt σ (s, false)) (Y (s, true)) ε := fun s => (hall (s, true) ε hε (hεq _)).1
  set A : P.StrandArc → ℝ → Fin 3 → ℝ := fun s => HalfArc.fullArc 2 (P.strandSide (s, true))
    (P.strandPt σ (s, false)) (P.strandPt σ (s, true)) (Y (s, false)) (Y (s, true)) ε with hA
  have hA0 : ∀ s, A s 0 = P.strandPt σ (s, false) := fun s => HalfArc.fullArc_zero (hk s)
  have hA1 : ∀ s, A s 1 = P.strandPt σ (s, true) := fun s => HalfArc.fullArc_one (hk s) (hl s)
  have hnear0 : ∀ s, A s =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] Y (s, false) := fun s => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))]
      with x hx using HalfArc.fullArc_of_le_quarter (hk s) (le_of_lt hx)
  have hnear1 : ∀ s, A s =ᶠ[𝓝[Icc (0 : ℝ) 1] 1] fun x => Y (s, true) (1 - x) := fun s => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 1 - ε / 4 < (1 : ℝ)))]
      with x hx using HalfArc.fullArc_of_ge_quarter (hk s) (le_of_lt hx)
  have hflip : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hder : ∀ q, ∃ d, d ≠ 0 ∧ HasDerivWithinAt (Y q) d (Icc 0 1) 0 := by
    intro q
    have hd : DifferentiableWithinAt ℝ (Y q) (Icc 0 1) 0 :=
      ((hY q).contDiffOn 0 (left_mem_Icc.2 zero_le_one)).differentiableWithinAt (by simp)
    refine ⟨_, fun h0 => ?_, hd.hasDerivWithinAt⟩
    have h1 := hasDerivWithinAt_pi.1 hd.hasDerivWithinAt (P.strandSide q + 2)
    have h2 := h1.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.2 zero_le_one))
    have h3 := (hY q).deriv_pos
    rw [h2, h0] at h3
    exact lt_irrefl _ h3
  refine ⟨A, ε / 4, ⟨fun s x hx => ?_, fun s x hx => ?_,
    fun s x hx => HalfArc.fullArc_mem (hk s) (hl s) hx,
    fun s x hx => HalfArc.fullArc_pos (hk s) (hl s) hx, fun s => ?_, fun s => ?_, fun s => ?_,
    fun s s' hy hne => ?_⟩, fun s => ?_, hA0, hA1⟩
  · rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      exact ((hY (s, false)).contDiffOn 0 hx).congr_of_eventuallyEq (hnear0 s)
        ((hnear0 s).self_of_nhdsWithin hx)
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · subst h1
      have h2 : ContDiffWithinAt ℝ ∞ (Y (s, true)) (Icc 0 1) (1 - 1) := by
        rw [sub_self]
        exact (hY (s, true)).contDiffOn 0 (left_mem_Icc.2 zero_le_one)
      exact (h2.comp (1 : ℝ) (contDiffWithinAt_const.sub contDiffWithinAt_id)
        hflip).congr_of_eventuallyEq (hnear1 s) ((hnear1 s).self_of_nhdsWithin hx)
    exact (HalfArc.contDiffAt_fullArc (hk s) (hl s) ⟨h0, h1⟩).contDiffWithinAt
  · have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      obtain ⟨d, hd, hY'⟩ := hder (s, false)
      rw [(hnear0 s).derivWithin_eq ((hnear0 s).self_of_nhdsWithin hx),
        hY'.derivWithin (hu 0 hx)]
      exact hd
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · subst h1
      obtain ⟨d, hd, hY'⟩ := hder (s, true)
      have h2 : HasDerivWithinAt (fun x : ℝ => 1 - x) (-1) (Icc 0 1) 1 :=
        ((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt
      have h3 := HasDerivWithinAt.scomp (1 : ℝ) (by rw [sub_self]; exact hY') h2 hflip
      rw [(hnear1 s).derivWithin_eq ((hnear1 s).self_of_nhdsWithin hx)]
      have h4 : derivWithin (fun x => Y (s, true) (1 - x)) (Icc 0 1) 1 = (-1 : ℝ) • d :=
        h3.derivWithin (hu 1 hx)
      rw [h4]
      exact smul_ne_zero (by norm_num) hd
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds h0 h1)]
    exact HalfArc.deriv_fullArc_ne_zero (hk s) (hl s) ⟨h0, h1⟩
  · rw [hA0 s]
    exact sideAt_add_two (k := P.strandSide (s, false)) _
  · rw [hA1 s]
    have e2 : (if (s.1.2 : ℕ) < s.2.1 then 2 else 0 : Fin 3) = P.strandSide (s, true) + 2 := by
      simp only [strandSide, if_true]
      split_ifs <;> rfl
    rw [e2]
    exact sideAt_add_two _ _
  · refine HalfArc.injOn_fullArc (hk s) (hl s) fun u hu => ?_
    have h1 := ((hall (s, true) ε hε (hεq _)).2 u hu).1
    have h2 : r ≤ P.strandPt σ (s, true) (2 + 2) / 2 := hr₁ (s, true)
    have h3 := dist_le_pi_dist (Y (s, true) u) (P.strandPt σ (s, true)) (2 + 2)
    rw [Real.dist_eq] at h3
    have h4 := (abs_lt.1 (lt_of_le_of_lt h3 h1)).1
    linarith
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
    have hmem : ∀ s : P.StrandArc, ∀ x ∈ Icc (0 : ℝ) 1, A s x ∈ Metric.thickening r
        (segment ℝ (P.strandPt σ (s, false)) (P.strandPt σ (s, true))) := fun s x hx =>
      HalfArc.fullArc_mem_thickening (hk s) (hl s) hr
        (fun u hu => (hall (s, false) ε hε (hεq _)).2 u ⟨hu.1, by linarith [hu.2]⟩)
        (fun u hu => (hall (s, true) ε hε (hεq _)).2 u ⟨hu.1, by linarith [hu.2]⟩) hx
    have h2 := hmem s' x' hx'
    rw [hxx] at h2
    exact Set.disjoint_left.1 (hr₂ s s' hy hne) (hmem s x hx) h2
  · refine ⟨by linarith, by linarith, fun x hx => HalfArc.fullArc_mem (hk s) (hl s) hx,
      fun x hx => HalfArc.contDiffAt_fullArc (hk s) (hl s) hx,
      fun x hx => HalfArc.deriv_fullArc_ne_zero (hk s) (hl s) hx,
      fun x hx => HalfArc.fullArc_pos (hk s) (hl s) hx, hW _, hW _,
      fun x hx hmem => ?_, fun x hx hmem => ?_⟩
    · obtain ⟨hy, hlift⟩ := (hY (s, false)).lift x ⟨hx.1, by linarith [hx.2]⟩
      rw [← hlift]
      congr 1
      exact Subtype.ext (HalfArc.fullArc_of_le_quarter (hk s) hx.2)
    · obtain ⟨hy, hlift⟩ := (hY (s, true)).lift (1 - x)
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [← hlift]
      congr 1
      exact Subtype.ext (HalfArc.fullArc_of_ge_quarter (hk s) hx.1)

end Surface.ClosurePattern

/-
The collar normal form of stated tangles of the bigon: from straight ends to straight collars.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Skein.BigonCollarStd
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinIsotopy

/-!
# Straight ends give straight collars

A germ of a tangle of the strip `[0, 1] × ℝ` which is straight near the walls
(`Skein.Bigon.IsStraightEnded`) has thin bands whose arcs run, for the parameters within `1 / 8`
of each end, on the segment orthogonal to the boundary line through this end.  The rest of the
bands is compact and does not meet the boundary lines, so it stays at a positive distance of
them: over two collars of some width the bands are the translates of their ends
(`Skein.Bigon.IsStraightParam`).  With `Skein.Bigon.IsStraightParam.exists_isCollaredParam` this
gives the collar normal form of the stated tangles of the bigon, along a family of germs which
ends at a germ that is straight near the walls.

## Main results

* `Skein.Bigon.endDist`: the distance of a parameter to one of the two ends of `[0, 1]`.
* `Skein.Bigon.exists_isStraightParam`: a boundary tangle of the strip with straight ends is
  straight over two collars.
* `Skein.Bigon.IsStraightEnded.exists_isCollaredParam`: the thin bands of a germ which is straight
  near the walls are isotopic to a collared tangle.
* `Skein.Bigon.exists_isCollaredParam_of_isTangleGermFamily`: the collar normal form along a
  family of germs.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-- The distance of the parameter `t` of an arc to its end `t = 0` (for `b = false`) or `t = 1`
(for `b = true`). -/
def endDist (b : Bool) (t : ℝ) : ℝ :=
  bif b then 1 - t else t

/-- Applying `endDist b` twice gives back the parameter. -/
theorem endDist_endDist (b : Bool) (t : ℝ) : endDist b (endDist b t) = t := by
  cases b <;> simp [endDist]

/-- The distance of the parameter `endParam b` of an end to that end is zero. -/
theorem endDist_endParam (b : Bool) : endDist b (endParam b) = 0 := by
  cases b <;> simp [endDist, endParam]

/-- The distance `endDist b t` is zero exactly when `t` is the parameter `endParam b` of the end. -/
theorem endDist_eq_zero_iff {b : Bool} {t : ℝ} : endDist b t = 0 ↔ t = endParam b := by
  cases b
  · simp [endDist, endParam]
  · simp only [endDist, endParam, cond_true]
    constructor <;> intro h <;> linarith

/-- The function `endDist b` has derivative `-1` for `b = true` and `1` for `b = false`. -/
theorem hasDerivAt_endDist (b : Bool) (t : ℝ) :
    HasDerivAt (endDist b) (bif b then -1 else 1) t := by
  cases b
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).const_sub 1

/-- The function `endDist b` is continuous. -/
theorem continuous_endDist (b : Bool) : Continuous (endDist b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- For `r` in the interval `[0, 1 / 8]` the value `endDist b r` lies in `[0, 1]`. -/
theorem endDist_mem_Icc {b : Bool} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 8)) :
    endDist b r ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ⟨hr.1, hr.2.trans (by norm_num)⟩
  · exact ⟨by simp only [endDist, cond_true]; linarith [hr.2],
      by simp only [endDist, cond_true]; linarith [hr.1]⟩

section Straight

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **A boundary tangle of the strip with straight ends is straight near the boundary lines.**
If every arc of a parametrisation of a boundary tangle of the strip runs, for the parameters
within `1 / 8` of each of its two ends, on the segment orthogonal to the boundary line through
this end, with the speed `4 / 3` and with vertical segments across the band at the heights of
the end, then the parametrisation is straight over two collars of some width: the rest of the
bands is compact and does not meet the boundary lines. -/
theorem exists_isStraightParam
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hstr : ∀ (j : Fin m) (b : Bool) (t : ℝ), endDist b t ∈ Icc (0 : ℝ) (1 / 8) → ∀ s : ℝ,
      ((a j (t, s)).1.1 : ℝ) = ((a j (endParam b, 0)).1.1 : ℝ) +
          (1 - 2 * ((a j (endParam b, 0)).1.1 : ℝ)) * (4 * endDist b t / 3) ∧
        (a j (t, s)).1.2 = (a j (endParam b, 0)).1.2 ∧
        (a j (t, s)).2 = (a j (endParam b, s)).2) :
    ∃ δ : ℝ, IsStraightParam δ c a := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hξ : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  -- the ends lie over the boundary lines
  have hxb : ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = 0 ∨
      ((a j (endParam b, 0)).1.1 : ℝ) = 1 := fun j b =>
    (mem_boundary_strip_iff _).1 (h.2.1 j _ (endParam_mem b) 0 h0).1
  -- the rest of the bands: the closed components and the middle parts of the arcs
  let K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    bandSet c ∪ ⋃ j, a j '' (Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (-1 : ℝ) 1)
  have hmid : Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect := fun p hp =>
    ⟨⟨le_trans (by norm_num) hp.1.1, hp.1.2.trans (by norm_num)⟩, hp.2⟩
  have hK : IsCompact K := by
    refine IsCompact.union ?_ (isCompact_iUnion fun j => ?_)
    · rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => h.1.1.isCompact_band i
    · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((h.1.2.1 j).continuousOn.mono hmid)
  have hKint : ∀ p ∈ K, 0 < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 1 := by
    intro p hp
    have hnb : ¬ ((p.1.1 : ℝ) = 0 ∨ (p.1.1 : ℝ) = 1) := by
      rw [← mem_boundary_thickStrip_iff]
      rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
      · exact ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint
          _).1 (h.1.1.2.2.2.2 i s t ht)
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
        rw [h.1.2.2.2.2.1 j q (hmid hq)]
        rintro (h' | h')
        · have := hq.1.1
          rw [h'] at this
          norm_num at this
        · have := hq.1.2
          rw [h'] at this
          norm_num at this
    have h01 := p.1.1.2
    exact ⟨lt_of_le_of_ne h01.1 fun h' => hnb (Or.inl h'.symm),
      lt_of_le_of_ne h01.2 fun h' => hnb (Or.inr h')⟩
  obtain ⟨ε₀, hε₀, hK0⟩ := hK.exists_forall_le' hξ.continuousOn (a := 0) fun p hp => (hKint p hp).1
  obtain ⟨ε₁, hε₁, hK1⟩ := hK.exists_forall_le' (continuous_const.sub hξ).continuousOn
    (f := fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => 1 - (p.1.1 : ℝ)) (a := 0)
    fun p hp => sub_pos.2 (hKint p hp).2
  -- the width of the collars
  obtain ⟨δ, hδ, hδ8, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ < ε₀ ∧ δ < ε₁ := by
    refine ⟨min (1 / 8) (min (ε₀ / 2) (ε₁ / 2)), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  -- a point of the bands over a collar lies on an arc, close to one of its ends
  have hnear : ∀ p ∈ bandSystemSet c a, ((p.1.1 : ℝ) ≤ δ ∨ 1 - δ ≤ (p.1.1 : ℝ)) →
      ∃ (j : Fin m) (b : Bool) (t s : ℝ), s ∈ Icc (-1 : ℝ) 1 ∧
        endDist b t ∈ Ico (0 : ℝ) (1 / 8) ∧ a j (t, s) = p := by
    intro p hp hx
    have hpK : p ∉ K := by
      intro hpK
      have := hK0 p hpK
      have := hK1 p hpK
      rcases hx with hx | hx <;> linarith
    rcases hp with hp | hp
    · exact absurd (Or.inl hp) hpK
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      by_cases h18 : q.1 < 1 / 8
      · exact ⟨j, false, q.1, q.2, hq.2, ⟨hq.1.1, h18⟩, rfl⟩
      · by_cases h78 : 7 / 8 < q.1
        · refine ⟨j, true, q.1, q.2, hq.2, ⟨?_, ?_⟩, rfl⟩
          · simp only [endDist, cond_true]
            linarith [hq.1.2]
          · simp only [endDist, cond_true]
            linarith
        · exact (hpK (Or.inr (mem_iUnion.2
            ⟨j, q, ⟨⟨not_lt.1 h18, not_lt.1 h78⟩, hq.2⟩, rfl⟩))).elim
  -- the bands over a collar are the translates of the ends on the boundary line
  have hwall : ∀ w : Icc (0 : ℝ) 1, ((w : ℝ) = 0 ∨ (w : ℝ) = 1) →
      ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - w| ≤ δ →
      (p ∈ bandSystemSet c a ↔ ((w, p.1.2), p.2) ∈ bandSystemSet c a) := by
    intro w hw p hpw
    have hp01 := p.1.1.2
    have hx : (p.1.1 : ℝ) ≤ δ ∨ 1 - δ ≤ (p.1.1 : ℝ) := by
      rw [abs_le] at hpw
      rcases hw with hw | hw
      · exact Or.inl (by linarith [hpw.2])
      · exact Or.inr (by linarith [hpw.1])
    constructor
    · intro hp
      obtain ⟨j, b, t, s, hs, hr, rfl⟩ := hnear p hp hx
      have hr' : endDist b t ∈ Icc (0 : ℝ) (1 / 8) := ⟨hr.1, hr.2.le⟩
      have hr0 : endDist b (endParam b) ∈ Icc (0 : ℝ) (1 / 8) := by
        rw [endDist_endParam]
        exact ⟨le_rfl, by norm_num⟩
      obtain ⟨e1, e2, e3⟩ := hstr j b t hr' s
      obtain ⟨f1, f2, f3⟩ := hstr j b (endParam b) hr0 s
      rw [endDist_endParam, mul_zero, zero_div, mul_zero, add_zero] at f1
      -- the end lies on the line `x = w`
      have hxw : ((a j (endParam b, 0)).1.1 : ℝ) = w := by
        rw [e1] at hpw
        rw [abs_le] at hpw
        rcases hxb j b with hb | hb <;> rcases hw with hw | hw
        · rw [hb, hw]
        · rw [hb, hw] at hpw
          linarith [hpw.1, hr.2]
        · rw [hb, hw] at hpw
          linarith [hpw.2, hr.2]
        · rw [hb, hw]
      have e : (((w, (a j (t, s)).1.2), (a j (t, s)).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) =
          a j (endParam b, s) :=
        Prod.ext (Prod.ext (Subtype.ext (by rw [f1, hxw])) (by rw [e2, f2])) e3
      rw [e]
      exact Or.inr (mem_iUnion.2 ⟨j, _, endParam_mem_bandRect b hs, rfl⟩)
    · intro hp₀
      obtain ⟨e, s, hs, he'⟩ := h.exists_mem_endSegment hp₀
        ((mem_boundary_thickStrip_iff _).2 hw)
      have he : a e.1 (endParam e.2, s) = ((w, p.1.2), p.2) := he'
      have hxw : ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w := by
        rw [← (h.2.1 e.1 _ (endParam_mem e.2) s hs).2, he]
      have hy : (a e.1 (endParam e.2, 0)).1.2 = p.1.2 := by
        rw [← (h.2.1 e.1 _ (endParam_mem e.2) s hs).2, he]
      have hz : (a e.1 (endParam e.2, s)).2 = p.2 := by rw [he]
      -- the parameter of the point
      have hr : 3 * |(p.1.1 : ℝ) - w| / 4 ∈ Icc (0 : ℝ) (1 / 8) :=
        ⟨by positivity, by linarith [abs_nonneg ((p.1.1 : ℝ) - w)]⟩
      obtain ⟨e1, e2, e3⟩ := hstr e.1 e.2 (endDist e.2 (3 * |(p.1.1 : ℝ) - w| / 4))
        (by rw [endDist_endDist]; exact hr) s
      rw [endDist_endDist, hxw] at e1
      have hpe : a e.1 (endDist e.2 (3 * |(p.1.1 : ℝ) - w| / 4), s) = p := by
        refine Prod.ext (Prod.ext (Subtype.ext ?_) (by rw [e2, hy])) (by rw [e3, hz])
        rw [e1]
        rcases hw with hw | hw
        · rw [hw, sub_zero, abs_of_nonneg hp01.1]
          ring
        · rw [hw, abs_of_nonpos (by linarith [hp01.2])]
          ring
      rw [← hpe]
      exact Or.inr (mem_iUnion.2 ⟨e.1, _, ⟨endDist_mem_Icc hr, hs⟩, rfl⟩)
  refine ⟨δ, hδ, hδ8.trans (by norm_num), fun p hp => ?_, fun p hp => ?_,
    fun j p hp hcase => ?_⟩
  · exact hwall ⟨0, left_mem_Icc.2 zero_le_one⟩ (Or.inl rfl) p
      (by rw [Subtype.coe_mk, sub_zero, abs_of_nonneg p.1.1.2.1]; exact hp)
  · exact hwall ⟨1, right_mem_Icc.2 zero_le_one⟩ (Or.inr rfl) p
      (by rw [Subtype.coe_mk, abs_of_nonpos (by linarith [p.1.1.2.2])]; linarith)
  · -- the point lies on the arc `j` close to an end, and not on the end
    have hx : ((a j p).1.1 : ℝ) ≤ δ ∨ 1 - δ ≤ ((a j p).1.1 : ℝ) := by
      rcases hcase with hc | hc
      · exact Or.inl hc.2
      · exact Or.inr hc.1
    have hx01 : 0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1 := by
      rcases hcase with hc | hc
      · exact ⟨hc.1, by linarith [hc.2]⟩
      · exact ⟨by linarith [hc.1], hc.2⟩
    have hpK : a j p ∉ K := by
      intro hpK
      have := hK0 _ hpK
      have := hK1 _ hpK
      rcases hx with hx | hx <;> linarith
    obtain ⟨b, hr⟩ : ∃ b : Bool, endDist b p.1 ∈ Ico (0 : ℝ) (1 / 8) := by
      by_cases h18 : p.1 < 1 / 8
      · exact ⟨false, hp.1.1, h18⟩
      · by_cases h78 : 7 / 8 < p.1
        · refine ⟨true, ?_, ?_⟩
          · simp only [endDist, cond_true]
            linarith [hp.1.2]
          · simp only [endDist, cond_true]
            linarith
        · exact (hpK (Or.inr (mem_iUnion.2
            ⟨j, p, ⟨⟨not_lt.1 h18, not_lt.1 h78⟩, hp.2⟩, rfl⟩))).elim
    have hr0 : 0 < endDist b p.1 := by
      refine lt_of_le_of_ne hr.1 fun h' => ?_
      have ht : p.1 = endParam b := endDist_eq_zero_iff.1 h'.symm
      have hbd : ((a j p).1.1 : ℝ) = 0 ∨ ((a j p).1.1 : ℝ) = 1 := by
        have := (mem_boundary_strip_iff _).1 (h.2.1 j _ (endParam_mem b) p.2 hp.2).1
        rwa [← ht] at this
      rcases hbd with hbd | hbd
      · exact hx01.1.ne' hbd
      · exact hx01.2.ne hbd
    refine ⟨fun s _ => ?_, ?_, ?_⟩
    · obtain ⟨e1, e2, -⟩ := hstr j b p.1 ⟨hr.1, hr.2.le⟩ s
      obtain ⟨f1, f2, -⟩ := hstr j b p.1 ⟨hr.1, hr.2.le⟩ p.2
      exact Prod.ext (Subtype.ext (by rw [e1, f1])) (by rw [e2, f2])
    · intro s hs s' hs' hlt
      show (a j (p.1, s)).2 < (a j (p.1, s')).2
      rw [(hstr j b p.1 ⟨hr.1, hr.2.le⟩ s).2.2, (hstr j b p.1 ⟨hr.1, hr.2.le⟩ s').2.2]
      exact h.2.2.1 j _ (endParam_mem b) hs hs' hlt
    · refine ⟨(1 - 2 * ((a j (endParam b, 0)).1.1 : ℝ)) * (4 * (bif b then -1 else 1) / 3), ?_,
        ?_⟩
      · rcases hxb j b with hb | hb <;> rw [hb] <;> cases b <;> norm_num
      · have hd : HasDerivAt (fun t : ℝ => ((a j (endParam b, 0)).1.1 : ℝ) +
            (1 - 2 * ((a j (endParam b, 0)).1.1 : ℝ)) * (4 * endDist b t / 3))
            ((1 - 2 * ((a j (endParam b, 0)).1.1 : ℝ)) * (4 * (bif b then -1 else 1) / 3))
            p.1 :=
          ((((hasDerivAt_endDist b p.1).const_mul 4).div_const 3).const_mul _).const_add _
        refine hd.congr_of_eventuallyEq ?_
        have hopen : endDist b ⁻¹' Ioo (0 : ℝ) (1 / 8) ∈ 𝓝 p.1 :=
          (isOpen_Ioo.preimage (continuous_endDist b)).mem_nhds ⟨hr0, hr.2⟩
        filter_upwards [hopen] with t ht
        exact (hstr j b t ⟨ht.1.le, ht.2.le⟩ p.2).1

/-- The thin bands of a germ which is straight near the walls are straight near their ends, in
the sense of the hypothesis of `Skein.Bigon.exists_isStraightParam`. -/
theorem IsStraightEnded.thinBand_eq (hs : IsStraightEnded c a) (w : ℝ) (j : Fin m) (b : Bool)
    {t : ℝ} (ht : endDist b t ∈ Icc (0 : ℝ) (1 / 8)) (s : ℝ) :
    ((thinBand w a j (t, s)).1.1 : ℝ) = ((thinBand w a j (endParam b, 0)).1.1 : ℝ) +
        (1 - 2 * ((thinBand w a j (endParam b, 0)).1.1 : ℝ)) * (4 * endDist b t / 3) ∧
      (thinBand w a j (t, s)).1.2 = (thinBand w a j (endParam b, 0)).1.2 ∧
      (thinBand w a j (t, s)).2 = (thinBand w a j (endParam b, s)).2 := by
  simp only [thinBand_apply, mul_zero]
  cases b
  · exact (hs.2 j).2.1 t ht (w * s)
  · have ht' : t ∈ Icc (7 / 8 : ℝ) 1 := by
      have h1 := ht.1
      have h2 := ht.2
      simp only [endDist, cond_true] at h1 h2
      exact ⟨by linarith, by linarith⟩
    exact (hs.2 j).2.2 t ht' (w * s)

/-- **The thin bands of a germ which is straight near the walls are isotopic to a collared
tangle.** -/
theorem IsStraightEnded.exists_isCollaredParam (hs : IsStraightEnded c a) {w : ℝ}
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (thinBand w c) (thinBand w a))
    (σ : Fin m → Bool → ℤˣ) :
    ∃ (δ : ℝ) (nL nR : ℕ) (F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun i => F ∘ thinBand w c i) (fun j => F ∘ thinBand w a j)),
      (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) ∧
        IsCollaredParam δ nL nR (fun i => F ∘ thinBand w c i) (fun j => F ∘ thinBand w a j) := by
  obtain ⟨δ, hδ⟩ := exists_isStraightParam h fun j b t ht s => hs.thinBand_eq w j b ht s
  obtain ⟨nL, nR, F, h', hiso, hcol⟩ := hδ.exists_isCollaredParam h σ
  exact ⟨δ, nL, nR, F, h', hiso, hcol⟩

end Straight

/-- **The collar normal form along a family of germs.**  If a stated tangle of the bigon is
isotopic to the thin bands of a germ, and a family of germs joins this germ to one which is
straight near the walls, then the tangle is isotopic to a collared stated tangle. -/
theorem exists_isCollaredParam_of_isTangleGermFamily {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hF : KRel.IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A)
    (hs : IsStraightEnded (C 1) (A 1)) (σ : Fin m → Bool → ℤˣ)
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : ∀ w : ℝ, 0 < w → w ≤ 1 / 2 →
      ∃ h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (thinBand w (C 0)) (thinBand w (A 0)), T.IsotopicB (StatedTangle.ofParam h σ)) :
    ∃ (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (δ : ℝ)
      (nL nR n' m' : ℕ) (c : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ' : Fin m' → Bool → ℤˣ),
      T.IsotopicB T₁ ∧
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
        T₁.1 = (bandSystemSet c a, bandEnds a σ') ∧ IsCollaredParam δ nL nR c a := by
  obtain ⟨ε, hε, hpar⟩ := hF.exists_pos_forall_isTangleParam_thinBand
  have hw : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨h₀, hiso₀⟩ := hT _ hw (min_le_right _ _)
  have hiso₁ := hF.isotopicB_thinBand (fun u hu => hpar u hu _ hw (min_le_left _ _)) σ
  obtain ⟨δ, nL, nR, F, h', hiso₂, hcol⟩ := hs.exists_isCollaredParam
    (hpar 1 (right_mem_Icc.2 zero_le_one) _ hw (min_le_left _ _)) σ
  exact ⟨StatedTangle.ofParam h' σ, δ, nL, nR, n, m, _, _, σ,
    (hiso₀.trans hiso₁).trans hiso₂, h', rfl, hcol⟩

end Bigon

end Skein

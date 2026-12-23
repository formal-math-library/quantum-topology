/-
The centre lines of the cut of a skein triple.
-/
import Canon.Lemmas.Skein.FrameSign.FlipInput
import Canon.Lemmas.Skein.LinkingSign.CrossPieces

/-!
# The centre lines of the cut of a skein triple

The three links of a skein triple are read on one cut of the crossing
(`Skein.KauffmanSphere.IsCrossingCutM`): bands which miss the box of the crossing and two strips
joining the four faces of the box.  For an arbitrary cut these bands and strips may come back
into the image of the standard ball outside the box.  For the cut of a skein triple they do not,
the first link being the standard crossing in the whole ball: between the box and the ball the
chart sends a point to a centre line of the cut exactly when the point lies on a centre line of
the standard crossing (`Skein.IsSkeinTriple.exists_isCrossingCutM_coreSet`).  This is the
hypothesis under which the centre lines of the closed cuts are identified inside the ball
(`Skein.KauffmanSphere.IsCrossingCutM.apply_mem_closing_iff`).

## Main results

* `Skein.KauffmanSphere.iUnion_image_core_reverse`: reversing the second strip of a cut does not
  change the centre lines of the strips.
* `Skein.KauffmanSphere.IsCrossingCutM.apply_mem_cores_iff`: the centre lines of a cut between
  the box and the ball, for a cut which meets the image of the ball in the standard crossing.
* `Skein.IsSkeinTriple.exists_isCrossingCutM_coreSet`: the three links of a skein triple on one
  cut, with the centre lines of the cut between the box and the open cube of half-side `3`.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace KauffmanSphere

/-! ### Reversing the second strip -/

omit [TopologicalSpace M] in
/-- The centre lines of the strips of a cut with its second strip reversed are those of the
strips of the cut. -/
theorem iUnion_image_core_reverse (Λ : Fin 2 → ℝ × ℝ → M) (len : Fin 2 → ℝ) :
    (⋃ k, (fun x : ℝ => (![Λ 0, fun q => Λ 1 (len 1 - q.1, -q.2)] : Fin 2 → ℝ × ℝ → M) k
        (x, 0)) '' Icc 0 (len k)) = ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) := by
  have h1 : (fun x : ℝ => Λ 1 (len 1 - x, -0)) '' Icc 0 (len 1) =
      (fun x => Λ 1 (x, 0)) '' Icc 0 (len 1) := by
    ext x
    simp only [mem_image, mem_Icc, neg_zero]
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨len 1 - y, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨len 1 - y, ⟨by linarith, by linarith⟩, by simp⟩
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1]

/-! ### Flat strips along the axes -/

/-- A point of the flat cross in the standard ball outside the box lies on a flat strip along
an axis, at a distance between `5/2` and `3` from the origin. -/
theorem exists_eq_flatEnd_of_mem_flatCross {q : E3} (hq : q ∈ standardBall)
    (hbox : q ∉ crossBox) (hflat : q ∈ flatCross) :
    ∃ (d : Fin 4) (r t : ℝ), 5 / 2 < r ∧ r ≤ 3 ∧ |t| ≤ 1 ∧ q = flatEnd (axis d) r t := by
  obtain ⟨h2, h⟩ := hflat
  have hq0 := abs_le.1 (hq 0)
  have hq1 := abs_le.1 (hq 1)
  have h4 : ∀ {a : ℝ}, |a| ≤ 1 / 4 → |4 * a| ≤ 1 := fun ha => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rcases exists_lt_abs_of_notMem_crossBox hbox with hk | hk | hk
  · have h1 : |q 1| ≤ 1 / 4 := by
      rcases h with h | h
      · exact h
      · linarith
    rcases abs_cases (q 0) with ⟨e, _⟩ | ⟨e, _⟩
    · refine ⟨0, q 0, 4 * q 1, by linarith, hq0.2, h4 h1, ext3 ?_ ?_ ?_⟩ <;>
        simp [flatEnd, axis, h2]
    · refine ⟨2, -q 0, -(4 * q 1), by linarith, by linarith [hq0.1], by rw [abs_neg]; exact h4 h1,
        ext3 ?_ ?_ ?_⟩
      · simp [flatEnd, axis]
      · simp only [flatEnd, axis]
        simp
        ring
      · simp [flatEnd, h2]
  · have h0 : |q 0| ≤ 1 / 4 := by
      rcases h with h | h
      · linarith
      · exact h
    rcases abs_cases (q 1) with ⟨e, _⟩ | ⟨e, _⟩
    · refine ⟨1, q 1, -(4 * q 0), by linarith, hq1.2, by rw [abs_neg]; exact h4 h0,
        ext3 ?_ ?_ ?_⟩
      · simp only [flatEnd, axis]
        simp
        ring
      · simp [flatEnd, axis]
      · simp [flatEnd, h2]
    · refine ⟨3, -q 1, 4 * q 0, by linarith, by linarith [hq1.1], h4 h0, ext3 ?_ ?_ ?_⟩ <;>
        simp [flatEnd, axis, h2]
  · rw [h2, abs_zero] at hk
    norm_num at hk

/-- The centre point of a flat strip along an axis at a distance at least `1` from the origin
lies on a centre line of the standard crossing. -/
theorem flatEnd_axis_zero_mem_crossArcs (d : Fin 4) {r : ℝ} (hr : 1 ≤ r) :
    flatEnd (axis d) r 0 ∈ crossArcs := by
  have e : hill r = 0 := hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; exact hr)
  fin_cases d
  · exact Or.inl ⟨by simp [flatEnd, axis], by simp [flatEnd, axis, e]⟩
  · exact Or.inr ⟨by simp [flatEnd, axis], by simp [flatEnd, axis, e]⟩
  · exact Or.inl ⟨by simp [flatEnd, axis], by simp [flatEnd, axis, e, hill_neg]⟩
  · exact Or.inr ⟨by simp [flatEnd, axis], by simp [flatEnd, axis, e, hill_neg]⟩

/-- A point of a flat strip along an axis, away from the origin, which lies on a centre line of
the standard crossing is the centre point of the strip. -/
theorem eq_zero_of_flatEnd_mem_crossArcs (d : Fin 4) {r t : ℝ} (hr : 0 < r)
    (h : flatEnd (axis d) r t ∈ crossArcs) : t = 0 := by
  fin_cases d <;> rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [flatEnd, axis] at h <;> linarith

variable {φ : E3 → M} {m : ℕ} {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M}
  {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-- The four faces on which the strips of a cut begin and end are all the faces of the box. -/
theorem IsCrossingCutM.mem_range_or (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (d : Fin 4) : d ∈ range dS ∨ d ∈ range dE := by
  have hinj : Injective (Sum.elim dS dE) := by
    rintro (k | k) (k' | k') e
    · exact congrArg _ (hcut.start_injective e)
    · exact absurd e (hcut.start_ne_finish k k')
    · exact absurd e.symm (hcut.start_ne_finish k' k)
    · exact congrArg _ (hcut.finish_injective e)
  have hbij : Bijective (Sum.elim dS dE) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  obtain ⟨k | k, hk⟩ := hbij.2 d
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr ⟨k, hk⟩

/-- Every point of a flat strip along an axis, at a distance between `5/2` and `3` from the
origin, is seen through the chart a point of a strip of the cut, at the same distance from the
centre line. -/
theorem IsCrossingCutM.exists_apply_eq_flatEnd (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall) (d : Fin 4) {r t : ℝ} (hr : 5 / 2 ≤ r) (hr3 : r ≤ 3)
    (ht : |t| ≤ 1) :
    ∃ (k : Fin 2) (x t' : ℝ), 0 ≤ x ∧ x ≤ len k ∧ |t'| = |t| ∧
      Λ k (x, t') = φ (flatEnd (axis d) r t) := by
  rcases hcut.mem_range_or d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hl := hcut.lS_pos k
    have hx0 : 0 ≤ (r - 5 / 2) * lS k := mul_nonneg (by linarith) hl.le
    have hx1 : (r - 5 / 2) * lS k ≤ lS k / 2 := by nlinarith
    refine ⟨k, (r - 5 / 2) * lS k, t, hx0, hx1.trans (hcut.half_lS_le_len hinj k), rfl, ?_⟩
    rw [hcut.start k _ t (by rwa [abs_of_nonneg hx0]) ht]
    congr 2
    field_simp
    ring
  · have hl := hcut.lE_pos k
    have hx0 : 0 ≤ (r - 5 / 2) * lE k := mul_nonneg (by linarith) hl.le
    have hx1 : (r - 5 / 2) * lE k ≤ lE k / 2 := by nlinarith
    have hlen := hcut.half_lE_le_len hinj k
    refine ⟨k, len k - (r - 5 / 2) * lE k, -t, by linarith, by linarith, abs_neg t, ?_⟩
    rw [hcut.finish k _ (-t) (by rwa [abs_of_nonneg hx0]) (by rwa [abs_neg]), neg_neg]
    congr 2
    field_simp
    ring

/-! ### The centre lines of a cut between the box and the ball -/

/-- **The centre lines of a cut between the box and the ball.**  Let the bands `bZ` and the
strips of a cut meet the image of the standard ball in points of the standard crossing only.
Then a point of the standard ball outside the box is sent by the chart to a centre line of a
band `bZ` or of a strip of the cut exactly when it lies on a centre line of the standard
crossing. -/
theorem IsCrossingCutM.apply_mem_cores_iff (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall)
    (hball : (bandSet bZ ∪ ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∩ φ '' standardBall ⊆
      φ '' (crossingTangle ∩ standardBall))
    {q : E3} (hq : q ∈ standardBall) (hbox : q ∉ crossBox) :
    φ q ∈ coreSet bZ ∪ ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) ↔ q ∈ crossArcs := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the end points of the centre lines of the strips lie in the box
  have hendbox : ∀ d, flatEnd (axis d) (5 / 2) 0 ∈ crossBox := fun d k => by
    fin_cases d <;> fin_cases k <;> simp [flatEnd, axis] <;> norm_num
  have hstart : ∀ k, Λ k (0, 0) = φ (flatEnd (axis (dS k)) (5 / 2) 0) := fun k => by
    have h := hcut.start k 0 0 (by rw [abs_zero]; linarith [hcut.lS_pos k]) h0
    rwa [zero_div, add_zero] at h
  have hfinish : ∀ k, Λ k (len k, 0) = φ (flatEnd (axis (dE k)) (5 / 2) 0) := fun k => by
    have h := hcut.finish k 0 0 (by rw [abs_zero]; linarith [hcut.lE_pos k]) h0
    rwa [zero_div, add_zero, sub_zero, neg_zero] at h
  -- a point of the standard crossing in the ball outside the box lies on a strip of the cut
  have hstub : q ∈ crossingTangle →
      ∃ (k : Fin 2) (x t : ℝ), 0 ≤ x ∧ x ≤ len k ∧ |t| ≤ 1 ∧ Λ k (x, t) = φ q ∧
        (t = 0 → q ∈ crossArcs) := by
    intro hT
    obtain ⟨d, r, t, hr, hr3, ht, rfl⟩ := exists_eq_flatEnd_of_mem_flatCross hq hbox
      ((mem_crossingTangle_iff_of_notMem_crossBox hbox).1 hT)
    obtain ⟨k, x, t', hx0, hx, htt, hΛ⟩ := hcut.exists_apply_eq_flatEnd hinj d hr.le hr3 ht
    refine ⟨k, x, t', hx0, hx, htt.le.trans ht, hΛ, fun ht' => ?_⟩
    rw [ht', abs_zero] at htt
    rw [abs_eq_zero.1 htt.symm]
    exact flatEnd_axis_zero_mem_crossArcs d (by linarith)
  -- the bands away from the crossing and the strips between their ends, in the ball
  have houtside : φ q ∈ bandSet bZ ∪ ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1) →
      q ∈ crossingTangle := by
    intro hmem
    obtain ⟨p, ⟨hp, hpb⟩, hpq⟩ := hball ⟨hmem, q, hq, rfl⟩
    rwa [hinj hpb hq hpq] at hp
  constructor
  · rintro (⟨j, s, hjs⟩ | hΛ)
    · -- a centre line of a band away from the crossing does not come back into the ball
      exfalso
      obtain ⟨k, x, t, hx0, hx, ht, hΛ, -⟩ := hstub (houtside (Or.inl ⟨j, s, 0, h0, hjs⟩))
      exact hcut.ne_band k x t j s 0 hx0 hx ht h0 (hΛ.trans hjs.symm)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hΛ
      obtain ⟨y, hy, hyq⟩ := hk
      change Λ k (y, 0) = φ q at hyq
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · rw [hstart k] at hyq
        rw [← hinj (crossBox_subset_standardBall (hendbox _)) hq hyq] at hbox
        exact absurd (hendbox _) hbox
      rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · rw [hfinish k] at hyq
        rw [← hinj (crossBox_subset_standardBall (hendbox _)) hq hyq] at hbox
        exact absurd (hendbox _) hbox
      -- between its ends, a centre line of a strip comes into the ball only along an axis
      obtain ⟨k', x, t, hx0, hx, ht, hΛ', hcross⟩ := hstub (houtside
        (Or.inr (mem_iUnion.2 ⟨k, (y, 0), ⟨⟨hy0, hy1⟩, by simp⟩, hyq⟩)))
      exact hcross (hcut.inj k' k x y t 0 hx0 hx hy.1 hy.2 ht h0 (hΛ'.trans hyq.symm)).2.2
  · intro hc
    have hT : q ∈ crossingTangle := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1, abs_zero]; norm_num, h2⟩
      · exact Or.inr ⟨by rw [h1, abs_zero]; norm_num, h2⟩
    obtain ⟨d, r, t, hr, hr3, ht, rfl⟩ := exists_eq_flatEnd_of_mem_flatCross hq hbox
      ((mem_crossingTangle_iff_of_notMem_crossBox hbox).1 hT)
    obtain rfl := eq_zero_of_flatEnd_mem_crossArcs d (by linarith) hc
    obtain ⟨k, x, t', hx0, hx, htt, hΛ⟩ := hcut.exists_apply_eq_flatEnd hinj d hr.le hr3 ht
    rw [abs_zero] at htt
    rw [abs_eq_zero.1 htt] at hΛ
    exact Or.inr (mem_iUnion.2 ⟨k, x, ⟨hx0, hx⟩, hΛ⟩)

end KauffmanSphere

/-- **The three links of a skein triple on one cut, with the centre lines of the cut.**  For a
skein triple `(L₊, L₀, L∞)` there are an oriented coordinate ball `φ` and a decomposition of the
outside of its box into bands `bZ` which miss the box and two strips `Λ k` joining the faces of
the box, such that each of the three links is swept out by the bands `bZ`, the two strips
between their ends and its own picture in the box; moreover a point of the open cube of
half-side `3` outside the box is sent by `φ` to a centre line of a band `bZ` or of a strip
exactly when it lies on a centre line of the standard crossing. -/
theorem IsSkeinTriple.exists_isCrossingCutM_coreSet [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    ∃ (φ : E3 → M) (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (Λ : Fin 2 → ℝ × ℝ → M)
      (len lS lE : Fin 2 → ℝ) (dS dE : Fin 2 → Fin 4),
      IsOrientedBall o φ ∧ IsCrossingCutM I φ bZ Λ len lS lE dS dE ∧
      (Lp : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (crossingTangle ∩ crossBox) ∧
      (L0 : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (zeroSmoothing ∩ crossBox) ∧
      (Li : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (inftySmoothing ∩ crossBox) ∧
      ∀ q : E3, (∀ k, |q k| < 3) → q ∉ crossBox →
        (φ q ∈ coreSet bZ ∪ ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) ↔
          q ∈ crossArcs) := by
  obtain ⟨φ, hφ, hL0, hLi, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hb, hLp, hc₁, hc₂, he₁, he₂,
    hover, hunder, hinter, hside⟩ := h.exists_bands_same_side
  have hinj : InjOn φ standardBall := hφ.2.2
  obtain ⟨m, bZ, Λ, len, lS, lE, dS, dE, hcut, hset, -, -⟩ :=
    KauffmanSphere.exists_isCrossingCutM hb hφ.1.continuous hinj
      (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hφ p) hc₁ hc₂ he₁ he₂ hover
      hunder hinter fun _ => hside
  -- the bands, the strips and a picture in the box which is the flat cross outside the box
  have key : ∀ T : Set E3, (∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ flatCross)) →
      bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪ φ '' (T ∩ crossBox) =
        (bandSet b \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) := by
    intro T hTflat
    rw [← hset, ← sdiff_union_inter ((bandSet b \ φ '' crossBox) ∪ φ '' (T ∩ crossBox))
        (φ '' standardBall), refill_diff_image_standardBall,
      refill_inter_image_standardBall hinj hinter hTflat]
  -- in the ball the bands and the strips are the standard crossing
  have hball : (bandSet bZ ∪ ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∩ φ '' standardBall ⊆
      φ '' (crossingTangle ∩ standardBall) := by
    rw [← hset, ← hinter]
    exact fun x hx => ⟨hx.1.1, hx.2⟩
  refine ⟨φ, m, bZ, Λ, len, lS, lE, dS, dE, hφ, hcut, ?_, ?_, ?_, fun q hq hbox =>
    hcut.apply_mem_cores_iff hinj hball (fun k => (hq k).le) hbox⟩
  · rw [key crossingTangle fun _ => mem_crossingTangle_iff_of_notMem_crossBox, ← hinter,
      sdiff_union_inter, hLp]
  · rw [key zeroSmoothing fun _ => mem_zeroSmoothing_iff_of_notMem_crossBox, hL0, hLp]
  · rw [key inftySmoothing fun _ => mem_inftySmoothing_iff_of_notMem_crossBox, hLi, hLp]

end Skein

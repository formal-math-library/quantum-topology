/-
Two framings of one arc of a relative framed link differ by a power of `-A³`.
-/
import Canon.Lemmas.Skein.StripAngle
import Canon.Lemmas.Skein.Relative.ArcRead
import Canon.Lemmas.Skein.Relative.ArcTwist
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.FlatBall
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# Two framings of one arc

Let two relative framed links of a region of an oriented three-manifold differ in one rectangle
only, the two rectangles having the same centre line and the same collars at the two ends.  Then
their classes in the relative Kauffman bracket skein module differ by a power of `-A³`
(`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_arc_core_eq`): the second rectangle is the first
one with a number of full twists.

The proof: after a change of the lengthwise parameter the two rectangles agree for `σ ≤ 1/4` and
for `3/4 ≤ σ` (`Skein.ArcUnit.lengthMap`).  A long flat ball along the middle of the first
rectangle (`Skein.IsRelLinkParam.exists_flatBall`) contains a thin band about the middle of the
second one, since the centre lines agree.  Narrowing both rectangles changes no class; the
narrowed first rectangle runs through the ball as the flat strip, and the narrowed second
rectangle is the surgery on it (`Skein.ArcSurgery.surgerySet`) along a germ of a strip whose
centre line is the axis of the ball (`Skein.ArcUnit.readStrip`).  Such a strip is joined to a
strip turning about the axis by a whole number of turns
(`Skein.StripSurgery.exists_stripIsotopic_angleStrip`), which changes no class, and every turn
is a factor `-A³` (`Skein.ArcSurgery.mk_surgerySet_angleStrip`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.ArcUnit

open StripSurgery ArcSurgery KRel

/-! ### Thin bands about a piece of a centre line -/

/-- A continuous map of the parameter rectangle which sends a segment of the centre line into
an open set sends a thin band about the segment into it. -/
theorem exists_pos_forall_mem_of_core {X : Type*} [TopologicalSpace X] {g : ℝ × ℝ → X}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) {U : Set X} (hU : IsOpen U)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (hcore : ∀ σ ∈ Icc u v, g (σ, 0) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ σ ∈ Icc u v, ∀ s : ℝ, |s| ≤ ε → g (σ, s) ∈ U := by
  obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hg) U hU
  have hsub : Icc u v ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨σ, s⟩ ⟨hσ, hs⟩
    obtain rfl : s = 0 := hs
    have hmem : ((σ, 0) : ℝ × ℝ) ∈ g ⁻¹' U ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hcore σ hσ, ⟨hu.trans hσ.1, hσ.2.trans hv⟩, by norm_num, by norm_num⟩
    rw [hOeq] at hmem
    exact hmem.1
  obtain ⟨U₁, V₁, -, hV₁, hU₁, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV₁ 0 (h0V rfl)
  refine ⟨min (δ / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun σ hσ s hs => ?_⟩
  have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
  have hsδ : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hs.trans (min_le_left _ _)) (by linarith)
  have hmem : ((σ, s) : ℝ × ℝ) ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hUV ⟨hU₁ hσ, hball hsδ⟩, ⟨hu.trans hσ.1, hσ.2.trans hv⟩, abs_le.1 hs1⟩
  rw [← hOeq] at hmem
  exact hmem.1

/-! ### A width function for the middle of a rectangle -/

/-- A width function which is `1` for `σ ≤ 3/14` and for `11/14 ≤ σ`, and `r` on
`[1/4, 3/4]`. -/
def midTaper (r σ : ℝ) : ℝ :=
  1 - (1 - r) * (Real.smoothTransition (28 * σ - 6) * Real.smoothTransition (22 - 28 * σ))

/-- The width function is smooth. -/
theorem contDiff_midTaper (r : ℝ) : ContDiff ℝ ∞ (midTaper r) := by
  unfold midTaper
  exact contDiff_const.sub (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))))

/-- The width is `1` for `σ ≤ 3/14`. -/
theorem midTaper_of_le (r : ℝ) {σ : ℝ} (h : σ ≤ 3 / 14) : midTaper r σ = 1 := by
  rw [midTaper, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The width is `1` for `11/14 ≤ σ`. -/
theorem midTaper_of_ge (r : ℝ) {σ : ℝ} (h : 11 / 14 ≤ σ) : midTaper r σ = 1 := by
  rw [midTaper, Real.smoothTransition.zero_of_nonpos (x := 22 - 28 * σ) (by linarith)]
  ring

/-- The width is `r` on `[1/4, 3/4]`. -/
theorem midTaper_of_mem (r : ℝ) {σ : ℝ} (h : 1 / 4 ≤ σ) (h' : σ ≤ 3 / 4) : midTaper r σ = r := by
  rw [midTaper, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The width lies between `r` and `1`. -/
theorem midTaper_mem {r : ℝ} (hr : r ≤ 1) (σ : ℝ) : midTaper r σ ∈ Icc r 1 := by
  have h1 : 0 ≤ Real.smoothTransition (28 * σ - 6) * Real.smoothTransition (22 - 28 * σ) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h2 : Real.smoothTransition (28 * σ - 6) * Real.smoothTransition (22 - 28 * σ) ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hr)
  have h4 := mul_nonneg (sub_nonneg.2 hr) h1
  unfold midTaper
  constructor <;> linarith

/-! ### Two framings of one arc -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a a' : Fin m → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- Without loops the closed bands of a surgery are the old closed bands. -/
theorem bands_fin_zero (b : Fin n → ℝ × ℝ → W) (φ : EuclideanSpace ℝ (Fin 3) → W)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : bands b φ ℓ = b :=
  funext fun i => bands_castAdd (ℓ := ℓ) i

/-- **Two framings of one arc, collars of length `1/4`.**  The statement of
`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_arc_core_eq` for two rectangles which agree for
`σ ≤ 1/4` and for `3/4 ≤ σ`. -/
theorem exists_zpow_smul_mk_eq_of_quarter (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b a') (j₀ : Fin m)
    (hne : ∀ j, j ≠ j₀ → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j p = a j p)
    (hcore : ∀ σ ∈ Icc (0 : ℝ) 1, a' j₀ (σ, 0) = a j₀ (σ, 0))
    (hcol : ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ 1 / 4 ∨ 3 / 4 ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j₀ (σ, t) = a j₀ (σ, t)) :
    ∃ z : ℤ, Directed.RelSkeinModule.mk o N ξ R A (bandSet b ∪ arcSet a') =
      (((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  classical
  -- a long flat ball along the middle of the rectangle `a j₀`
  obtain ⟨ε, φ, hε, hε12, hφ, hφinj, hφN, hflat, hplane⟩ :=
    h.exists_flatBall o hE j₀ (t₀ := 1 / 2) (c := 1 / 7) (by norm_num) (by norm_num)
      (by norm_num)
  have hwin : ∀ t : ℝ, |t| ≤ 3 → (1 / 2 + 1 / 7 * t : ℝ) ∈ Icc (1 / 14 : ℝ) (13 / 14) :=
    fun t ht => ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  -- where the two rectangles agree, the second one is read by the ball as well
  have hA : ∀ t : ℝ, |t| ≤ 3 → 7 / 4 ≤ |t| → ∀ y : ℝ, |y| ≤ 3 →
      a' j₀ (1 / 2 + 1 / 7 * t, 4 * ε * y) = φ !₂[t, y, 0] := by
    intro t ht ht' y hy
    have hσ := hwin t ht
    have hq : (1 / 2 + 1 / 7 * t : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (1 / 2 + 1 / 7 * t : ℝ) := by
      rcases le_abs'.1 ht' with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hy' := abs_le.1 hy
    rw [hcol _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hq _
      ⟨by nlinarith [hy'.1], by nlinarith [hy'.2]⟩]
    exact (hflat t (abs_le.1 ht) y hy').symm
  have hcoreφ : ∀ t : ℝ, |t| ≤ 3 → a' j₀ (1 / 2 + 1 / 7 * t, 0) = φ !₂[t, 0, 0] := by
    intro t ht
    have hσ := hwin t ht
    rw [hcore _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩,
      hflat t (abs_le.1 ht) 0 ⟨by norm_num, by norm_num⟩, mul_zero]
  -- a thin band about the middle of the second rectangle lies in the range of the ball
  have hopen : IsOpen (range φ) := CoreTube.isOpen_range_of_preserves hφ.1 hφ.2.1
  obtain ⟨ε₂, hε₂, -, htube⟩ := exists_pos_forall_mem_of_core (h'.2.2.1 j₀).continuousOn hopen
    (u := 1 / 4) (v := 3 / 4) (by norm_num) (by norm_num) (fun σ hσ => by
      have h1 := hcoreφ (7 * (σ - 1 / 2)) (abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
      have h2 : (1 / 2 + 1 / 7 * (7 * (σ - 1 / 2)) : ℝ) = σ := by ring
      rw [h2] at h1
      exact ⟨_, h1.symm⟩)
  -- the widths
  set r : ℝ := min 1 (ε₂ / (2 * ε)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrε : 2 * (ε * r) ≤ ε₂ := by
    have h1 : r ≤ ε₂ / (2 * ε) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set w₀ : ℝ → ℝ := taperFun (1 / 14) ε with hw₀def
  have hw₀ : IsTaper ε w₀ := isTaper_taperFun hε (by linarith)
  have hw₀ε : ∀ σ ∈ Icc (1 / 14 : ℝ) (13 / 14), w₀ σ = ε := fun σ hσ =>
    taperFun_eq (by norm_num) hσ.1 (by linarith [hσ.2])
  set v' : ℝ → ℝ := fun σ => w₀ σ * midTaper r σ with hv'def
  have hv'c : ContDiff ℝ ∞ v' := hw₀.contDiff.mul (contDiff_midTaper r)
  set w : Fin m → ℝ → ℝ := fun j => if j = j₀ then w₀ else fun _ => 1 with hwdef
  set w' : Fin m → ℝ → ℝ := fun j => if j = j₀ then v' else fun _ => 1 with hw'def
  have hwj₀ : w j₀ = w₀ := if_pos rfl
  have hw'j₀ : w' j₀ = v' := if_pos rfl
  have hwj : ∀ j, j ≠ j₀ → w j = fun _ => 1 := fun j hj => if_neg hj
  have hw'j : ∀ j, j ≠ j₀ → w' j = fun _ => 1 := fun j hj => if_neg hj
  have hwc : ∀ j, ContDiff ℝ ∞ (w j) := fun j => by
    by_cases hj : j = j₀
    · rw [hj, hwj₀]
      exact hw₀.contDiff
    · rw [hwj j hj]
      exact contDiff_const
  have hw0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w j s := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hwj₀]
      exact hw₀.width_pos s hs
    · rw [hwj j hj]
      exact one_pos
  have hw1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w j s ≤ 1 := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hwj₀]
      exact hw₀.width_le_one s hs
    · rw [hwj j hj]
  have hwe : ∀ j, w j 0 = 1 ∧ w j 1 = 1 := fun j => by
    by_cases hj : j = j₀
    · rw [hj, hwj₀]
      exact ⟨hw₀.width_zero, hw₀.width_one⟩
    · rw [hwj j hj]
      exact ⟨rfl, rfl⟩
  have hw'c : ∀ j, ContDiff ℝ ∞ (w' j) := fun j => by
    by_cases hj : j = j₀
    · rw [hj, hw'j₀]
      exact hv'c
    · rw [hw'j j hj]
      exact contDiff_const
  have hv'0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < v' s := fun s hs =>
    mul_pos (hw₀.width_pos s hs) (lt_of_lt_of_le hr0 (midTaper_mem hr1 s).1)
  have hv'1 : ∀ s ∈ Icc (0 : ℝ) 1, v' s ≤ 1 := fun s hs =>
    mul_le_one₀ (hw₀.width_le_one s hs) (hr0.le.trans (midTaper_mem hr1 s).1)
      (midTaper_mem hr1 s).2
  have hw'0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w' j s := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hw'j₀]
      exact hv'0 s hs
    · rw [hw'j j hj]
      exact one_pos
  have hw'1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w' j s ≤ 1 := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hw'j₀]
      exact hv'1 s hs
    · rw [hw'j j hj]
  have hw'e : ∀ j, w' j 0 = 1 ∧ w' j 1 = 1 := fun j => by
    by_cases hj : j = j₀
    · rw [hj, hw'j₀]
      simp only [hv'def]
      rw [hw₀.width_zero, hw₀.width_one, midTaper_of_le r (by norm_num),
        midTaper_of_ge r (by norm_num)]
      exact ⟨one_mul 1, one_mul 1⟩
    · rw [hw'j j hj]
      exact ⟨rfl, rfl⟩
  -- the two narrowed links
  have hn' := h'.narrow one_pos le_rfl hw'c hw'0 hw'1 hw'e
  have hiso := h.relBandIsotopic_narrow one_pos le_rfl hwc hw0 hw1 hwe
  have hiso' := h'.relBandIsotopic_narrow one_pos le_rfl hw'c hw'0 hw'1 hw'e
  rw [thinBand_one] at hn' hiso hiso'
  -- the first narrowed rectangle runs through the ball as the flat strip
  have hwide : IsArcWide I o N ξ b (narrowArc w a) φ j₀ (1 / 2) (1 / 7) 1 :=
    isArcWide_narrowArc h j₀ (by norm_num) (by norm_num) (by norm_num) hε hε12 hφ hφN hflat
      hplane hwc hw0 hw1 hwe fun s hs => by
        rw [hwj₀]
        exact hw₀ε s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the second narrowed rectangle is read by the ball
  have hv'eq : ∀ t : ℝ, |t| ≤ 3 →
      v' (1 / 2 + 1 / 7 * t) = ε * midTaper r (1 / 2 + 1 / 7 * t) := fun t ht => by
    simp only [hv'def]
    rw [hw₀ε _ (hwin t ht)]
  have hread : IsRead I o φ (a' j₀) (1 / 2) (1 / 7) v' := by
    refine ⟨hφ.1, hφinj, hφ.2.1, h'.2.2.1 j₀, hv'c, by norm_num, by norm_num, by norm_num,
      fun t ht => ?_, fun t ht s hs => ?_, fun t ht2 ht s hs => ?_, hcoreφ, fun t ht => ?_⟩
    · obtain ⟨h1, h2⟩ := midTaper_mem hr1 (1 / 2 + 1 / 7 * t)
      rw [hv'eq t ht]
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      exact ⟨mul_pos hε (lt_of_lt_of_le hr0 h1), by linarith⟩
    · obtain ⟨h1, h2⟩ := midTaper_mem hr1 (1 / 2 + 1 / 7 * t)
      obtain ⟨hs1, hs2⟩ := abs_le.1 hs
      rw [hv'eq t ht]
      by_cases ht' : 7 / 4 ≤ |t|
      · have h3 := hA t ht ht' (midTaper r (1 / 2 + 1 / 7 * t) * s / 4) (abs_le.2
          ⟨by nlinarith, by nlinarith⟩)
        have h4 : 4 * ε * (midTaper r (1 / 2 + 1 / 7 * t) * s / 4) =
            ε * midTaper r (1 / 2 + 1 / 7 * t) * s := by ring
        rw [h4] at h3
        exact ⟨_, h3.symm⟩
      · obtain ⟨h5, h6⟩ := abs_lt.1 (not_le.1 ht')
        have hσ : (1 / 2 + 1 / 7 * t : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
          ⟨by linarith, by linarith⟩
        rw [midTaper_of_mem r hσ.1 hσ.2]
        refine htube _ hσ _ ?_
        rw [abs_mul, abs_of_pos (mul_pos hε hr0)]
        nlinarith [mul_pos hε hr0]
    · have hσ : (1 / 2 + 1 / 7 * t : ℝ) ≤ 3 / 14 ∨ 11 / 14 ≤ (1 / 2 + 1 / 7 * t : ℝ) := by
        rcases le_abs'.1 ht2 with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hmt : midTaper r (1 / 2 + 1 / 7 * t) = 1 := by
        rcases hσ with h1 | h1
        · exact midTaper_of_le r h1
        · exact midTaper_of_ge r h1
      obtain ⟨hs1, hs2⟩ := abs_le.1 hs
      have h3 := hA t ht (by linarith) (s / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [hv'eq t ht, hmt, mul_one]
      have h4 : 4 * ε * (s / 4) = ε * s := by ring
      rwa [h4] at h3
    · have hσ := hwin t ht
      exact h'.2.2.2.1 j₀ _ ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by norm_num, by norm_num⟩
  set S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := readStrip φ (a' j₀) (1 / 2) (1 / 7) v' with hS'def
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j => j.elim0 with hℓ
  -- the strip is a strip turning about the axis, up to a family of germs
  obtain ⟨θ, z, hθ, hθ0, hθ1, hsi⟩ := exists_stripIsotopic_angleStrip ℓ
    (hread.isStripOn_readStrip ℓ) fun t _ => hread.readStrip_axis t
  -- the surgery along the strip is the second narrowed link
  have hcongr : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      arcs (narrowArc w a) φ j₀ (1 / 2) (1 / 7) 1 S' j p = narrowArc w' a' j p := by
    rintro j ⟨σ, s⟩ hp
    have hs : |s| ≤ 1 := abs_le.2 hp.2
    by_cases hj : j = j₀
    · subst hj
      have hx : (σ - 1 / 2) / (1 / 7) = 7 * (σ - 1 / 2) := by ring
      by_cases hτ : |(σ - 1 / 2) / (1 / 7)| ≤ 9 / 4
      · rw [arcs_of_le hτ, one_mul, hS'def, hread.apply_readStrip hτ hs, narrowArc_apply,
          hw'j₀]
        have h2 : (1 / 2 + 1 / 7 * ((σ - 1 / 2) / (1 / 7)) : ℝ) = σ := by ring
        rw [h2]
      · rw [arcs_of_not (fun hh => hτ hh.2), narrowArc_apply, narrowArc_apply, hwj₀, hw'j₀]
        rw [hx] at hτ
        have hσ : σ ≤ 3 / 14 ∨ 11 / 14 ≤ σ := by
          rcases lt_abs.1 (not_le.1 hτ) with h1 | h1
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        have hmt : midTaper r σ = 1 := by
          rcases hσ with h1 | h1
          · exact midTaper_of_le r h1
          · exact midTaper_of_ge r h1
        have hq : σ ≤ 1 / 4 ∨ 3 / 4 ≤ σ := hσ.imp (fun h1 => by linarith) fun h1 => by linarith
        have hws : |w₀ σ * s| ≤ 1 := by
          rw [abs_mul, abs_of_pos (hw₀.width_pos σ hp.1)]
          exact (mul_le_of_le_one_right (hw₀.width_pos σ hp.1).le hs).trans
            (hw₀.width_le_one σ hp.1)
        simp only [hv'def]
        rw [hmt, mul_one]
        exact (hcol σ hp.1 hq _ (abs_le.1 hws)).symm
    · rw [arcs_of_not (fun hh => hj hh.1), narrowArc_apply, narrowArc_apply, hwj j hj, hw'j j hj,
        one_mul]
      exact (hne j hj _ hp).symm
  have hbands : bands b φ ℓ = b := bands_fin_zero b φ ℓ
  have h0 : IsRelLinkParam I N ξ (bands b φ ℓ)
      (arcs (narrowArc w a) φ j₀ (1 / 2) (1 / 7) 1 S') := by
    rw [hbands]
    exact isRelLinkParam_congr hn' hcongr
  have h1 := isRelLinkParam_surgery hwide (isStripOn_angleStrip hθ hθ0 hθ1 ℓ)
  have hset : surgerySet b (narrowArc w a) φ j₀ (1 / 2) (1 / 7) 1 S' ℓ =
      bandSet b ∪ arcSet (narrowArc w' a') := by
    unfold surgerySet
    rw [hbands, arcSet_congr hcongr]
  refine ⟨z, ?_⟩
  rw [Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A hiso', ← hset,
    mk_surgerySet_eq_of_isRelLinkParam hwide R A hsi h0 h1,
    mk_surgerySet_angleStrip hwide R A ℓ hθ hθ0 hθ1,
    ← Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A hiso]

end Skein.ArcUnit

namespace Skein

open ArcUnit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- **Two framings of one arc.**  Let `b`, `a` and `b`, `a'` parametrise two relative framed
links of a region of an oriented three-manifold which differ in the rectangle `j₀` only, and let
the rectangles `a' j₀` and `a j₀` have the same centre line and agree on the collars `σ ≤ δ`
and `1 - δ ≤ σ` of the two ends.  Then the class of the second link in the relative Kauffman
bracket skein module is a power of `-A³` times the class of the first: the second rectangle is
the first with a number of full twists. -/
theorem IsRelLinkParam.exists_zpow_smul_mk_eq_of_arc_core_eq (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {b : Fin n → ℝ × ℝ → W}
    {a a' : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b a')
    (j₀ : Fin m) (hne : ∀ j, j ≠ j₀ → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j p = a j p)
    (hcore : ∀ σ ∈ Icc (0 : ℝ) 1, a' j₀ (σ, 0) = a j₀ (σ, 0)) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j₀ (σ, t) = a j₀ (σ, t)) :
    ∃ z : ℤ, Directed.RelSkeinModule.mk o N ξ R A (bandSet b ∪ arcSet a') =
      (((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  -- a change of the lengthwise parameter brings the collars to `σ ≤ 1/4` and `3/4 ≤ σ`
  set η : ℝ := min δ (1 / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hη1 : 2 * η ≤ 1 := by
    have := min_le_right δ (1 / 2)
    linarith
  have hηδ : η ≤ δ := min_le_left _ _
  have key := exists_zpow_smul_mk_eq_of_quarter o hE R A (isRelLinkParam_lengthMap h hη0 hη1)
    (isRelLinkParam_lengthMap h' hη0 hη1) j₀
    (fun j hj p hp => hne j hj _ ⟨lengthMap_mem hη0 hη1 hp.1, hp.2⟩)
    (fun σ hσ => hcore _ (lengthMap_mem hη0 hη1 hσ)) fun σ hσ hq t ht =>
      hcol _ (lengthMap_mem hη0 hη1 hσ) (by
        rcases hq with h1 | h1
        · left
          rw [lengthMap_of_le h1]
          nlinarith [hσ.1]
        · right
          rw [lengthMap_of_ge h1]
          nlinarith [hσ.2]) t ht
  rwa [arcSet_lengthMap a' hη0 hη1, arcSet_lengthMap a hη0 hη1] at key

end Skein

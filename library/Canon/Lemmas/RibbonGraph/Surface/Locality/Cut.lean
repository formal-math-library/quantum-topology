/-
Heights at which the figure of a diagram consists of vertical segments, for the locality of
skein categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Reframe
import Canon.Lemmas.RibbonGraph.Surface.Slicing.LevelFigure
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Stack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cuts of diagrams

A height is a cut of a diagram when, near it, the figure consists of vertical segments and no
coupon. This only depends on the figure, it holds on a neighbourhood of the height, and it holds
at straight levels. Conversely a diagram with finitely many cuts has the same figure as a diagram
for which they are straight levels, so the slabs between cuts are figures of diagrams.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.IsCut`

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsStraightLevel.isCut`
* `RibbonGraphB.SurfaceDiagram.exists_isStraightLevel_of_isCut`
* `RibbonGraphB.SurfaceDiagram.exists_figure_eq_slabPart`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

/-- The height `t` is a cut of the diagram: near it the figure consists of the vertical segments
over the points of a boundary, and no coupon comes near it. -/
def IsCut (S : SurfaceDiagram U A B) (t : ℝ) : Prop :=
  ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, ∃ δ > (0 : ℝ),
    (∀ z, |z.1.2 - t| ≤ δ → (z ∈ S.figure.1 ↔ z ∈ (X.segments (Icc 0 1)).1)) ∧
      ∀ w ∈ S.figure.2, ∀ q, δ < |(w.1 q).2 - t|

variable {S : SurfaceDiagram U A B} {t : ℝ}

/-- Cuts only depend on the figure. -/
theorem IsCut.congr {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T : SurfaceDiagram U A' B'} (h : S.IsCut t) (e : T.figure = S.figure) : T.IsCut t := by
  obtain ⟨X, δ, hδ, h1, h2⟩ := h
  exact ⟨X, δ, hδ, fun z hz => e ▸ h1 z hz, e ▸ h2⟩

/-- The levels `0` and `1` are cuts. -/
theorem isCut_level (S : SurfaceDiagram U A B) (top : Bool) : S.IsCut (level top) := by
  obtain ⟨δ, hδ, hδ2, hcol, hpl⟩ := S.exists_end_collar
  refine ⟨if top then B else A, δ, hδ, hcol top, fun w hw q => ?_⟩
  obtain ⟨h1, h2⟩ := hpl w hw q
  cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true, sub_zero]
  · exact h1.trans_le (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith : δ < -((w.1 q).2 - 1)) (neg_le_abs _)

/-- The heights near a cut are cuts. -/
theorem IsCut.eventually (h : S.IsCut t) : ∀ᶠ t' in 𝓝 t, S.IsCut t' := by
  obtain ⟨X, δ, hδ, h1, h2⟩ := h
  filter_upwards [Metric.ball_mem_nhds t hδ] with t' ht'
  have ht : |t' - t| < δ := ht'
  have htri : ∀ x : ℝ, |x - t| ≤ |x - t'| + |t' - t| := fun x => abs_sub_le x t' t
  refine ⟨X, δ - |t' - t|, sub_pos.2 ht, fun z hz => h1 z ?_, fun w hw q => ?_⟩
  · linarith [htri z.1.2]
  · linarith [htri (w.1 q).2, h2 w hw q]

/-- A cut has a section. -/
theorem IsCut.exists_isSection (h : S.IsCut t) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, X.IsSection S.figure t := by
  obtain ⟨X, δ, hδ, h1, -⟩ := h
  refine ⟨X, ?_⟩
  ext z
  rw [mem_ofPred_eq, SurfaceBoundary.mem_segments_iff _ (singleton_subset_iff.2 ht),
    mem_singleton_iff]
  refine and_congr_left fun hz => ?_
  exact h1 z (by rw [hz, sub_self, abs_zero]; exact hδ.le)

/-- Near a cut the ribbons are vertical, over points of the section. -/
theorem IsCut.exists_vertical (h : S.IsCut t) :
    ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, ∃ δ > (0 : ℝ), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      |(S.strand r s).2 - t| ≤ δ → S.speed r s ≠ 0 ∧
        ∃ a ∈ X.pts, (S.strand r s).1 = a.1.proj ∧ ∃ y > (0 : ℝ),
          ((S.framing r s).1, (S.framing r s).2.1) = y • (a.1.snd : ℝ × ℝ) := by
  obtain ⟨X, δ, hδ, h1, -⟩ := h
  refine ⟨X, δ, hδ, fun r s hs hst => ?_⟩
  have hz : (S.strand r s, ((1 : ℝ) * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1,
      (1 : ℝ) • S.framing r s + (0 : ℝ) • spaceDeriv (S.strand r) s 1, S.colouring.ribbon r) ∈
      S.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨a, ha, t', -, x, hx, y, hy, w, e⟩ := (h1 _ hst).1 hz
  simp only [Prod.ext_iff, one_mul, one_smul, zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at e
  obtain ⟨⟨hp, -⟩, ⟨-, -, hv⟩, ⟨hf1, hf2, -⟩, -⟩ := e
  refine ⟨fun h0 => ?_, a, ha, hp, y, hy, Prod.ext hf1 hf2⟩
  rw [S.spaceDeriv_snd_snd r s, h0, mul_zero] at hv
  have : outward a.2.2 ≠ 0 := by cases a.2.2 <;> simp [outward]
  exact (mul_ne_zero hx.ne' this) hv.symm

/-- A cut is a regular level. -/
theorem IsCut.isRegularLevel (h : S.IsCut t) : S.IsRegularLevel t where
  avoid c q hq e := by
    obtain ⟨X, δ, hδ, -, h2⟩ := h
    have h3 := h2 _ (show _ ∈ S.figure.2 from ⟨c, rfl⟩) ⟨q, hq⟩
    simp only [domRestrict_apply, e, sub_self, abs_zero] at h3
    linarith
  speed_ne r s hs e := by
    obtain ⟨X, δ, hδ, h1⟩ := h.exists_vertical
    exact (h1 r s hs (by rw [e, sub_self, abs_zero]; exact hδ.le)).1

/-- A straight level is a cut. -/
theorem IsStraightLevel.isCut (h : S.IsStraightLevel t) (ht : t ∈ Icc (0 : ℝ) 1) :
    S.IsCut t := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact S.isCut_level false
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact S.isCut_level true
  obtain ⟨η, hη, h0, h1, hz, hw⟩ := h.exists_window ⟨ht0, ht1⟩
  refine ⟨S.levelBoundary h, η, hη, fun z hzt => ?_, fun w hw' q => ?_⟩
  · have hm : z.1.2 ∈ Icc (t - η) (t + η) :=
      ⟨by linarith [(abs_le.1 hzt).1], by linarith [(abs_le.1 hzt).2]⟩
    rw [hz z hm, SurfaceBoundary.mem_segments_iff _ (Icc_subset_Icc h0.le h1.le)]
    exact and_iff_left hm
  · by_contra hle
    obtain ⟨hl, hr⟩ := abs_le.1 (not_lt.1 hle)
    exact hw w hw' q ⟨by linarith, by linarith⟩

/-- A smooth function on the line that is one near the integers when `S` is periodic, near `0`
otherwise, and vanishes away from them. -/
theorem exists_smooth_bump_mod (per : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (per = true → Function.Periodic χ 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1) ∧
      ∀ x ∈ tsupport χ, ∃ n : ℤ, (per = false → n = 0) ∧ |x - n| < ε := by
  cases per
  · let g : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
    refine ⟨g, g.contDiff, fun h => absurd h (by simp), fun x => ⟨g.nonneg, g.le_one⟩,
      g.eventuallyEq_one, fun x hx => ⟨0, fun _ => rfl, ?_⟩⟩
    have := g.tsupport_eq.le hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    rw [Int.cast_zero, sub_zero]
    exact this.trans_lt (show ε / 2 < ε by linarith)
  · set ε' := min ε (1 / 4) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    set c := 1 - Real.cos (2 * Real.pi * ε') with hc
    have hcos : ∀ y ∈ Icc ε' (1 / 2), c ≤ 1 - Real.cos (2 * Real.pi * y) := fun y hy => by
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * ε') (y := 2 * Real.pi * y)
        (by positivity) (by nlinarith [Real.pi_pos, hy.2]) (by nlinarith [Real.pi_pos, hy.1])
      linarith
    have hc0 : 0 < c := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * ε') le_rfl
        (by nlinarith [Real.pi_pos, min_le_right ε (1 / 4)]) (by positivity)
      rw [Real.cos_zero] at this
      linarith
    set ρ : ℝ → ℝ := fun x => 2 - 4 * (1 - Real.cos (2 * Real.pi * x)) / c with hρ
    have hρd : ContDiff ℝ ∞ ρ := by fun_prop
    refine ⟨fun x => Real.smoothTransition (ρ x), Real.smoothTransition.contDiff.comp hρd,
      fun _ x => ?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ?_, fun x hx => ?_⟩
    · simp only [hρ]
      rw [mul_add, mul_one, Real.cos_add_two_pi]
    · have : ∀ᶠ x in 𝓝 (0 : ℝ), 1 < ρ x :=
        hρd.continuous.continuousAt.eventually (lt_mem_nhds (by simp [hρ]))
      exact this.mono fun x hx => Real.smoothTransition.one_of_one_le hx.le
    · refine ⟨round x, fun h => absurd h (by simp), lt_of_lt_of_le ?_ (min_le_left ε (1 / 4))⟩
      have hx' : 0 ≤ ρ x := closure_minimal (fun y hy => ?_)
        (isClosed_le continuous_const hρd.continuous) hx
      swap
      · by_contra hneg
        exact hy (Real.smoothTransition.zero_of_nonpos (not_le.1 hneg).le)
      by_contra hge
      have h1 := hcos |x - round x| ⟨not_lt.1 hge, abs_sub_round x⟩
      have h2 : Real.cos (2 * Real.pi * |x - round x|) = Real.cos (2 * Real.pi * x) := by
        rw [show 2 * Real.pi * |x - round x| = |2 * Real.pi * (x - round x)| by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)], Real.cos_abs,
          show 2 * Real.pi * (x - round x) = 2 * Real.pi * x - round x * (2 * Real.pi) by ring,
          Real.cos_sub_int_mul_two_pi]
      rw [h2] at h1
      have h3 : 4 * (1 - Real.cos (2 * Real.pi * x)) / c ≤ 2 := by
        simp only [hρ] at hx'
        linarith
      rw [div_le_iff₀ hc0] at h3
      linarith

/-- **Cuts become straight levels.** A diagram with finitely many cuts has the figure of a
diagram for which they are straight levels. -/
theorem exists_isStraightLevel_of_isCut [T2Space M] {L : Set ℝ} (hL : L.Finite)
    (hcut : ∀ t ∈ L, t ∈ Icc (0 : ℝ) 1 ∧ S.IsCut t) :
    ∃ S' : SurfaceDiagram U A B, S'.figure = S.figure ∧ ∀ t ∈ L, S'.IsStraightLevel t := by
  classical
  -- the crossings of the cuts other than the bottom and the top, one for each class mod one
  set Cr : Fin S.graph.ribbons → Set ℝ := fun r => {s | s ∈ Icc (0 : ℝ) 1 ∧
    (S.strand r s).2 ∈ L ∩ Ioo 0 1 ∧ (S.graph.annular r = true → s ≠ 1)} with hCr
  have hfin : ∀ r, (Cr r).Finite := fun r => by
    refine ((hL.inter_of_left (Ioo 0 1)).biUnion fun t ht =>
      (hcut t ht.1).2.isRegularLevel.finite_crossings r).subset ?_
    rintro s ⟨hs, ht, -⟩
    exact mem_biUnion ht ⟨hs, rfl⟩
  have hint : ∀ r, S.graph.annular r = false → ∀ s ∈ Cr r, s ∈ Ioo (0 : ℝ) 1 := by
    intro r hr s hs
    by_contra hni
    obtain ⟨e, rfl⟩ : ∃ e, s = level e := by
      rcases hs.1.1.eq_or_lt with h | h
      · exact ⟨false, h.symm⟩
      rcases hs.1.2.eq_or_lt with h' | h'
      · exact ⟨true, h'⟩
      exact absurd ⟨h, h'⟩ hni
    rcases free_or_leg hr e with ⟨top, a, -, hv⟩ | ⟨c, top, hleg⟩
    · exact level_notMem_openUnit top (by simpa [hv.1] using hs.2.1.2)
    · obtain ⟨q, hq, hsq⟩ := exists_height_leg hleg
      exact (hcut _ hs.2.1.1).2.isRegularLevel.avoid c q hq (congrArg Prod.snd hsq).symm
  -- the framing near a crossing
  have hnear : ∀ r, ∀ c ∈ Cr r, ∃ (ξ : ℝ × ℝ), ∃ ε > (0 : ℝ), ∀ s, |s - c| < ε →
      (S.strand r s).1 = (S.strand r c).1 ∧ ∃ y > (0 : ℝ), ((S.framing r s).1, (S.framing r s).2.1) = y • ξ := by
    intro r c hc
    obtain ⟨X, δ, hδ, hv⟩ := (hcut _ hc.2.1.1).2.exists_vertical
    obtain ⟨-, a, ha, hp, -⟩ := hv r c hc.1 (by rw [sub_self, abs_zero]; exact hδ.le)
    have hev : ∀ᶠ s in 𝓝 c, s ∈ S.domain r ∧
        |(S.strand r s).2 - (S.strand r c).2| < δ ∧ ∀ b ∈ X.pts, b ≠ a →
          (S.strand r s).1 ≠ b.1.proj := by
      refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · cases hr : S.graph.annular r
        · rw [S.domain_eq_Icc hr]
          exact Icc_mem_nhds (hint r hr c hc).1 (hint r hr c hc).2
        · rw [S.domain_eq_univ hr]
          exact univ_mem
      · exact (((S.strand_contMDiff r).2.continuous.sub continuous_const).abs.tendsto c).eventually
          (gt_mem_nhds (by simpa using hδ))
      · refine (X.finite.subset (fun b (hb : b ∈ X.pts ∧ b ≠ a) => hb.1)).eventually_all.2
          (fun b hb => ?_) |>.mono fun s h b hb hba => h b ⟨hb, hba⟩
        refine (S.strand_contMDiff r).1.continuous.continuousAt.eventually_ne ?_
        exact fun e => hb.2 (X.position_injective b hb.1 a ha (e.symm.trans hp))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨a.1.snd, ε, hε, fun s hs => ?_⟩
    obtain ⟨hsd, hst, hsb⟩ := hball (show dist s c < ε from hs)
    obtain ⟨n, hn, h1, h2, -⟩ := S.exists_shift_mem_Icc hsd
    obtain ⟨-, b, hb, hbp, y, hy, hfr⟩ := hv r _ hn (by rw [h1]; exact hst.le)
    obtain rfl : b = a := by
      by_contra hba
      exact hsb b hb hba (h1 ▸ hbp)
    rw [h1] at hbp
    rw [h2] at hfr
    exact ⟨hbp.trans hp.symm, y, hy, hfr⟩
  choose! ξ ε hε hyc using hnear
  have hξ : ∀ r, ∀ c ∈ Cr r, ξ r c ≠ 0 := by
    intro r c hc h0
    obtain ⟨X, δ, hδ, hv⟩ := (hcut _ hc.2.1.1).2.exists_vertical
    obtain ⟨-, a, ha, -, y, hy, hfr⟩ := hv r c hc.1 (by rw [sub_self, abs_zero]; exact hδ.le)
    obtain ⟨-, y', -, hfr'⟩ := hyc r c hc c (by rw [sub_self, abs_zero]; exact hε r c hc)
    rw [hfr, h0, smul_zero] at hfr'
    exact X.framing_ne_zero a ha ((smul_eq_zero.1 hfr').resolve_left hy.ne')
  -- radii that separate the crossings
  have hsep : ∀ r, ∀ c ∈ Cr r, ∃ η > (0 : ℝ),
      (η ≤ ε r c ∧ (S.graph.annular r = false → η ≤ c ∧ η ≤ 1 - c)) ∧ ∀ c' ∈ Cr r, c' ≠ c → ∀ n : ℤ,
      (S.graph.annular r = false → n = 0) → 2 * η ≤ |c' + n - c| := by
    intro r c hc
    have h1 : ∀ c' ∈ Cr r \ {c}, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ n : ℤ,
        (S.graph.annular r = false → n = 0) → 2 * η ≤ |c' + n - c| := by
      intro c' hc'
      obtain ⟨d, hd, hdn⟩ : ∃ d > (0 : ℝ), ∀ n : ℤ,
          (S.graph.annular r = false → n = 0) → d ≤ |c' + n - c| := by
        cases hr : S.graph.annular r
        · refine ⟨|c' - c|, abs_pos.2 (sub_ne_zero.2 hc'.2), fun n hn => ?_⟩
          rw [hn rfl, Int.cast_zero, add_zero]
        · have hb : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1.1, lt_of_le_of_ne hc.1.2 (hc.2.2 hr)⟩
          have hb' : c' ∈ Ico (0 : ℝ) 1 := ⟨hc'.1.1.1, lt_of_le_of_ne hc'.1.1.2 (hc'.1.2.2 hr)⟩
          refine ⟨min |c' - c| (1 - |c' - c|), lt_min (abs_pos.2 (sub_ne_zero.2 hc'.2)) ?_,
            fun n _ => ?_⟩
          · rw [sub_pos, abs_lt]
            constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]
          · rcases eq_or_ne n 0 with rfl | hn
            · simp
            · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
              have h2 := abs_sub_le (c' + (n : ℝ) - c) (c' - c) 0
              have h3 : |c' + (n : ℝ) - c - (c' - c)| = |(n : ℝ)| := by congr 1; ring
              have h4 := abs_add_le (c' + (n : ℝ) - c) (-(c' - c))
              rw [abs_neg, ← sub_eq_add_neg, h3] at h4
              exact (min_le_right _ _).trans (by linarith)
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hd))] with η hη n hn
      linarith [hdn n hn]
    have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), S.graph.annular r = false → η ≤ c ∧ η ≤ 1 - c := by
      cases hr : S.graph.annular r
      · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (hint r hr c hc).1),
          nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 (hint r hr c hc).2))]
          with η h h' _ using ⟨h, h'⟩
      · exact Eventually.of_forall fun η h => absurd h (by simp)
    obtain ⟨η, ⟨h2, h3⟩, hη⟩ := ((((hfin r).sdiff).eventually_all.2 h1).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds (hε r c hc))).and h4)).and
        self_mem_nhdsWithin |>.exists
    exact ⟨η, hη, h3, fun c' hc' hne => h2 c' ⟨hc', hne⟩⟩
  choose! η hη hηb hηsep using hsep
  have hηε : ∀ r, ∀ c ∈ Cr r, η r c ≤ ε r c := fun r c hc => (hηb r c hc).1
  choose! χ hχd hχper hχ01 hχ1 hχs using fun r c => fun (hc : c ∈ Cr r) =>
    exists_smooth_bump_mod (S.graph.annular r) (hη r c hc)
  set fh : Fin S.graph.ribbons → ℝ → ℝ × ℝ := fun r s => ((S.framing r s).1, (S.framing r s).2.1)
    with hfh
  set y : Fin S.graph.ribbons → ℝ → ℝ → ℝ := fun r c s =>
    (fh r s).1 * ((ξ r c).1 / ((ξ r c).1 ^ 2 + (ξ r c).2 ^ 2)) +
      (fh r s).2 * ((ξ r c).2 / ((ξ r c).1 ^ 2 + (ξ r c).2 ^ 2)) with hy
  have hshift : ∀ r c, ∀ hc : c ∈ Cr r, ∀ s, s - c ∈ tsupport (χ r c) → ∃ n : ℤ,
      |s + n - c| < η r c ∧ S.strand r (s + n) = S.strand r s ∧
        S.framing r (s + n) = S.framing r s ∧ (S.graph.annular r = false → n = 0) := by
    intro r c hc s hs
    obtain ⟨n, hn, hn'⟩ := hχs r c hc _ hs
    refine ⟨-n, by push_cast; rw [show s + -(n : ℝ) - c = s - c - n by ring]; exact hn', ?_⟩
    cases hr : S.graph.annular r
    · simp [hn hr]
    · obtain ⟨h1, h2, -⟩ := S.annular_add_int hr s (-n)
      exact ⟨h1, h2, fun h => absurd h (by simp)⟩
  have hyval : ∀ r c, c ∈ Cr r → ∀ s, s - c ∈ tsupport (χ r c) → (S.strand r s).1 = (S.strand r c).1 ∧
      0 < y r c s ∧ fh r s = y r c s • ξ r c := by
    intro r c hc s hs
    obtain ⟨n, hn, h1, h2, -⟩ := hshift r c hc s hs
    obtain ⟨hp, z, hz, hfr⟩ := hyc r c hc (s + n) (hn.trans_le (hηε r c hc))
    rw [h1] at hp
    rw [h2] at hfr
    have hne : (ξ r c).1 ^ 2 + (ξ r c).2 ^ 2 ≠ 0 := fun h0 => hξ r c hc (by
      obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 e1) (pow_eq_zero_iff two_ne_zero |>.1 e2))
    have e : y r c s = z := by
      have e1 : (S.framing r s).1 = z * (ξ r c).1 := congrArg Prod.fst hfr
      have e2 : (S.framing r s).2.1 = z * (ξ r c).2 := congrArg Prod.snd hfr
      simp only [hy, hfh, e1, e2]
      field_simp
    exact ⟨hp, e ▸ hz, e ▸ hfr⟩
  have hone : ∀ r c, c ∈ Cr r → ∀ c' ∈ Cr r, c' ≠ c → ∀ s, s - c ∈ tsupport (χ r c) →
      χ r c' (s - c') = 0 := by
    intro r c hc c' hc' hne s hs
    by_contra h
    obtain ⟨n, hn, -, -, hn0⟩ := hshift r c hc s hs
    obtain ⟨m, hm, -, -, hm0⟩ := hshift r c' hc' s (subset_tsupport _ h)
    rcases le_total (η r c') (η r c) with hle | hle
    · have h2 := hηsep r c hc c' hc' hne (n - m) (fun hr => by simp [hn0 hr, hm0 hr])
      have h3 := abs_sub_le (c' + ((n - m : ℤ) : ℝ) - c) (s + n - c) 0
      push_cast at h2 h3
      rw [sub_zero, sub_zero, show c' + ((n : ℝ) - m) - c - (s + n - c) = -(s + m - c') by ring,
        abs_neg] at h3
      linarith
    · have h2 := hηsep r c' hc' c hc hne.symm (m - n) (fun hr => by simp [hn0 hr, hm0 hr])
      have h3 := abs_sub_le (c + ((m - n : ℤ) : ℝ) - c') (s + m - c') 0
      push_cast at h2 h3
      rw [sub_zero, sub_zero, show c + ((m : ℝ) - n) - c' - (s + m - c') = -(s + n - c) by ring,
        abs_neg] at h3
      linarith
  -- the divisor of the framing
  set d : Fin S.graph.ribbons → ℝ → ℝ := fun r s =>
    1 + ∑ c ∈ (hfin r).toFinset, χ r c (s - c) * (y r c s - 1) with hd
  have hval : ∀ r c, c ∈ Cr r → ∀ s, s - c ∈ tsupport (χ r c) →
      d r s = 1 + χ r c (s - c) * (y r c s - 1) := by
    intro r c hc s hs
    simp only [hd, add_right_inj]
    refine Finset.sum_eq_single c (fun c' hc' hne => ?_)
      (fun h => absurd ((hfin r).mem_toFinset.2 hc) h)
    rw [hone r c hc c' ((hfin r).mem_toFinset.1 hc') hne s hs, zero_mul]
  have hpos : ∀ r s, 0 < d r s := by
    intro r s
    by_cases h : ∃ c ∈ Cr r, χ r c (s - c) ≠ 0
    · obtain ⟨c, hc, hne⟩ := h
      have hs : s - c ∈ tsupport (χ r c) := subset_tsupport _ hne
      rw [hval r c hc s hs]
      obtain ⟨h1, h2⟩ := hχ01 r c hc (s - c)
      have h3 := (hyval r c hc s hs).2.1
      rcases h2.eq_or_lt with e | e
      · rw [e]; linarith
      · nlinarith [mul_nonneg h1 h3.le]
    · push Not at h
      simp only [hd]
      rw [Finset.sum_eq_zero fun c hc => by rw [h c ((hfin r).mem_toFinset.1 hc), zero_mul]]
      norm_num
  have hdsm : ∀ r, ContDiff ℝ ∞ (d r) := by
    intro r
    refine contDiff_const.add (ContDiff.sum fun c hc => contDiff_iff_contDiffAt.2 fun s => ?_)
    rw [Finite.mem_toFinset] at hc
    by_cases hs : s - c ∈ tsupport (χ r c)
    · obtain ⟨n, hn, h1, h2, hn0⟩ := hshift r c hc s hs
      refine (((hχd r c hc).comp (contDiff_id.sub contDiff_const)).contDiffAt).mul ?_
      refine ContDiffAt.sub ?_ contDiffAt_const
      have hev : ∀ᶠ z in 𝓝 s, |z + n - c| < η r c :=
        ((continuous_add_const (n : ℝ)).sub continuous_const).abs.continuousAt.eventually
          (gt_mem_nhds hn)
      have hcon : ∀ᶠ z in 𝓝 s, (S.strand r z).1 = (S.strand r s).1 := by
        filter_upwards [hev] with z hz
        obtain ⟨hp, -⟩ := hyc r c hc (z + n) (hz.trans_le (hηε r c hc))
        rw [(hyval r c hc s hs).1, ← hp]
        cases hr : S.graph.annular r
        · simp [hn0 hr]
        · rw [(S.annular_add_int hr z n).1]
      have hsm := (contMDiffAt_totalSpace.1 ((S.framing_contMDiff r).1 s)).2
      have hfhd : ContDiffAt ℝ ∞ (fh r) s := by
        refine (contMDiffAt_iff_contDiffAt.1 (hsm.congr_of_eventuallyEq ?_))
        filter_upwards [hcon] with z hz
        show fh r z = _
        rw [TangentBundle.trivializationAt_apply]
        dsimp only
        rw [hz]
        exact (tangentCoordChange_self (mem_extChartAt_source _)).symm
      exact ((contDiffAt_fst.comp s hfhd).mul contDiffAt_const).add
        ((contDiffAt_snd.comp s hfhd).mul contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage
        (continuous_id.sub continuous_const)).mem_nhds hs] with z hz
      show χ r c (z - c) * _ = 0
      rw [image_eq_zero_of_notMem_tsupport (show z - c ∉ tsupport (χ r c) from hz), zero_mul]
  have hfree : ∀ r e, S.graph.annular r = false → S.graph.IsFree (r, e) →
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] level e, d r s = 1 := by
    intro r e hr hfe
    obtain ⟨top, a, -, -, -, hv⟩ := S.free_end (r, e) hfe
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have : ∀ c ∈ Cr r, ∀ᶠ s in 𝓝 (level e), χ r c (s - c) = 0 := by
      intro c hc
      have hs : level e - c ∉ tsupport (χ r c) := fun h => by
        obtain ⟨n, hn, hst, -, hn0⟩ := hshift r c hc _ h
        rw [hn0 hr, Int.cast_zero, add_zero] at hn
        obtain ⟨h1, h2⟩ := (hηb r c hc).2 hr
        cases e <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hn <;>
          rw [abs_lt] at hn <;> linarith [hn.1, hn.2]
      filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage
        (continuous_id.sub continuous_const)).mem_nhds hs] with s hs'
      exact image_eq_zero_of_notMem_tsupport hs'
    filter_upwards [(hfin r).eventually_all.2 this] with s hs
    simp only [hd]
    rw [Finset.sum_eq_zero fun c hc => by rw [hs c ((hfin r).mem_toFinset.1 hc), zero_mul],
      add_zero]
  refine ⟨{
    graph := S.graph
    colouring := S.colouring
    strand := S.strand
    framing := fun r s => (d r s)⁻¹ • S.framing r s
    plaque := S.plaque
    boundary_covered := S.boundary_covered
    plaque_upward := S.plaque_upward
    strand_contMDiff := S.strand_contMDiff
    framing_contMDiff := ?_
    plaque_contMDiff := S.plaque_contMDiff
    framing_independent := ?_
    plaque_immersion := S.plaque_immersion
    annular_periodic := ?_
    strand_injective := S.strand_injective
    plaque_injective := S.plaque_injective
    strand_plaque := S.strand_plaque
    legs_attached := ?_
    strand_mem := S.strand_mem
    plaque_mem := S.plaque_mem
    free_end := ?_ }, ?_, ?_⟩
  · intro r
    have hi : ContDiff ℝ ∞ fun s => (d r s)⁻¹ := (hdsm r).inv fun s => (hpos r s).ne'
    exact ⟨contMDiff_smul_tangent hi (S.framing_contMDiff r).1, hi.mul (S.framing_contMDiff r).2⟩
  · intro r s hs
    have h := LinearIndependent.pair_iff.1 (S.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    rw [smul_smul] at e
    exact ⟨(h _ _ e).1, (mul_eq_zero.1 (h _ _ e).2).resolve_right (inv_pos.2 (hpos r s)).ne'⟩
  · intro r hr
    refine ⟨(S.annular_periodic r hr).1, fun s => ?_⟩
    have hd1 : d r (s + 1) = d r s := by
      simp only [hd, add_right_inj]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [show s + 1 - c = s - c + 1 by ring, hχper r c ((hfin r).mem_toFinset.1 hc) hr]
      simp only [hy, hfh, (S.annular_periodic r hr).2 s]
    show (d r (s + 1))⁻¹ • S.framing r (s + 1) = _
    rw [hd1, (S.annular_periodic r hr).2 s]
  · intro c top
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp fun b x h => ⟨h.1, h.2.1, ?_⟩⟩
    rw [det3_smul_right]
    exact mul_pos (inv_pos.2 (hpos _ _)) h.2.2
  · intro b hb
    obtain ⟨top, a, ha, hcol, hdir, h1, h2, h3⟩ := S.free_end b hb
    have hev := hfree b.1 b.2 hb.1 hb
    have h0 := hev.self_of_nhdsWithin (level_mem_Icc b.2)
    refine ⟨top, a, ha, hcol, hdir, h1, by dsimp only; rw [h0, inv_one, one_smul]; exact h2, ?_⟩
    filter_upwards [h3, hev] with s hs hs'
    exact ⟨hs.1, by rw [hs', h0, inv_one, one_smul, one_smul]; exact hs.2⟩
  · refine Prod.ext (Set.ext fun z => ?_) rfl
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b * (d r s)⁻¹, mul_pos hb (inv_pos.2 (hpos r s)), c, ?_⟩
      dsimp only
      rw [smul_smul]
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b * d r s, mul_pos hb (hpos r s), c, ?_⟩
      dsimp only
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos r s).ne', mul_one]
  · intro t ht
    rcases (hcut t ht).1.1.eq_or_lt with rfl | ht0
    · exact isStraightLevel_level _ false
    rcases (hcut t ht).1.2.eq_or_lt with rfl | ht1
    · exact isStraightLevel_level _ true
    refine ⟨⟨(hcut t ht).2.isRegularLevel.avoid, (hcut t ht).2.isRegularLevel.speed_ne⟩, ?_⟩
    intro r s hs hst
    have hst' : (S.strand r s).2 = t := hst
    obtain ⟨c, hc, n, hcn, hn0⟩ : ∃ c ∈ Cr r, ∃ n : ℤ, s - c = n ∧
        (S.graph.annular r = false → n = 0) := by
      by_cases h : S.graph.annular r = true ∧ s = 1
      · obtain ⟨hr, rfl⟩ := h
        have h01 : S.strand r 1 = S.strand r 0 := by
          have := (S.annular_periodic r hr).1 0
          rwa [zero_add] at this
        exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨by rw [← h01, hst']; exact ht,
          by rw [← h01, hst']; exact ⟨ht0, ht1⟩⟩, fun _ => zero_ne_one⟩, 1, by simp,
          fun h => absurd hr (by simp [h])⟩
      · exact ⟨s, ⟨hs, ⟨hst' ▸ ht, hst' ▸ ⟨ht0, ht1⟩⟩, fun hr e => h ⟨hr, e⟩⟩, 0, by simp,
          fun _ => rfl⟩
    have hev : ∀ᶠ z in 𝓝 s, χ r c (z - c) = 1 := by
      have hper : ∀ z, χ r c (z - c) = χ r c (z - s) := fun z => by
        rw [show z - c = z - s + n by linarith]
        cases hr : S.graph.annular r
        · simp [hn0 hr]
        · have := (show Function.Periodic (χ r c) 1 from hχper r c hc hr).int_mul n (z - s)
          rwa [mul_one] at this
      simp only [hper]
      have := (hχ1 r c hc)
      exact ((continuous_id.sub continuous_const).tendsto' s 0 (by simp)).eventually this
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hin : ∀ z, χ r c (z - c) = 1 → z - c ∈ tsupport (χ r c) := fun z hz =>
      subset_tsupport _ (by simp [hz])
    have key : ∀ z, χ r c (z - c) = 1 → (S.strand r z).1 = (S.strand r c).1 ∧
        (d r z)⁻¹ • fh r z = ξ r c := by
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hyval r c hc z (hin z hz)
      refine ⟨h1, ?_⟩
      rw [hval r c hc z (hin z hz), hz, h3, one_mul, add_sub_cancel, smul_smul,
        inv_mul_cancel₀ h2.ne', one_smul]
    filter_upwards [hev] with z hz
    obtain ⟨hz1, hz2⟩ := key z hz
    obtain ⟨hs1, hs2⟩ := key s hev.self_of_nhds
    exact ⟨hz1.trans hs1.symm, (congrArg Prod.fst (hz2.trans hs2.symm) :),
      (congrArg Prod.snd (hz2.trans hs2.symm) :)⟩

/-- **Pieces between cuts.** Over every open subset that contains the part of a diagram between
two cuts there is, between any two sections, a diagram with the figure of the slab. -/
theorem exists_figure_eq_slabPart [T2Space M] {a b : ℝ} (ha : S.IsCut a) (hb : S.IsCut b)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) {W : Opens M}
    (hW : ∀ x ∈ S.support, x.2 ∈ Icc a b → x.1 ∈ W) {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
    (hX : X.IsSection S.figure a) (hY : Y.IsSection S.figure b) :
    ∃ T : SurfaceDiagram W X Y, T.figure = S.figure.slabPart a b := by
  obtain ⟨S', hfig, hst⟩ := exists_isStraightLevel_of_isCut (S := S) (L := {a, b})
    (toFinite _) (by
      rintro t (rfl | rfl)
      · exact ⟨⟨ha0, hab.le.trans hb1⟩, ha⟩
      · exact ⟨⟨ha0.trans hab.le, hb1⟩, hb⟩)
  have h : S'.IsSlab a b := ⟨hst a (Or.inl rfl), hst b (Or.inr rfl), ha0, hb1, hab⟩
  have hsupp : S'.support = S.support := by rw [support_eq_figure, support_eq_figure, hfig]
  have hmem : ∀ {t : ℝ} (hs : S'.IsStraightLevel t), t ∈ Icc a b →
      ∀ p ∈ (S'.levelBoundary hs).pts, p.1.proj ∈ W := by
    rintro t hs ht _ ⟨r, s, hs', hst, rfl⟩
    exact hW _ (hsupp ▸ Or.inl (mem_iUnion.2 ⟨r, s, hs', rfl⟩)) (hst ▸ ht)
  obtain ⟨T, hT⟩ := h.exists_diagram (W := W) (fun x hx => hW x (hsupp ▸ hx))
    ((S'.levelBoundary h.bottom).restrict W (hmem _ ⟨le_rfl, hab.le⟩))
    ((S'.levelBoundary h.top).restrict W (hmem _ ⟨hab.le, le_rfl⟩)) rfl rfl
  have hT' : T.figure = S.figure.slabPart a b := by
    rw [hT, hfig]
  obtain ⟨h1, h2⟩ := T.isSection_of_figure_eq_slabPart hab hT'
  obtain ⟨T', e⟩ := T.exists_reframe (h1.cylinder_eq hX) (h2.cylinder_eq hY)
  exact ⟨T', e.trans hT'⟩

end SurfaceDiagram

end RibbonGraphB

end

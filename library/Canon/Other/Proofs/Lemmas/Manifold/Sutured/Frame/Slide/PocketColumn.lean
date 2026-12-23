import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Rays

/-!
# The pocket of a line in a column

The lines of a column are the open pieces of the points at one height in one gap on the segments
at `t = 5/2` of one core. If pieces free of lines have no pockets without discs, a pocket of a line
that reaches no other column holds nothing but lines of its column: a minimal pocket in the pocket
of a piece free of lines would else be that of a line, and its segment across the column would
bring the line of the big pocket into it. Where it comes to a level or the edge on a segment at
`t = 5/2`, that is next to its gap, and it comes to the segment from there across to its line.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.openPiece_point_eq`
* `Canon.Sutured.Frame.Slides.IsSlid.closure_pocket_inter_discSet_subset`
* `Canon.Sutured.Frame.Slides.IsSlid.eq_and_notMem_Ioo`,
  `Canon.Sutured.Frame.Slides.IsSlid.across_level_subset_closure`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {b : S.Index} {m m' x₀ : ℝ}

/-- The points of the segment at `t = 5/2` off the levels and the edge are in the open cut. -/
theorem point_mem_openCut (hm : m ∈ S.slopes b) {x : ℝ} (hx : x ∈ Ioo 0 (S.top b))
    (hxl : x ∉ S.levels b) : S.point b m (5 / 2, x) ∈ P.openCut φ := by
  have hst : ((5 / 2 : ℝ), x) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩
  obtain ⟨h0, hzero, -⟩ := S.height_point_nonneg hm hst
  exact Piece.mem_openCut (h0.lt_of_ne fun he => hx.1.ne' (hzero he.symm))
    fun h1 => hxl ((S.mem_levels_of_two_le hm hst (by norm_num)).1 h1)

/-- The point at the height `x` of the ray of slope `m` on the segment at `t = 5/2`. -/
theorem point_eq_chart (m x : ℝ) :
    S.point b m (5 / 2, x) = S.chart b (⟨-m * (5 / 2), 5 / 2⟩, x) := by
  rw [point, slidRay_of_two_le (by norm_num)]

/-- The segment at `t = 5/2` across two rays lies in the box, left of `re = 1`. -/
theorem across_mem_slideBox (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) {u : ℝ}
    (hu : u ∈ uIcc (-m * (5 / 2)) (-m' * (5 / 2))) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((⟨u, 5 / 2⟩ : ℂ), x) ∈ slideBox (S.len b) ∧ u ∈ Icc (-S.len b) 1 := by
  obtain ⟨hm0, hmΛ⟩ := (S.isSlideChart b).slopes m hm
  obtain ⟨hm'0, hm'Λ⟩ := (S.isSlideChart b).slopes m' hm'
  have h0 : u ≤ 0 := hu.2.trans (max_le (by linarith) (by linarith))
  have h1 : -S.len b ≤ u := le_trans (le_min (by linarith) (by linarith)) hu.1
  exact ⟨⟨show |u| ≤ S.len b from abs_le.2 ⟨h1, by linarith⟩, by norm_num,
    abs_le.2 ⟨show -1 ≤ x by linarith [hx.1], hx.2⟩⟩, h1, by linarith⟩

/-- Off the levels and the edge the segment across two rays is in the open cut. -/
theorem across_mem_openCut (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) {u : ℝ}
    (hu : u ∈ uIcc (-m * (5 / 2)) (-m' * (5 / 2))) {x : ℝ} (hx : x ∈ Ioo 0 (S.top b))
    (hxl : x ∉ S.levels b) : S.chart b ((⟨u, 5 / 2⟩ : ℂ), x) ∈ P.openCut φ := by
  have he := S.isSlideChart b
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩
  obtain ⟨hbox, hu'⟩ := across_mem_slideBox hm hm' hu hx1
  exact Piece.mem_openCut ((he.isLevelChart.pos_iff _ (he.box_subset hbox)).2 hx.1) fun h1 =>
    hxl ((he.levels x hx1 u hu').1 ((he.sheet_iff _ hbox hx.1.le).1 h1))

/-- The segment across two rays is connected. -/
theorem continuousOn_across (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun u : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), x))
      (uIcc (-m * (5 / 2)) (-m' * (5 / 2))) :=
  (S.chart b).continuousOn.comp (((Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk continuous_const)).prodMk continuous_const).continuousOn)
    fun _ hu => (S.isSlideChart b).box_subset (across_mem_slideBox hm hm' hu hx).1

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ)
include h

/-- The points of one gap on the segment at `t = 5/2` are on one open piece. -/
theorem openPiece_point_eq (hm : m ∈ S.slopes b) {x x' : ℝ} (hx : x ∈ Ioo 0 (S.top b))
    (hx' : x' ∈ Ioo 0 (S.top b)) (hgap : ∀ l ∈ S.levels b, l ∉ Icc (min x x') (max x x')) :
    F₂.openPiece φ (S.point b m (5 / 2, x)) = F₂.openPiece φ (S.point b m (5 / 2, x')) := by
  set J := ({(5 / 2 : ℝ)} : Set ℝ) ×ˢ Icc (min x x') (max x x')
  have hI : ∀ y ∈ Icc (min x x') (max x x'), y ∈ Ioo 0 (S.top b) := fun y hy =>
    ⟨(lt_min hx.1 hx'.1).trans_le hy.1, hy.2.trans_lt (max_lt hx.2 hx'.2)⟩
  have hJ : J ⊆ slidStrip (S.shape b) m := fun v hv => by
    rw [show v = ((5 / 2 : ℝ), v.2) from Prod.ext hv.1 rfl]
    exact S.mem_slidStrip ⟨(hI _ hv.2).1.le,
      by linarith [(hI _ hv.2).2, (S.top_mem_Ioo b).2]⟩
  refine connectedComponentIn_eq <| ((isPreconnected_singleton.prod isPreconnected_Icc).image _
    ((S.continuousOn_point hm).mono hJ)).subset_connectedComponentIn
    (F := discSet P F₂.core F₂.disc ∩ P.openCut φ)
    (mem_image_of_mem _ (show ((5 / 2 : ℝ), x) ∈ J from
      ⟨rfl, min_le_left _ _, le_max_left _ _⟩)) ?_
    (mem_image_of_mem _ (show ((5 / 2 : ℝ), x') ∈ J from
      ⟨rfl, min_le_right _ _, le_max_right _ _⟩))
  rintro _ ⟨⟨t, y⟩, hv, rfl⟩
  obtain ⟨rfl, hy⟩ : t = 5 / 2 ∧ y ∈ Icc (min x x') (max x x') := hv
  exact ⟨h.point_mem hm (hJ ⟨rfl, hy⟩), point_mem_openCut hm (hI y hy) fun hl => hgap y hl hy⟩

variable [T2Space N]

omit [T2Space N] in
/-- On the discs the segment across two rays has the points of the rays only. -/
theorem exists_ray_of_across (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) {u : ℝ}
    (hu : u ∈ uIcc (-m * (5 / 2)) (-m' * (5 / 2))) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hd : S.chart b ((⟨u, 5 / 2⟩ : ℂ), x) ∈ discSet P F₂.core F₂.disc) :
    ∃ n ∈ S.slopes b, u = -n * (5 / 2) := by
  obtain ⟨n, hn, -, hn'⟩ :=
    h.exists_eq_point (across_mem_slideBox hm hm' hu hx).1 hx.1 hd
  refine ⟨n, hn, ?_⟩
  rw [slidRay_of_two_le (by norm_num)] at hn'
  exact (congrArg (fun p : ℂ × ℝ => p.1.re) hn').symm

/-- A pocket of a piece free of lines that holds a point of a segment at `t = 5/2` off the levels
holds that of every ray at that height. -/
theorem point_mem_pocket (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) (hx : x₀ ∈ Ioo 0 (S.top b))
    (hxl : x₀ ∉ S.levels b) {y : N} {s τ : ℝ} {R : Set N} (hR : F₂.IsPocket φ y s τ R)
    (hfree : ∀ n ∈ S.slopes b, S.point b n (5 / 2, x₀) ∉ F₂.openPiece φ y)
    (hmem : S.point b m' (5 / 2, x₀) ∈ R) : S.point b m (5 / 2, x₀) ∈ R := by
  have hx1 : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩
  rw [point_eq_chart] at hmem ⊢
  refine hR.subset_of_isPreconnected h.isSheet.contMDiff.continuous
    (isPreconnected_uIcc.image _ (continuousOn_across hm hm' hx1))
    (image_subset_iff.2 fun u hu => across_mem_openCut hm hm' hu hx hxl) ?_
    ⟨_, ⟨_, right_mem_uIcc, rfl⟩, hmem⟩ ⟨_, left_mem_uIcc, rfl⟩
  rw [disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hy
  obtain ⟨n, hn, rfl⟩ := h.exists_ray_of_across hm hm' hu hx1 (F₂.openPiece_subset φ y hy).1
  exact hfree n hn (by rwa [point_eq_chart])

/-- A pocket that comes to a line at a height in its gap comes to the segment from there across
the column to its piece, if the piece has no other line at that height. -/
theorem across_subset_closure (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) {x : ℝ}
    (hx : x ∈ Ioo 0 (S.top b)) (hxl : x ∉ S.levels b) {z : N} {s τ : ℝ} {R : Set N}
    (hR : F₂.IsPocket φ z s τ R)
    (hone : ∀ n ∈ S.slopes b, n ≠ m → S.point b n (5 / 2, x) ∉ F₂.openPiece φ z)
    (hmem : S.point b m' (5 / 2, x) ∈ closure R) :
    (fun u : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), x)) '' uIcc (-m * (5 / 2)) (-m' * (5 / 2)) ⊆
      closure R := by
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩
  rcases eq_or_ne m' m with rfl | hne
  · rw [uIcc_self, image_singleton, ← point_eq_chart]
    simpa using hmem
  set v := -m * (5 / 2)
  set w := -m' * (5 / 2)
  have hvw : v ≠ w := fun e => hne (by simp only [v, w] at e; linarith)
  set I := uIcc v w \ {v}
  have hIconn : IsPreconnected I := by
    rcases lt_or_gt_of_ne hvw with hlt | hlt
    · simp only [I, uIcc_of_le hlt.le, Icc_sdiff_left]
      exact isPreconnected_Ioc
    · simp only [I, uIcc_of_ge hlt.le, Icc_sdiff_right]
      exact isPreconnected_Ico
  have hcl : closure I = uIcc v w := by
    rcases lt_or_gt_of_ne hvw with hlt | hlt
    · simp only [I, uIcc_of_le hlt.le, Icc_sdiff_left, closure_Ioc hlt.ne]
    · simp only [I, uIcc_of_ge hlt.le, Icc_sdiff_right, closure_Ico hlt.ne]
  have hcont := continuousOn_across hm hm' hx1
  have hwI : w ∈ I := ⟨right_mem_uIcc, hvw.symm⟩
  have hsub : (fun u : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), x)) '' I ⊆ R := by
    refine hR.subset_of_isPreconnected h.isSheet.contMDiff.continuous
      (hIconn.image _ (hcont.mono sdiff_subset))
      (image_subset_iff.2 fun u hu => across_mem_openCut hm hm' hu.1 hx hxl) ?_
      ⟨_, ⟨w, hwI, rfl⟩, ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hy
      obtain ⟨n, hn, rfl⟩ :=
        h.exists_ray_of_across hm hm' hu.1 hx1 (F₂.openPiece_subset φ z hy).1
      exact hone n hn (fun e => hu.2 (e ▸ rfl)) (by rwa [point_eq_chart])
    · simp only [w, ← point_eq_chart]
      exact (hR.closure_inter_openCut h.isSheet.contMDiff.continuous
        ⟨hmem, point_mem_openCut hm' hx hxl⟩).resolve_right (hone m' hm' hne)
  rw [← hcl] at hcont ⊢
  exact hcont.image_closure.trans (closure_mono hsub)

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- An open piece that comes to a level or the edge on a segment at `t = 5/2` holds points there
beside it below the top, or reaches the core. -/
theorem exists_beside (hm : m ∈ S.slopes b) {l : ℝ} (hl : l ∈ S.levels b ∨ l = 0) {y : N}
    (hfree : ∀ i, Disjoint (F₂.openPiece φ y) {v | F₂.core i v = 0})
    (hmem : S.point b m (5 / 2, l) ∈ closure (F₂.openPiece φ y)) :
    l ∈ closure {x | x ∈ Ioo 0 (S.top b) ∧ x ∉ S.levels b ∧
      S.point b m (5 / 2, x) ∈ F₂.openPiece φ y} := by
  have he := S.isSlideChart b
  obtain ⟨htop0, htop1⟩ := S.top_mem_Ioo b
  have hl1 : l ∈ Icc 0 (S.top b) := hl.elim
    (fun hl => ⟨(he.top_mem.2 l hl).1.le, (he.top_mem.2 l hl).2.1⟩)
    fun hl => ⟨hl.ge, hl ▸ htop0.le⟩
  have hst : ((5 / 2 : ℝ), l) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨hl1.1, by linarith [hl1.2]⟩
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨v, hvev, hvK⟩ := mem_closure_iff_nhds.1 hmem _
    (h.eventually_eq_point hm hst (by norm_num) (show l < 1 by linarith [hl1.2])
      (prod_mem_nhds (Ioo_mem_nhds (show (2 : ℝ) < 5 / 2 by norm_num)
        (show (5 / 2 : ℝ) < 3 by norm_num))
        (inter_mem hV (Iio_mem_nhds (show l < 1 by linarith [hl1.2])))))
  obtain ⟨hvS, hvU⟩ := F₂.openPiece_subset φ y hvK
  obtain ⟨⟨t, x⟩, ⟨hq, ⟨ht : t ∈ Ioo (2 : ℝ) 3, hxV : x ∈ V ∩ Iio 1⟩⟩, rfl⟩ := hvev hvS
  have hxl : x ∉ S.levels b := fun hxl =>
    Piece.ne_one_of_mem_openCut hvU ((S.mem_levels_of_two_le hm hq ht.1.le).2 hxl)
  have hx0 : 0 < x := lt_of_le_of_ne hq.2.1 fun e =>
    (Piece.pos_of_mem_openCut hvU).ne' ((S.height_point_nonneg hm hq).2.2 e.symm)
  -- along the line of the height the piece does not leave the strip
  have hline : ∀ J : Set ℝ, IsPreconnected J → t ∈ J →
      J ⊆ Icc ‖S.shape b ⟨-m, 1⟩‖⁻¹ 3 → (∀ u ∈ J, φ (S.point b m (u, x)) ≠ 1) →
      ∀ u ∈ J, S.point b m (u, x) ∈ F₂.openPiece φ y := by
    intro J hJ htJ hJI hne u hu
    have hstrip : ∀ w ∈ J, (w, x) ∈ slidStrip (S.shape b) m := fun w hw => ⟨hJI hw, hq.2⟩
    rw [← openPiece_eq hvK]
    refine ((hJ.prod (isPreconnected_singleton (x := x))).image (S.point b m)
      ((S.continuousOn_point hm).mono ?_)).subset_connectedComponentIn
        (F := discSet P F₂.core F₂.disc ∩ P.openCut φ)
        ⟨(t, x), ⟨htJ, rfl⟩, rfl⟩ ?_ ⟨(u, x), ⟨hu, rfl⟩, rfl⟩
    · rintro ⟨w, _⟩ ⟨hw, rfl⟩
      exact hstrip w hw
    rintro _ ⟨⟨w, _⟩, ⟨hw, rfl⟩, rfl⟩
    obtain ⟨h0, hzero, -⟩ := S.height_point_nonneg hm (hstrip w hw)
    exact ⟨h.point_mem hm (hstrip w hw), Piece.mem_openCut
      (h0.lt_of_ne fun e => hx0.ne' (hzero e.symm)) (hne w hw)⟩
  obtain ⟨hpos, h1, -⟩ := he.norm_ray_mem (m := m)
  set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  have hxtop : x < S.top b := by
    by_contra! hge
    have hlt : S.top b < x := lt_of_le_of_ne hge fun e => hxl (e ▸ he.top_mem.1)
    have hK := hline (Icc t₁ t) isPreconnected_Icc (right_mem_Icc.2 hq.1.1)
      (Icc_subset_Icc le_rfl ht.2.le) (fun u hu => h.ne_one_of_lt hm
        ⟨⟨hu.1, hu.2.trans ht.2.le⟩, hq.2⟩ ((he.top_arc_le _).trans_lt hlt)) t₁
      (left_mem_Icc.2 hq.1.1)
    have hst₁ : (t₁, x) ∈ slidStrip (S.shape b) m := ⟨⟨le_rfl, by linarith⟩, hq.2⟩
    obtain ⟨j, -, -, hzero, -, -⟩ := h.box b _ (he.slidRay_mem hm hst₁).1 hq.2.1
    refine disjoint_left.1 (hfree j) hK (hzero.2 ?_)
    show ‖S.shape b ((slidRay (S.shift b) m (t₁, x)).1 - S.shift b x)‖ = 1
    rw [show (slidRay (S.shift b) m (t₁, x)).1 - S.shift b x = t₁ • (⟨-m, 1⟩ : ℂ) from
      Complex.ext (by
        simp [slidRay, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]
        ring) (by simp [slidRay]), map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ (inv_pos.1 hpos).ne']
  refine ⟨x, hxV.1, ⟨hx0, hxtop⟩, hxl, hline (uIcc t (5 / 2)) isPreconnected_uIcc left_mem_uIcc
    (fun u hu => ?_) (fun u hu e => ?_) _ right_mem_uIcc⟩
  · have h2 : 2 ≤ u := (le_min ht.1.le (by norm_num)).trans hu.1
    exact ⟨by linarith, hu.2.trans (max_le ht.2.le (by norm_num))⟩
  · have h2 : 2 ≤ u := (le_min ht.1.le (by norm_num)).trans hu.1
    exact hxl ((S.mem_levels_of_two_le hm ⟨⟨by linarith,
      hu.2.trans (max_le ht.2.le (by norm_num))⟩, hq.2⟩ h2).1 e)

/-- A pocket that comes to a level or the edge on a segment at `t = 5/2` comes to its points
beside it. -/
theorem mem_closure_heights (hm : m ∈ S.slopes b) {l : ℝ} (hl : l ∈ S.levels b ∨ l = 0) {z : N}
    {s τ : ℝ} {R : Set N} (hR : F₂.IsPocket φ z s τ R)
    (hmem : S.point b m (5 / 2, l) ∈ closure R) :
    l ∈ closure {x | x ∈ Ioo 0 (S.top b) ∧ x ∉ S.levels b ∧
      S.point b m (5 / 2, x) ∈ closure R} := by
  have hφ := h.isSheet
  have hpos := h.isTransversal
  have hd : S.point b m (5 / 2, l) ∈ discSet P F₂.core F₂.disc :=
    h.point_mem hm (S.mem_slidStrip (hl.elim (fun hl => ⟨((S.isSlideChart b).top_mem.2 l hl).1.le,
      by linarith [((S.isSlideChart b).top_mem.2 l hl).2.1, (S.top_mem_Ioo b).2]⟩)
      fun hl => ⟨hl.ge, hl.le.trans zero_le_one⟩))
  obtain ⟨y, hyR, hfree, hy⟩ : ∃ y, F₂.openPiece φ y ⊆ closure R ∧
      (∀ i, Disjoint (F₂.openPiece φ y) {v | F₂.core i v = 0}) ∧
      S.point b m (5 / 2, l) ∈ closure (F₂.openPiece φ y) := by
    by_cases hK : S.point b m (5 / 2, l) ∈ closure (F₂.openPiece φ z)
    · exact ⟨z, subset_closure.trans (hR.closure_piece_subset hφ), hR.core_free, hK⟩
    obtain ⟨y, -, hyR, hy⟩ := hR.exists_piece_of_mem_discSet hφ hpos hmem hd hK
    exact ⟨y, hyR.trans subset_closure, fun i => (hR.disjoint_core hφ hpos i).mono hyR
      fun v (hv : F₂.core i v = 0) => hv.ge, hy⟩
  refine closure_mono ?_ (h.exists_beside hm hl hfree hy)
  exact fun x hx => ⟨hx.1, hx.2.1, hyR hx.2.2⟩

/-- A pocket that reaches no other column comes to levels and the edge only next to its gap. -/
theorem eq_and_notMem_Ioo {b' : S.Index} (hm' : m' ∈ S.slopes b') {l : ℝ}
    (hl : l ∈ S.levels b' ∨ l = 0) {z : N} {s τ : ℝ} {R : Set N} (hR : F₂.IsPocket φ z s τ R)
    (hown : ∀ b', ∀ m' ∈ S.slopes b', ∀ x ∈ Ioo 0 (S.top b'), x ∉ S.levels b' →
      S.point b' m' (5 / 2, x) ∈ closure R →
      b' = b ∧ ∀ l ∈ S.levels b', l ∉ Ioo (min x x₀) (max x x₀))
    (hmem : S.point b' m' (5 / 2, l) ∈ closure R) :
    b' = b ∧ ∀ k ∈ S.levels b', k ∉ Ioo (min l x₀) (max l x₀) := by
  have hcl := h.mem_closure_heights hm' hl hR hmem
  obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨l, hcl⟩
  refine ⟨(hown b' m' hm' x hx.1 hx.2.1 hx.2.2).1, fun k hk hkI => ?_⟩
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_nhds.1 hcl {y | k ∈ Ioo (min y x₀) (max y x₀)}
    (inter_mem ((isOpen_lt (continuous_id.min continuous_const) continuous_const).mem_nhds hkI.1)
      ((isOpen_lt continuous_const (continuous_id.max continuous_const)).mem_nhds hkI.2))
  exact (hown b' m' hm' y hyx.1 hyx.2.1 hyx.2.2).2 k hk hy

/-- A pocket that reaches no other column and comes to a level or the edge on a ray of the column
comes to the segment from there to its line. -/
theorem across_level_subset_closure (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b)
    (hx₀ : x₀ ∈ Ioo 0 (S.top b)) (hxl : x₀ ∉ S.levels b) {l : ℝ}
    (hl : l ∈ S.levels b ∨ l = 0) {s τ : ℝ} {R : Set N}
    (hR : F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R)
    (hone : ∀ n ∈ S.slopes b, n ≠ m →
      S.point b n (5 / 2, x₀) ∉ F₂.openPiece φ (S.point b m (5 / 2, x₀)))
    (hown : ∀ b', ∀ m' ∈ S.slopes b', ∀ x ∈ Ioo 0 (S.top b'), x ∉ S.levels b' →
      S.point b' m' (5 / 2, x) ∈ closure R →
      b' = b ∧ ∀ l ∈ S.levels b', l ∉ Ioo (min x x₀) (max x x₀))
    (hmem : S.point b m' (5 / 2, l) ∈ closure R) :
    (fun u : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), l)) '' uIcc (-m * (5 / 2)) (-m' * (5 / 2)) ⊆
      closure R := by
  rintro _ ⟨u, hu, rfl⟩
  have he := S.isSlideChart b
  have hcl := h.mem_closure_heights hm' hl hR hmem
  have hl1 : l ∈ Icc (0 : ℝ) 1 := by
    refine closure_minimal ?_ isClosed_Icc hcl
    exact fun x hx => ⟨hx.1.1.le, by linarith [hx.1.2, (S.top_mem_Ioo b).2]⟩
  have hc : ContinuousAt (fun x : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), x)) l :=
    ((S.chart b).continuousAt (he.box_subset (across_mem_slideBox hm hm' hu hl1).1)).comp
      (f := fun x : ℝ => ((⟨u, 5 / 2⟩ : ℂ), x)) (continuousAt_const.prodMk continuousAt_id)
  refine isClosed_closure.closure_subset_iff.2 ?_ (mem_closure_image
    (f := fun x : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), x)) hc hcl)
  rintro _ ⟨x, ⟨hx, hxl', hxR⟩, rfl⟩
  refine h.across_subset_closure hm hm' hx hxl' hR (fun n hn hne hn' => hone n hn hne ?_) hxR
    ⟨u, hu, rfl⟩
  rw [← openPiece_eq hn', h.openPiece_point_eq hn hx hx₀ fun k hk hkI => ?_]
  · exact mem_openPiece ⟨h.point_mem hn (S.mem_slidStrip ⟨hx₀.1.le,
      by linarith [hx₀.2, (S.top_mem_Ioo b).2]⟩), point_mem_openCut hn hx₀ hxl⟩
  refine (hown b m' hm' x hx hxl' hxR).2 k hk
    ⟨hkI.1.lt_of_ne fun e => ?_, hkI.2.lt_of_ne fun e => ?_⟩
  · exact min_rec' (· ∉ S.levels b) hxl' hxl (e ▸ hk)
  · exact max_rec' (· ∉ S.levels b) hxl' hxl (e ▸ hk)

/-- **A pocket of a line holds only lines of its column**, if it reaches no other column and
pieces free of lines have no pockets without discs. -/
theorem closure_pocket_inter_discSet_subset (hN : IsOrientableManifold 3 N) (hmE : P.MeetsEdge φ)
    (hE : IsConnected P.edge) (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hlit : ∀ y, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ y) →
      ∀ (s τ : ℝ) (R : Set N), F₂.IsPocket φ y s τ R →
        ¬ Disjoint R (discSet P F₂.core F₂.disc))
    (hm : m ∈ S.slopes b) (hx₀ : x₀ ∈ Ioo 0 (S.top b)) (hxl : x₀ ∉ S.levels b) {s τ : ℝ}
    {R : Set N} (hR : F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R)
    (hown : ∀ b', ∀ m' ∈ S.slopes b', ∀ x ∈ Ioo 0 (S.top b'), x ∉ S.levels b' →
      S.point b' m' (5 / 2, x) ∈ closure R →
      b' = b ∧ ∀ l ∈ S.levels b', l ∉ Ioo (min x x₀) (max x x₀)) :
    closure R ∩ discSet P F₂.core F₂.disc ⊆
      ⋃ m' ∈ S.slopes b, closure (F₂.openPiece φ (S.point b m' (5 / 2, x₀))) := by
  have hφ := h.isSheet
  have hpos := h.isTransversal
  have hφc := hφ.contMDiff.continuous
  -- a piece in the pocket is free of lines or one of the column
  have hline : ∀ y ∈ R ∩ discSet P F₂.core F₂.disc,
      (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
        S.point b m (5 / 2, x) ∉ F₂.openPiece φ y) ∨
      ∃ m' ∈ S.slopes b, S.point b m' (5 / 2, x₀) ∈ F₂.openPiece φ y := by
    rintro y ⟨hyR, hyS⟩
    by_cases hfree : ∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
        S.point b m (5 / 2, x) ∉ F₂.openPiece φ y
    · exact .inl hfree
    push Not at hfree
    obtain ⟨b', n, hn, x, hx, hxl', hxy⟩ := hfree
    have hyK := mem_openPiece
      (show y ∈ discSet P F₂.core F₂.disc ∩ P.openCut φ from ⟨hyS, (hR.subset hyR).1⟩)
    have hyR' : F₂.openPiece φ y ⊆ R := hR.subset_of_isPreconnected hφc
      (F₂.isPreconnected_openPiece φ y) (fun v hv => (F₂.openPiece_subset φ y hv).2)
      (disjoint_left.2 fun v hv hv' => (hR.subset hyR).2 (by
        rwa [← openPiece_eq hv', openPiece_eq hv])) ⟨y, hyK, hyR⟩
    obtain ⟨rfl, hgap⟩ := hown b' n hn x hx hxl' (subset_closure (hyR' hxy))
    refine .inr ⟨n, hn, ?_⟩
    rw [← openPiece_eq hxy, h.openPiece_point_eq hn hx hx₀ fun l hl hlI => ?_]
    · exact mem_openPiece ⟨h.point_mem hn (S.mem_slidStrip ⟨hx₀.1.le,
        by linarith [hx₀.2, (S.top_mem_Ioo b').2]⟩), point_mem_openCut hn hx₀ hxl⟩
    refine hgap l hl ⟨hlI.1.lt_of_ne fun he => ?_, hlI.2.lt_of_ne fun he => ?_⟩
    · exact min_rec' (· ∉ S.levels b') hxl' hxl (he ▸ hl)
    · exact max_rec' (· ∉ S.levels b') hxl' hxl (he ▸ hl)
  rintro w ⟨hwR, hwS⟩
  by_cases hwK : w ∈ closure (F₂.openPiece φ (S.point b m (5 / 2, x₀)))
  · exact mem_iUnion₂.2 ⟨m, hm, hwK⟩
  obtain ⟨y, hy, hyR, hwy⟩ := hR.exists_piece_of_mem_discSet hφ hpos hwR hwS hwK
  rcases hline y hy with hfree | ⟨m', hm', hm'y⟩
  swap
  · exact mem_iUnion₂.2 ⟨m', hm', by rwa [openPiece_eq hm'y]⟩
  exfalso
  -- a minimal pocket in that of a piece free of lines
  have hyT : y ∈ discSet P F₂.core F₂.disc ∩ P.openCut φ := ⟨hy.2, (hR.subset hy.1).1⟩
  obtain ⟨s', τ', R', hR'⟩ := hpos.exists_pocket hφ hN hmE hE hchild hyT
    (fun i => (hR.disjoint_core hφ hpos i).mono hyR fun v (hv : F₂.core i v = 0) => hv.ge)
    (((hR.eventually_cutSign_pos hφ hpos).mono fun δ hδ v hv h0 e => by
      simpa [e] using hδ v (hyR hv) h0).frequently)
  have hR'R : R' ⊆ R := hR.pocket_subset hφ hpos hchild hR' hy.1
  obtain ⟨y', s'', τ'', R'', hR'', hd, -, hy'⟩ :=
    hpos.exists_minimal_pocket hφ hN hmE hE hchild hR'
  rcases hy' with rfl | hy'
  · exact hlit y' hfree s'' τ'' R'' hR'' hd
  have hy'R' : y' ∈ R' := hy' (mem_openPiece hR''.mem)
  rcases hline y' ⟨hR'R hy'R', hR''.mem.1⟩ with hfree' | ⟨m', hm', hm'y⟩
  · exact hlit y' hfree' s'' τ'' R'' hR'' hd
  exact (hR.subset (hR'R (h.point_mem_pocket hm hm' hx₀ hxl hR'
    (fun n hn => hfree b n hn x₀ hx₀ hxl) (hy' hm'y)))).2 (mem_openPiece hR.mem)

end IsSlid

end Canon.Sutured.Frame.Slides

end

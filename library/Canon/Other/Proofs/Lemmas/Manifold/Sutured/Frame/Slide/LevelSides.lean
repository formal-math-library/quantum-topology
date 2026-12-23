import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Keep
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Sides

/-!
# The sides of the arcs at the levels after slides

If none returns, the arc at a level of a ray separates what lies below it on the ray from the
cores. It meets no strip of another core and a ray only at its own level, so this side holds of
the segments at `t = 5/2` only parts below the level. So the lines, the open pieces of the points
of these segments, are different for different gaps and cores, and the one below a level lies on
this side and reaches the whole arc.

## Main definitions

* `Canon.Sutured.Frame.Slides.belowSide`

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.eq_of_point_mem_belowSide`
* `Canon.Sutured.Frame.Slides.IsSlid.eq_of_point_mem_openPiece`
* `Canon.Sutured.Frame.Slides.IsSlid.disjoint_closure_belowSide`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The part of a trace of the discs at a point of one disc is that of the trace of this disc. -/
theorem Frame.component_discSet_inter {D : Set N} (hD : D ∈ F.discs) {x : N} (hx : x ∈ D)
    {Z : Set N} (hxZ : x ∈ Z) :
    connectedComponentIn (discSet P F.core F.disc ∩ Z) x = connectedComponentIn (D ∩ Z) x := by
  refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn (F := D ∩ Z)
    (mem_connectedComponentIn (F := discSet P F.core F.disc ∩ Z) ⟨F.subset_discSet hD hx, hxZ⟩)
      fun z hz => ⟨?_, (connectedComponentIn_subset _ _ hz).2⟩).antisymm
    (connectedComponentIn_mono _ (inter_subset_inter_left _ (F.subset_discSet hD)))
  rw [← F.eq_of_mem_discs hD hx]
  exact connectedComponentIn_mono _ inter_subset_left hz

/-- Points above the edge in one component of a disc off the sheet are in one open piece. -/
theorem Frame.IsTransversal.mem_openPiece_of_mem_component (hF : F.IsTransversal φ)
    (hφ : P.IsSheet φ) {D : Set N} (hD : D ∈ F.discs) {x y : N} (hx : 0 < P.height x)
    (hy : 0 < P.height y) (hxy : y ∈ connectedComponentIn (D \ φ ⁻¹' {1}) x) :
    y ∈ F.openPiece φ x := by
  have hDs := F.subset_discSet hD
  have hxm := connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩
  have hym := connectedComponentIn_subset _ _ hxy
  obtain ⟨-, hev⟩ := F.eventually_isPreconnected_region hφ hD hF.off_cores
    (fun z hz => hF.transverse z (hDs hz)) (fun z hz => hF.transverse_edge z (hDs hz))
  obtain ⟨δ, hpre, hδx, hδy, hδ : 0 < δ⟩ := (hev.and
    ((Piece.eventually_cutHeight_nonneg (Piece.mem_openCut hx hxm.2)).and
      ((Piece.eventually_cutHeight_nonneg (Piece.mem_openCut hy hym.2)).and
        self_mem_nhdsWithin))).exists
  exact (hpre x hxm).subset_connectedComponentIn (F := discSet P F.core F.disc ∩ P.openCut φ)
    ⟨mem_connectedComponentIn hxm, hδx⟩
    (fun v hv => ⟨hDs (connectedComponentIn_subset _ _ hv.1).1,
      Piece.mem_openCut_of_cutHeight hδ hv.2⟩) ⟨hxy, hδy⟩

/-- Near a point of the sheet on the discs the sheet there is the arc of the point. -/
theorem Frame.IsTransversal.eventually_mem_arc (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    {x : N} (hx : x ∈ discSet P F.core F.disc) (h1 : φ x = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 →
      y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x := by
  set D := connectedComponentIn (discSet P F.core F.disc) x
  have hD : D ∈ F.discs := mem_image_of_mem _ hx
  have hxD : x ∈ D := mem_connectedComponentIn hx
  obtain ⟨H, -, hH0, hgerm, -⟩ := hF.exists_sideFun hφ hD (a := x) ⟨hxD, h1⟩
  rw [F.component_discSet_inter hD hxD (show x ∈ φ ⁻¹' {1} from h1)]
  filter_upwards [F.eventually_mem_of_mem_discs hD hxD,
    eventually_nhdsWithin_iff.1
      (hgerm x (mem_connectedComponentIn (F := D ∩ φ ⁻¹' {1}) ⟨hxD, h1⟩))]
    with y hyD hy hyd hy1
  exact (hH0 y (hyD hyd)).1 (by rw [hy (hyD hyd), hy1, Complex.one_im])

/-- An open piece that comes to a point of the sheet on the discs comes to all of its arc. -/
theorem Frame.IsTransversal.component_subset_closure_openPiece (hF : F.IsTransversal φ)
    (hφ : P.IsSheet φ) {z x : N} (hx : x ∈ closure (F.openPiece φ z)) (h1 : φ x = 1) :
    connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ⊆
      closure (F.openPiece φ z) := by
  set K := F.openPiece φ z
  have hKs : K ⊆ discSet P F.core F.disc ∩ P.openCut φ := F.openPiece_subset φ z
  have hxd : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (hKs hy).1) F.isCompact_discSet.isClosed hx
  set A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x
  set D := connectedComponentIn (discSet P F.core F.disc) x
  have hD : D ∈ F.discs := mem_image_of_mem _ hxd
  have hxD : x ∈ D := mem_connectedComponentIn hxd
  obtain ⟨w₀, hw₀, hw₀K⟩ :=
    mem_closure_iff_nhds.1 hx _ (F.eventually_mem_of_mem_discs hD hxD)
  have hKD : K ⊆ D := by
    rw [← F.eq_of_mem_discs hD (hw₀ (hKs hw₀K).1)]
    exact (F.isPreconnected_openPiece φ z).subset_connectedComponentIn hw₀K fun v hv => (hKs hv).1
  -- on one side of the sheet
  obtain ⟨s, hs, hfr⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∃ᶠ w in 𝓝 x, w ∈ K ∧ 0 < s * (φ w).im := by
    have hre : ∀ᶠ w in 𝓝 x, 0 < (φ w).re := continuousAt_const.eventually_lt
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt (by simp [h1])
    have hor : ∃ᶠ w in 𝓝 x, w ∈ K ∧ 0 < 1 * (φ w).im ∨ w ∈ K ∧ 0 < -1 * (φ w).im := by
      refine ((mem_closure_iff_frequently.1 hx).and_eventually hre).mono fun w ⟨hwK, hw⟩ => ?_
      rcases lt_trichotomy (φ w).im 0 with hlt | heq | hgt
      · exact .inr ⟨hwK, by linarith⟩
      · refine absurd ?_ (Piece.ne_one_of_mem_openCut (hKs hwK).2)
        have hn := hφ.norm_eq_one w (hKs hwK).1.1.1
        rw [← Complex.re_add_im (φ w), heq, Complex.ofReal_zero, zero_mul, add_zero] at hn ⊢
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at hn
        rw [hn, Complex.ofReal_one]
      · exact .inl ⟨hwK, by linarith⟩
    rcases Filter.frequently_or_distrib.1 hor with h' | h'
    exacts [⟨1, one_ne_zero, h'⟩, ⟨-1, by norm_num, h'⟩]
  have hKY : K ⊆ connectedComponentIn (D \ φ ⁻¹' {1}) w₀ :=
    (F.isPreconnected_openPiece φ z).subset_connectedComponentIn hw₀K fun v hv =>
      ⟨hKD hv, Piece.ne_one_of_mem_openCut (hKs hv).2⟩
  have hAD : A = connectedComponentIn (D ∩ φ ⁻¹' {1}) x :=
    F.component_discSet_inter hD hxD h1
  have hinner : A ∩ {y | 0 < P.height y} ⊆ closure K := by
    rintro y ⟨hy, hy0⟩
    obtain ⟨hev, hfr'⟩ := hF.eventually_mem_side hφ hD (y := w₀) (a := x) ⟨hxD, h1⟩ hs
      (hfr.mono fun w hw => ⟨hKY hw.1, hw.2⟩) (hAD ▸ hy : y ∈ connectedComponentIn _ x)
    refine mem_closure_iff_frequently.2 (((hfr'.and_eventually hev).and_eventually
      (P.continuous_height.continuousAt.eventually_const_lt
        (show (0 : ℝ) < P.height y from hy0))).mono fun w ⟨⟨⟨hwD, hws⟩, hw⟩, hw0⟩ => ?_)
    rw [show K = F.openPiece φ w₀ from (openPiece_eq hw₀K).symm]
    exact hF.mem_openPiece_of_mem_component hφ hD (Piece.pos_of_mem_openCut (hKs hw₀K).2) hw0
      (hw hwD hws)
  -- whose interior is dense
  intro y hy
  obtain ⟨α, hα⟩ := hF.exists_arc_param hφ hxd h1
  obtain ⟨t, ht⟩ := α.surjective ⟨y, hy⟩
  obtain rfl : (α t : N) = y := congrArg Subtype.val ht
  have hdense : t ∈ closure {u : Icc (0 : ℝ) 1 | (u : ℝ) ∈ Ioo 0 1} := by
    rw [closure_subtype]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Subtype.val '' {u : Icc (0 : ℝ) 1 | (u : ℝ) ∈ Ioo 0 1} :=
      fun u hu => ⟨⟨u, Ioo_subset_Icc_self hu⟩, hu, rfl⟩
    refine closure_mono hsub ?_
    rw [closure_Ioo zero_ne_one]
    exact t.2
  refine closure_minimal ?_ isClosed_closure (map_mem_closure
    (f := fun u => (α u : N)) (continuous_subtype_val.comp α.continuous) hdense
    (t := A ∩ {y | 0 < P.height y}) fun u hu => ⟨(α u).2, ?_⟩)
  · exact hinner
  · exact lt_of_le_of_ne (connectedComponentIn_subset _ _ (α u).2).1.1.1 fun h0 =>
      ((hα u).1 h0.symm).elim hu.1.ne' hu.2.ne

namespace Frame.Slides

variable {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b b' : S.Index} {m m' l l' x x' : ℝ}

/-- The side of the arc at the level `l` on which the part of the ray below the level lies. -/
def belowSide (S : F.Slides φ) (F₂ : Frame O P) (φ' : N → ℂ) (b : S.Index) (m l : ℝ) : Set N :=
  connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
    (S.point b m (5 / 2, 0))

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A piece of the segment at `t = 5/2` is connected. -/
theorem isPreconnected_segment (hm : m ∈ S.slopes b) {I : Set ℝ} (hI : IsPreconnected I)
    (hI1 : I ⊆ Icc 0 1) : IsPreconnected ((fun y => S.point b m (5 / 2, y)) '' I) :=
  hI.image _ ((S.continuousOn_point hm).comp (by fun_prop) fun _ hy => S.mem_slidStrip (hI1 hy))

omit [IsManifold (𝓡 3) ∞ N] in
/-- The arc at a level is closed. -/
theorem IsSlid.isClosed_levelArc (h : S.IsSlid F₂ G σ ψ φ') :
    IsClosed (S.levelArc F₂ φ' b m l) :=
  TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (F₂.isCompact_discSet.isClosed.inter
      (isClosed_singleton.preimage h.isSheet.contMDiff.continuous)) _

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Off the levels a point of the segment at `t = 5/2` above the edge is in the open cut. -/
theorem point_mem_openCut (hm : m ∈ S.slopes b) (hx : x ∈ Ioc (0 : ℝ) 1) (hxl : x ∉ S.levels b) :
    S.point b m (5 / 2, x) ∈ discSet P F₂.core F₂.disc ∩ P.openCut φ' := by
  have hst := S.mem_slidStrip (b := b) (m := m) ⟨hx.1.le, hx.2⟩
  have hd := h.point_mem hm hst
  obtain ⟨h0, h0'⟩ := S.height_point_nonneg hm hst
  exact ⟨hd, Piece.mem_openCut (h0.lt_of_ne fun he => hx.1.ne' (h0'.1 he.symm)) fun h1 =>
    hxl ((S.mem_levels_of_two_le hm hst (by norm_num)).1 (h.eq_one_of_eq_one hd h1))⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Points of a segment at `t = 5/2` with no level between them are on one line. -/
theorem point_mem_openPiece (hm : m ∈ S.slopes b) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hx' : x' ∈ Ioc (0 : ℝ) 1) (hgap : ∀ y ∈ uIcc x x', y ∉ S.levels b) :
    S.point b m (5 / 2, x') ∈ F₂.openPiece φ' (S.point b m (5 / 2, x)) := by
  have hI : uIcc x x' ⊆ Ioc 0 1 := ordConnected_Ioc.uIcc_subset hx hx'
  refine (S.isPreconnected_segment hm isPreconnected_uIcc
    (hI.trans Ioc_subset_Icc_self)).subset_connectedComponentIn
    (F := discSet P F₂.core F₂.disc ∩ P.openCut φ') (mem_image_of_mem _ left_mem_uIcc) ?_
    (mem_image_of_mem _ right_mem_uIcc)
  rintro _ ⟨y, hy, rfl⟩
  exact h.point_mem_openCut hm (hI hy) (hgap y hy)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Just below a level the segment at `t = 5/2` runs from a line up to the arc. -/
theorem point_mem_closure_openPiece (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) (hx : 0 < x)
    (hxl : x < l) (hgap : ∀ y ∈ S.levels b, y ∉ Ico x l) :
    S.point b m (5 / 2, l) ∈ closure (F₂.openPiece φ' (S.point b m (5 / 2, x))) := by
  have hl1 : l ≤ 1 := (S.level_mem_slidStrip (m := m) hl).2.2
  have hc : ContinuousWithinAt (fun y => S.point b m (5 / 2, y)) (Ico x l) l :=
    (((S.continuousOn_point hm).comp (by fun_prop) fun y hy => S.mem_slidStrip
      ⟨hx.le.trans hy.1, hy.2.trans hl1⟩) l (right_mem_Icc.2 hxl.le)).mono Ico_subset_Icc_self
  refine hc.mem_closure (by rw [closure_Ico hxl.ne]; exact right_mem_Icc.2 hxl.le) fun y hy => ?_
  refine h.point_mem_openPiece hm ⟨hx, hxl.le.trans hl1⟩
    ⟨hx.trans_le hy.1, hy.2.le.trans hl1⟩ fun u hu hul => hgap u hul ?_
  rw [uIcc_of_le hy.1] at hu
  exact ⟨hu.1, hu.2.trans_lt hy.2⟩

variable (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
    (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
include hplanar
variable (hret : S.NoReturn)
include hret

/-- A piece of a segment at `t = 5/2` off the level is off the arc. -/
theorem image_segment_subset (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) (hm' : m' ∈ S.slopes b')
    {I : Set ℝ} (hI : I ⊆ Icc 0 1)
    (hno : ∀ y ∈ I, b' = b → y = l →
      S.point b' m' (5 / 2, y) ∉ S.levelArc F₂ φ' b m l) :
    (fun y => S.point b' m' (5 / 2, y)) '' I ⊆
      discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨h.point_mem hm' (S.mem_slidStrip (hI hy)), fun hA => ?_⟩
  obtain ⟨hb, hyl⟩ := h.eq_of_point_mem_levelArc hplanar hret hm hl hm' (hI hy) hA
  exact hno y hy hb hyl hA

/-- Below the level the segment lies below the arc. -/
theorem point_mem_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) (hx : x ∈ Ico 0 l) :
    S.point b m (5 / 2, x) ∈ S.belowSide F₂ φ' b m l := by
  have hl1 : l ≤ 1 := (S.level_mem_slidStrip (m := m) hl).2.2
  have hI : Ico (0 : ℝ) l ⊆ Icc 0 1 := fun y hy => ⟨hy.1, hy.2.le.trans hl1⟩
  exact (S.isPreconnected_segment hm isPreconnected_Ico hI).subset_connectedComponentIn
    (mem_image_of_mem _ (left_mem_Ico.2 (hx.1.trans_lt hx.2)))
    (h.image_segment_subset hplanar hret hm hl hm hI fun y hy _ hyl => absurd hyl hy.2.ne)
    (mem_image_of_mem _ hx)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] hplanar hret in
/-- The side below an arc lies in the disc of its ray. -/
theorem belowSide_subset (hm : m ∈ S.slopes b) :
    S.belowSide F₂ φ' b m l ⊆
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) := by
  rw [F₂.eq_of_mem_discs (h.disc_mem_discs hm)
    (h.point_mem_disc hm (S.mem_slidStrip (x := 0) ⟨le_rfl, zero_le_one⟩)) |>.symm]
  exact connectedComponentIn_mono _ sdiff_subset

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] hplanar hret in
/-- The arc at a level lies in the disc of its ray. -/
theorem levelArc_subset (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) :
    S.levelArc F₂ φ' b m l ⊆
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) := by
  rw [← F₂.eq_of_mem_discs (h.disc_mem_discs hm)
    (h.point_mem_disc hm (S.level_mem_slidStrip hl))]
  exact connectedComponentIn_mono _ inter_subset_left

/-- Above the level the segment does not lie below the arc. -/
theorem point_notMem_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) (hx : x ∈ Ioc l 1) :
    S.point b m (5 / 2, x) ∉ S.belowSide F₂ φ' b m l := fun hmem => by
  set A := S.levelArc F₂ φ' b m l
  set Y := S.belowSide F₂ φ' b m l
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  have hl0 := (S.level_mem_Ioc hl).1
  have hl1 : l < 1 := (S.level_mem_Ioc hl).2.trans_lt (by linarith [(S.top_mem_Ioo b).2])
  have hI : Ioc l 1 ⊆ Icc 0 1 := fun y hy => ⟨(hl0.trans hy.1).le, hy.2⟩
  have hYD : Y ⊆ D := h.belowSide_subset hm
  have hY : Y ⊆ discSet P F₂.core F₂.disc \ A := connectedComponentIn_subset _ _
  have hup : (fun y => S.point b m (5 / 2, y)) '' Ioc l 1 ⊆ Y :=
    ((S.isPreconnected_segment hm isPreconnected_Ioc hI).subset_connectedComponentIn
      (mem_image_of_mem _ hx)
      (h.image_segment_subset hplanar hret hm hl hm hI fun y hy _ hyl => absurd hyl hy.1.ne')).trans
      (connectedComponentIn_eq hmem).ge
  have hp := h.point_mem_levelArc (hplanar b) hm hl
  have hD := h.disc_mem_discs hm
  have hpD : S.point b m (5 / 2, l) ∈ D ∩ φ' ⁻¹' {1} :=
    ⟨h.levelArc_subset hm hl hp, (connectedComponentIn_subset _ _ hp).2⟩
  obtain ⟨H, hH, hH0, hHev, -⟩ := h.isTransversal.exists_sideFun h.isSheet hD hpD
  rw [← F₂.component_discSet_inter hD hpD.1 hpD.2] at hH0 hHev
  change ∀ z ∈ D, H z = 0 ↔ z ∈ A at hH0
  have hlI : l ∈ Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have hev : ∀ᶠ y in 𝓝[≠] l, y ∈ Icc (0 : ℝ) 1 →
      H (S.point b m (5 / 2, y)) = (φ' (S.point b m (5 / 2, y))).im := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 ?_)
    exact (tendsto_nhdsWithin_iff.2 ⟨((S.continuousOn_point hm).comp (by fun_prop)
      fun y hy => S.mem_slidStrip hy) l hlI,
      eventually_nhdsWithin_of_forall fun y hy => h.point_mem_disc hm
        (S.mem_slidStrip hy)⟩).eventually (hHev _ hp)
  obtain ⟨s, hs⟩ := (S.isSlideChart b).climbs
  have hcl := h.eventually_climb hs hm hlI hpD.2
  obtain ⟨u, ⟨hu, hu'⟩, huI⟩ := (((hcl.and hev).filter_mono (nhdsGT_le_nhdsNE l)).and
    (Ioc_mem_nhdsGT hl1)).exists
  obtain ⟨v, ⟨hv, hv'⟩, hvI⟩ := (((hcl.and hev).filter_mono (nhdsLT_le_nhdsNE l)).and
    (Ioo_mem_nhdsLT hl0)).exists
  have hvI' : v ∈ Icc (0 : ℝ) 1 := ⟨hvI.1.le, hvI.2.le.trans hl1.le⟩
  have hsu : 0 < s l * H (S.point b m (5 / 2, u)) := by
    rw [hu' (hI huI)]
    nlinarith [hu (hI huI), sub_pos.2 huI.1]
  have hsv : s l * H (S.point b m (5 / 2, v)) < 0 := by
    rw [hv' hvI']
    nlinarith [hv hvI', sub_pos.2 hvI.2]
  obtain ⟨z, hz, hz0⟩ := (isPreconnected_connectedComponentIn (x := S.point b m (5 / 2, 0))
    (F := discSet P F₂.core F₂.disc \ A)).intermediate_value
    (h.point_mem_belowSide hplanar hret hm hl ⟨hvI.1.le, hvI.2⟩) (hup (mem_image_of_mem _ huI))
    (f := fun z => s l * H z) ((continuousOn_const.mul hH).mono hYD) ⟨hsv.le, hsu.le⟩
  exact (hY hz).2 ((hH0 z (hYD hz)).1
    ((mul_eq_zero.1 hz0).resolve_left fun h0 => by simp [h0] at hsu))

/-- The side below an arc reaches no core. -/
theorem core_notMem_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) {y : N}
    {i : Fin F₂.card} (hi : F₂.core i y = 0) : y ∉ S.belowSide F₂ φ' b m l := fun hy => by
  obtain ⟨W, hW, hWs, hWb, hWa, -⟩ := h.exists_preconnected_beyond hm
  have htop := S.top_mem_Ioo b
  have h1 : ((1 : ℝ)) ∈ Ioc l 1 :=
    ⟨(S.level_mem_Ioc hl).2.trans_lt (by linarith [htop.2]), le_rfl⟩
  refine h.point_notMem_belowSide hplanar hret hm hl h1 ?_
  rw [belowSide, connectedComponentIn_eq hy]
  refine hW.subset_connectedComponentIn
    (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
    (hWb ⟨h.belowSide_subset hm hy, i, hi⟩) (fun z hz =>
    ⟨F₂.subset_discSet (h.disc_mem_discs hm) (hWs hz).1, fun hzA =>
      (hWs hz).2 (connectedComponentIn_subset _ _ hzA).2⟩) (hWa (mem_image_of_mem _
        ⟨S.mem_slidStrip ⟨zero_le_one, le_rfl⟩, ?_⟩))
  rw [(S.re_slidRay_of_two_le hm (by norm_num) 1).2]
  linarith [htop.2]

/-- **Below an arc.** Of the segments at `t = 5/2` the side below an arc holds only parts below
the level, on rays that the arc passes. -/
theorem eq_of_point_mem_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hm' : m' ∈ S.slopes b') (hx : x ∈ Icc (0 : ℝ) 1)
    (hmem : S.point b' m' (5 / 2, x) ∈ S.belowSide F₂ φ' b m l) :
    b' = b ∧ x < l ∧ S.point b' m' (5 / 2, l) ∈ S.levelArc F₂ φ' b m l := by
  have hI : Icc x 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hx.1
  obtain ⟨y, hy, hyA⟩ : ∃ y ∈ Icc x 1, S.point b' m' (5 / 2, y) ∈ S.levelArc F₂ φ' b m l := by
    by_contra! hno
    -- else it would reach the strip beyond its copy, so a core
    obtain ⟨W, hW, hWs, -, hWa, y, hyW, j, -, hj⟩ := h.exists_preconnected_beyond hm'
    have hstep := (S.isPreconnected_segment hm' isPreconnected_Icc
      hI).subset_connectedComponentIn (mem_image_of_mem _ (left_mem_Icc.2 hx.2))
      (h.image_segment_subset hplanar hret hm hl hm' hI fun z hz _ _ => hno z hz)
      (mem_image_of_mem _ (right_mem_Icc.2 hx.2))
    rw [← connectedComponentIn_eq hmem] at hstep
    refine h.core_notMem_belowSide hplanar hret hm hl hj ?_
    rw [belowSide, connectedComponentIn_eq hstep]
    refine hW.subset_connectedComponentIn
      (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l) (hWa (mem_image_of_mem _
      ⟨S.mem_slidStrip ⟨zero_le_one, le_rfl⟩, ?_⟩)) (fun z hz =>
        ⟨F₂.subset_discSet (h.disc_mem_discs hm') (hWs hz).1, fun hzA =>
          (hWs hz).2 (connectedComponentIn_subset _ _ hzA).2⟩) hyW
    rw [(S.re_slidRay_of_two_le hm' (by norm_num) 1).2]
    linarith [(S.top_mem_Ioo b').2]
  obtain ⟨hb, rfl⟩ := h.eq_of_point_mem_levelArc hplanar hret hm hl hm' (hI hy) hyA
  refine ⟨hb, lt_of_le_of_ne hy.1 fun hxy => ?_, hyA⟩
  exact (connectedComponentIn_subset _ _ hmem).2 (hxy ▸ hyA)

omit hplanar hret in
/-- What a side below an arc comes to is in it or on the arc. -/
theorem closure_belowSide_subset :
    closure (S.belowSide F₂ φ' b m l) ⊆
      S.belowSide F₂ φ' b m l ∪ S.levelArc F₂ φ' b m l := fun w hw => by
  refine (em (w ∈ S.levelArc F₂ φ' b m l)).elim .inr fun hwA => .inl ?_
  have hwd : w ∈ discSet P F₂.core F₂.disc := closure_minimal
    ((connectedComponentIn_subset _ _).trans sdiff_subset) F₂.isCompact_discSet.isClosed hw
  obtain ⟨v, hv, hvY⟩ := mem_closure_iff_nhds.1 hw _
    (Frame.eventually_mem_component_discSet h.isClosed_levelArc (S.point b m (5 / 2, 0))
      (⟨hwd, hwA⟩ : w ∈ discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l))
  exact (hv (connectedComponentIn_subset _ _ hvY).1).1 hvY

/-- An arc at a level meets the side below another only if it lies lower on the same core. -/
theorem eq_of_levelArc_inter_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hm' : m' ∈ S.slopes b') (hl' : l' ∈ S.levels b')
    (hne : (S.levelArc F₂ φ' b' m' l' ∩ S.belowSide F₂ φ' b m l).Nonempty) :
    b' = b ∧ l' < l := by
  obtain ⟨w, hwA, hwY⟩ := hne
  have hp := h.point_mem_levelArc (hplanar b') hm' hl'
  have hsub : S.levelArc F₂ φ' b' m' l' ⊆
      discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l := fun z hz =>
    ⟨(connectedComponentIn_subset _ _ hz).1,
      fun hzA => (connectedComponentIn_subset _ _ hwY).2 <| by
      rw [levelArc, connectedComponentIn_eq hzA, ← connectedComponentIn_eq hz]
      exact hwA⟩
  obtain ⟨hb, hlt, -⟩ := h.eq_of_point_mem_belowSide hplanar hret hm hl hm'
    (S.level_mem_slidStrip (m := m') hl').2 (by
      rw [belowSide, connectedComponentIn_eq hwY]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hwA hsub hp)
  exact ⟨hb, hlt⟩

/-- The sides below two arcs at one level are disjoint, also in their closures. -/
theorem disjoint_closure_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hm' : m' ∈ S.slopes b) (hne : S.point b m' (5 / 2, l) ∉ S.levelArc F₂ φ' b m l) :
    Disjoint (closure (S.belowSide F₂ φ' b m l)) (closure (S.belowSide F₂ φ' b m' l)) := by
  have hp' := h.point_mem_levelArc (hplanar b) hm' hl
  set A := S.levelArc F₂ φ' b m l
  set A' := S.levelArc F₂ φ' b m' l
  set Y := S.belowSide F₂ φ' b m l
  set Y' := S.belowSide F₂ φ' b m' l
  have hAA : Disjoint A A' := disjoint_left.2 fun z hz hz' => hne <| by
    show S.point b m' (5 / 2, l) ∈ S.levelArc F₂ φ' b m l
    rw [levelArc, connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']
    exact hp'
  have hAY : ∀ {n n' : ℝ}, n ∈ S.slopes b → n' ∈ S.slopes b →
      Disjoint (S.levelArc F₂ φ' b n l) (S.belowSide F₂ φ' b n' l) := fun hn hn' =>
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne' =>
      (h.eq_of_levelArc_inter_belowSide hplanar hret hn' hl hn hl hne').2.ne rfl)
  have hYY : Disjoint Y Y' := disjoint_left.2 fun w hw hw' => by
    have hp := h.point_mem_levelArc (hplanar b) hm hl
    have hsub : Y ⊆ Y' := by
      rw [show Y' = connectedComponentIn (discSet P F₂.core F₂.disc \ A') w from
        connectedComponentIn_eq hw']
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hw fun v hv =>
        ⟨(connectedComponentIn_subset _ _ hv).1, fun hvA => (hAY hm' hm).le_bot ⟨hvA, hv⟩⟩
    -- the point of the first arc would be on the second side
    obtain ⟨hl0, -⟩ := S.level_mem_Ioc hl
    have hl1 := (S.level_mem_slidStrip (m := m) hl).2.2
    have hcl : S.point b m (5 / 2, l) ∈ closure Y' := by
      have hc : ContinuousWithinAt (fun y => S.point b m (5 / 2, y)) (Ico 0 l) l :=
        (((S.continuousOn_point hm).comp (by fun_prop) fun y hy => S.mem_slidStrip
          ⟨hy.1, hy.2.trans hl1⟩) l (right_mem_Icc.2 hl0.le)).mono Ico_subset_Icc_self
      refine hc.mem_closure (by rw [closure_Ico hl0.ne]; exact right_mem_Icc.2 hl0.le) fun y hy =>
        hsub (h.point_mem_belowSide hplanar hret hm hl hy)
    rcases h.closure_belowSide_subset hcl with hY' | hA'
    exacts [(hAY hm hm').le_bot ⟨hp, hY'⟩, hAA.le_bot ⟨hp, hA'⟩]
  refine Disjoint.mono h.closure_belowSide_subset h.closure_belowSide_subset ?_
  exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hYY, (hAY hm' hm).symm⟩,
    disjoint_union_right.2 ⟨hAY hm hm', hAA⟩⟩

/-- A line below a level lies below its arc. -/
theorem openPiece_subset_belowSide (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) (hx : 0 < x)
    (hxl : x < l) :
    F₂.openPiece φ' (S.point b m (5 / 2, x)) ⊆ S.belowSide F₂ φ' b m l := fun w hw => by
  rw [belowSide, connectedComponentIn_eq (h.point_mem_belowSide hplanar hret hm hl ⟨hx.le, hxl⟩)]
  have hmem : S.point b m (5 / 2, x) ∈ F₂.openPiece φ' (S.point b m (5 / 2, x)) :=
    Frame.mem_openPiece (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  exact (F₂.isPreconnected_openPiece φ' _).subset_connectedComponentIn
    (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l) hmem (fun v hv =>
      ⟨(F₂.openPiece_subset φ' _ hv).1, fun hvA =>
      Piece.ne_one_of_mem_openCut (F₂.openPiece_subset φ' _ hv).2
        (connectedComponentIn_subset _ _ hvA).2⟩) hw

/-- **Lines of different gaps or cores are different.** -/
theorem eq_of_point_mem_openPiece (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b')
    (hx : x ∈ Ioo 0 (S.top b)) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hmem : S.point b' m' (5 / 2, x') ∈ F₂.openPiece φ' (S.point b m (5 / 2, x))) :
    b' = b ∧ ∀ l ∈ S.levels b, x < l ↔ x' < l := by
  have htop := (S.isSlideChart b).top_mem.1
  obtain ⟨rfl, -, -⟩ := h.eq_of_point_mem_belowSide hplanar hret hm htop hm' hx'
    (h.openPiece_subset_belowSide hplanar hret hm htop hx.1 hx.2 hmem)
  have hx'0 : 0 < x' := hx'.1.lt_of_ne fun h0 => by
    have hpos := Piece.pos_of_mem_openCut (F₂.openPiece_subset φ' _ hmem).2
    rw [← h0, (S.height_point_nonneg hm' (S.mem_slidStrip ⟨le_rfl, zero_le_one⟩)).2.2 rfl] at hpos
    exact lt_irrefl _ hpos
  have hxI : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b').2]⟩
  refine ⟨rfl, fun l hl => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · exact (h.eq_of_point_mem_belowSide hplanar hret hm hl hm' hx'
      (h.openPiece_subset_belowSide hplanar hret hm hl hx.1 hlt hmem)).2.1
  · refine (h.eq_of_point_mem_belowSide hplanar hret hm' hl hm hxI
      (h.openPiece_subset_belowSide hplanar hret hm' hl hx'0 hlt ?_)).2.1
    rw [Frame.openPiece_eq hmem]
    exact Frame.mem_openPiece (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)

omit hret in
/-- Where an arc passes two rays, the lines below it there are one. -/
theorem point_mem_openPiece_of_mem_levelArc (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b)
    (hl : l ∈ S.levels b) (hx : 0 < x) (hxl : x < l) (hgap : ∀ y ∈ S.levels b, y ∉ Ico x l)
    (hA : S.point b m' (5 / 2, l) ∈ S.levelArc F₂ φ' b m l) :
    S.point b m' (5 / 2, x) ∈ F₂.openPiece φ' (S.point b m (5 / 2, x)) := by
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  have hD := h.disc_mem_discs hm
  have hp := h.point_mem_levelArc (hplanar b) hm hl
  have hl1 : l ≤ 1 := (S.level_mem_slidStrip (m := m) hl).2.2
  have hlI : l ∈ Icc (0 : ℝ) 1 := ⟨(hx.trans hxl).le, hl1⟩
  have hx1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, hxl.le.trans hl1⟩
  have hline : ∀ {n}, n ∈ S.slopes b → ∀ y ∈ Ico x l,
      S.point b n (5 / 2, y) ∈ F₂.openPiece φ' (S.point b n (5 / 2, x)) := fun hn y hy =>
    h.point_mem_openPiece hn hx1 ⟨hx.trans_le hy.1, hy.2.le.trans hl1⟩ fun u hu hul =>
      hgap u hul (by rw [uIcc_of_le hy.1] at hu; exact ⟨hu.1, hu.2.trans_lt hy.2⟩)
  obtain ⟨s, hs⟩ := (S.isSlideChart b).climbs
  have hside : ∀ {n}, n ∈ S.slopes b → φ' (S.point b n (5 / 2, l)) = 1 →
      ∀ᶠ y in 𝓝[<] l, y ∈ Ico x l ∧ 0 < -s l * (φ' (S.point b n (5 / 2, y))).im := fun hn h1 => by
    filter_upwards [(h.eventually_climb hs hn hlI h1).filter_mono (nhdsLT_le_nhdsNE l),
      Ico_mem_nhdsLT hxl] with y hy hyI
    have := hy ⟨hx.le.trans hyI.1, hyI.2.le.trans hl1⟩
    exact ⟨hyI, by nlinarith [sub_pos.2 hyI.2]⟩
  have htend : ∀ {n}, n ∈ S.slopes b →
      Tendsto (fun y => S.point b n (5 / 2, y)) (𝓝[<] l) (𝓝 (S.point b n (5 / 2, l))) := fun hn =>
    (((S.continuousOn_point hn).comp (by fun_prop) fun y hy => S.mem_slidStrip hy) l
      hlI).tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset
        (Ioo_mem_nhdsLT (hx.trans hxl)) fun y hy => ⟨hy.1.le, hy.2.le.trans hl1⟩))
  have hAd : ∀ z ∈ S.levelArc F₂ φ' b m l, z ∈ D ∩ φ' ⁻¹' {1} := fun z hz =>
    ⟨h.levelArc_subset hm hl hz, (connectedComponentIn_subset _ _ hz).2⟩
  set K := F₂.openPiece φ' (S.point b m (5 / 2, x))
  have hK : K ⊆ connectedComponentIn (D \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x)) := fun w hw =>
    (F₂.isPreconnected_openPiece φ' _).subset_connectedComponentIn (F := D \ φ' ⁻¹' {1})
      (Frame.mem_openPiece (h.point_mem_openCut hm hx1 fun hxL => hgap x hxL ⟨le_rfl, hxl⟩))
      (fun v hv => ⟨(F₂.eq_of_mem_discs hD (h.point_mem_disc hm (S.mem_slidStrip
        ⟨hx.le, hx1.2⟩))).le ((F₂.isPreconnected_openPiece φ' _).subset_connectedComponentIn
          (Frame.mem_openPiece (h.point_mem_openCut hm hx1 fun hxL => hgap x hxL ⟨le_rfl, hxl⟩))
          (fun u hu => (F₂.openPiece_subset φ' _ hu).1) hv),
        Piece.ne_one_of_mem_openCut (F₂.openPiece_subset φ' _ hv).2⟩) hw
  have hs0 : -s l ≠ 0 := fun h0 => by
    obtain ⟨y, -, hy⟩ := (hside hm (hAd _ hp).2).exists
    simp [h0] at hy
  obtain ⟨hev, -⟩ := h.isTransversal.eventually_mem_side h.isSheet hD (hAd _ hp) hs0
    ((htend hm).frequently ((hside hm (hAd _ hp).2).mono fun y hy =>
      (⟨hK (hline hm y hy.1), hy.2⟩ : S.point b m (5 / 2, y) ∈ _ ∧ _)).frequently)
    ((F₂.component_discSet_inter hD (hAd _ hp).1 (hAd _ hp).2).le hA)
  obtain ⟨y, ⟨⟨hyI, hys⟩, hyev⟩, hyD⟩ := (((hside hm' (hAd _ hA).2).and
    ((htend hm').eventually hev)).and
      ((htend hm').eventually (F₂.eventually_mem_of_mem_discs hD (hAd _ hA).1))).exists
  have hy0 := h.point_mem_openCut hm' ⟨hx.trans_le hyI.1, hyI.2.le.trans hl1⟩ fun hyl =>
    hgap y hyl hyI
  have hmem := h.isTransversal.mem_openPiece_of_mem_component h.isSheet hD
    (Piece.pos_of_mem_openCut (h.point_mem_openCut hm hx1 fun hxL => hgap x hxL ⟨le_rfl, hxl⟩).2)
    (Piece.pos_of_mem_openCut hy0.2) (hyev (hyD hy0.1) hys)
  show S.point b m' (5 / 2, x) ∈ F₂.openPiece φ' (S.point b m (5 / 2, x))
  rw [← Frame.openPiece_eq hmem, Frame.openPiece_eq (hline hm' y hyI)]
  exact Frame.mem_openPiece (h.point_mem_openCut hm' hx1 fun hxL => hgap x hxL ⟨le_rfl, hxl⟩)

omit hret in
/-- The line below a level reaches the whole arc. -/
theorem levelArc_subset_closure (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) (hx : 0 < x)
    (hxl : x < l) (hgap : ∀ y ∈ S.levels b, y ∉ Ico x l) :
    S.levelArc F₂ φ' b m l ⊆ closure (F₂.openPiece φ' (S.point b m (5 / 2, x))) :=
  h.isTransversal.component_subset_closure_openPiece h.isSheet
    (h.point_mem_closure_openPiece hm hl hx hxl hgap)
    (connectedComponentIn_subset _ _ (h.point_mem_levelArc (hplanar b) hm hl)).2

/-- An arc at a level meets the bottoms of the inner strips only at one value of `re`, on its
core, and there it is on its own ray. -/
theorem exists_bottomEnd (hl : l ∈ S.levels b) :
    ∃ y ∈ Icc 1 (S.reach b), ∀ m ∈ S.slopes b,
      (∀ t, (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m → (slidRay (S.shift b) m (t, 0)).1.re = y →
        S.point b m (t, 0) ∈ S.levelArc F₂ φ' b m l) ∧
      ∀ b', ∀ m' ∈ S.slopes b', ∀ t ≤ (5 / 2 : ℝ), (t, (0 : ℝ)) ∈ slidStrip (S.shape b') m' →
        S.point b' m' (t, 0) ∈ S.levelArc F₂ φ' b m l →
        b' = b ∧ (slidRay (S.shift b') m' (t, 0)).1.re = y := by
  obtain ⟨y, hy, hend⟩ := h.exists_levelEnd (hplanar := hplanar) hl
  refine ⟨y, hy, fun m hm => ⟨fun t hst hre => ?_, fun b' m' hm' t ht hst hmem => ?_⟩⟩
  · obtain ⟨t', -, -, hre', hmem'⟩ := hend m hm
    rcases lt_trichotomy t t' with hlt | rfl | hlt
    · exact absurd (hre'.trans hre.symm) ((S.isSlideChart b).re_slidRay_lt hm hlt).ne
    · exact hmem'
    · exact absurd (hre.trans hre'.symm) ((S.isSlideChart b).re_slidRay_lt hm hlt).ne
  have hW : S.point b' m' (t, 0) ∈ S.innerStrip b' m' := ⟨_, ⟨hst, ht⟩, rfl⟩
  obtain ⟨rfl, hpA, -⟩ := h.exists_param_innerStrip hplanar hret hm hl hm' ⟨hmem, hW⟩
  obtain ⟨t', ht', hst', hre, hmem'⟩ := hend m' hm'
  have hmem'' : S.point b' m' (t', 0) ∈ S.levelArc F₂ φ' b' m l := by
    rw [levelArc, connectedComponentIn_eq hpA]
    exact hmem'
  have heq := h.levelArc_inter_innerStrip_subsingleton hplanar hret hm hl hm'
    ⟨⟨hmem, hW⟩, (S.height_point_nonneg hm' hst).2.2 rfl⟩
    ⟨⟨hmem'', _, ⟨hst', ht'⟩, rfl⟩, (S.height_point_nonneg hm' hst').2.2 rfl⟩
  rw [(eq_of_point_eq hm' hst hm' hst' heq).2.2]
  exact ⟨rfl, hre⟩

/-- Left of that value the bottom of the strip of the arc lies below it, at it on it, right of it
and on other cores neither below nor on it. -/
theorem exists_bottomSides (hl : l ∈ S.levels b) :
    ∃ y ∈ Icc 1 (S.reach b), ∀ m ∈ S.slopes b,
      (∀ t ≤ (5 / 2 : ℝ), (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m →
        (slidRay (S.shift b) m (t, 0)).1.re < y →
        S.point b m (t, 0) ∈ S.belowSide F₂ φ' b m l) ∧
      (∀ t, (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m → (slidRay (S.shift b) m (t, 0)).1.re = y →
        S.point b m (t, 0) ∈ S.levelArc F₂ φ' b m l) ∧
      ∀ b', ∀ m' ∈ S.slopes b', ∀ t ≤ (5 / 2 : ℝ), (t, (0 : ℝ)) ∈ slidStrip (S.shape b') m' →
        (b' = b → y < (slidRay (S.shift b') m' (t, 0)).1.re) →
        S.point b' m' (t, 0) ∉ S.belowSide F₂ φ' b m l ∪ S.levelArc F₂ φ' b m l := by
  obtain ⟨y, hy, hend⟩ := h.exists_bottomEnd hplanar hret hl
  refine ⟨y, hy, fun m hm => ⟨fun t ht hst hlt => ?_, (hend m hm).1,
    fun b' m' hm' t ht hst hgt hmem => ?_⟩⟩
  · have he := S.isSlideChart b
    have hI : Icc t (5 / 2) ×ˢ {(0 : ℝ)} ⊆ slidStrip (S.shape b) m := fun q hq =>
      ⟨⟨hst.1.1.trans hq.1.1, hq.1.2.trans (by norm_num)⟩,
        by rw [show q.2 = 0 from hq.2]; exact ⟨le_rfl, zero_le_one⟩⟩
    refine ((isPreconnected_Icc.prod isPreconnected_singleton).image (S.point b m)
      ((S.continuousOn_point hm).mono hI)).subset_connectedComponentIn
      (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
      (mem_image_of_mem _ (show ((5 / 2 : ℝ), (0 : ℝ)) ∈ Icc t (5 / 2) ×ˢ {(0 : ℝ)} from
        ⟨right_mem_Icc.2 ht, rfl⟩)) ?_
      (mem_image_of_mem _ (show (t, (0 : ℝ)) ∈ Icc t (5 / 2) ×ˢ {(0 : ℝ)} from
        ⟨left_mem_Icc.2 ht, rfl⟩))
    rintro _ ⟨⟨u, z⟩, hq, rfl⟩
    obtain rfl : z = 0 := hq.2
    refine ⟨h.point_mem hm (hI hq), fun hA => ?_⟩
    have hre := ((hend m hm).2 b m hm u hq.1.2 (hI hq) hA).2
    rcases hq.1.1.eq_or_lt with rfl | htu
    · exact hlt.ne hre
    · exact ((he.re_slidRay_lt hm htu).trans hlt).ne hre
  · have he := S.isSlideChart b'
    set t₁ := ‖S.shape b' ⟨-m', 1⟩‖⁻¹
    have hst₁ : (t₁, (0 : ℝ)) ∈ slidStrip (S.shape b') m' :=
      ⟨⟨le_rfl, hst.1.1.trans hst.1.2⟩, hst.2⟩
    have hI : Icc t₁ t ×ˢ {(0 : ℝ)} ⊆ slidStrip (S.shape b') m' := fun q hq =>
      ⟨⟨hq.1.1, hq.1.2.trans hst.1.2⟩,
        by rw [show q.2 = 0 from hq.2]; exact ⟨le_rfl, zero_le_one⟩⟩
    have hclear : ∀ u ∈ Icc t₁ t, S.point b' m' (u, 0) ∉ S.levelArc F₂ φ' b m l := by
      intro u hu hA
      obtain ⟨hb, hre⟩ := (hend m hm).2 b' m' hm' u (hu.2.trans ht) (hI ⟨hu, rfl⟩) hA
      rcases hu.2.eq_or_lt with rfl | hut
      · exact (hgt hb).ne' hre
      · exact ((hgt hb).trans (he.re_slidRay_lt hm' hut)).ne' hre
    rcases hmem with hmem | hmem
    swap
    · exact hclear t (right_mem_Icc.2 hst.1.1) hmem
    have hstart : S.point b' m' (t₁, 0) ∈ S.belowSide F₂ φ' b m l := by
      rw [belowSide, connectedComponentIn_eq hmem]
      refine ((isPreconnected_Icc.prod isPreconnected_singleton).image (S.point b' m')
        ((S.continuousOn_point hm').mono hI)).subset_connectedComponentIn
        (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
        (mem_image_of_mem _ ⟨right_mem_Icc.2 hst.1.1, rfl⟩) ?_
        (mem_image_of_mem _ ⟨left_mem_Icc.2 hst.1.1, rfl⟩)
      rintro _ ⟨⟨u, z⟩, hq, rfl⟩
      obtain rfl : z = 0 := hq.2
      exact ⟨h.point_mem hm' (hI hq), hclear u hq.1⟩
    -- which is in one part with a core
    obtain ⟨W, hW, hWs, -, hWa, w, hwW, j, -, hj⟩ := h.exists_preconnected_beyond hm'
    refine h.core_notMem_belowSide hplanar hret hm hl hj ?_
    rw [belowSide, connectedComponentIn_eq hstart]
    exact hW.subset_connectedComponentIn
      (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
      (hWa (mem_image_of_mem _ ⟨hst₁, he.lt_of_eq_norm_inv hm' hst.2⟩))
      (fun z hz => ⟨F₂.subset_discSet (h.disc_mem_discs hm') (hWs hz).1, fun hzA =>
        (hWs hz).2 (connectedComponentIn_subset _ _ hzA).2⟩) hwW

end IsSlid

end Frame.Slides

end Canon.Sutured

end

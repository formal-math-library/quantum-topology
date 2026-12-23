import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.EndPatch
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PocketColumn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SegmentEnds

/-!
# Pieces free of lines after the slides

A negative piece that comes to a segment at `t = 5/2` up to the top level has a line on it. So
every pocket of a piece free of lines meets the discs: else an end of it would be the straight side
of a clean half disc or bigon of the slid frame, which reaches such a segment. If no column is
negative on all its lines, pieces free of lines then have no pockets at all: a smallest pocket
inside would be that of a line, and the segment across the box at its height would bring the whole
column into the pocket.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_point_mem_openPiece`
* `Canon.Sutured.Frame.Slides.IsSlid.not_disjoint_of_isPocket`
* `Canon.Sutured.Frame.Slides.IsSlid.not_isPocket_of_notMem_line`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

omit [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- A negative piece whose closure comes to a segment at `t = 5/2` at most at the top level has a
line there. -/
theorem IsSlid.exists_point_mem_openPiece (h : S.IsSlid F₂ G σ ψ φ) {z : N} {s τ : ℝ} {R : Set N}
    (hR : F₂.IsPocket φ z s τ R) {b : S.Index} {m : ℝ} (hm : m ∈ S.slopes b) {l : ℝ}
    (hl : l ∈ Icc 0 (S.top b))
    (hmem : S.point b m (5 / 2, l) ∈ closure (F₂.openPiece φ z)) :
    ∃ x ∈ Ioo 0 (S.top b), x ∉ S.levels b ∧ S.point b m (5 / 2, x) ∈ F₂.openPiece φ z := by
  have he := S.isSlideChart b
  obtain ⟨htop0, htop1⟩ := S.top_mem_Ioo b
  obtain ⟨hpos, h1, -⟩ := he.norm_ray_mem (m := m)
  set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  have hq := S.mem_slidStrip (b := b) (m := m) ⟨hl.1, by linarith [hl.2]⟩
  obtain ⟨y, hy, hyK⟩ := mem_closure_iff_nhds.1 hmem _
    (h.eventually_eq_point hm hq (show (5 / 2 : ℝ) < 3 by norm_num)
      (show l < 1 by linarith [hl.2]) (V := Ioo 2 3 ×ˢ univ)
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by norm_num, trivial⟩))
  obtain ⟨hyS, hyU⟩ := F₂.openPiece_subset φ z hyK
  obtain ⟨⟨t, x⟩, ⟨hst, ht, -⟩, rfl⟩ := hy hyS
  have hx0 : 0 < x := hst.2.1.lt_of_ne fun h0 =>
    (Piece.pos_of_mem_openCut hyU).ne' ((S.height_point_nonneg hm hst).2.2 h0.symm)
  have hxl : x ∉ S.levels b := fun hxl =>
    Piece.ne_one_of_mem_openCut hyU ((S.mem_levels_of_two_le hm hst ht.1.le).2 hxl)
  -- horizontal segments off the sheet lie in the piece
  have hpath : ∀ u ∈ Icc t₁ 3, (∀ u' ∈ uIcc t u, φ (S.point b m (u', x)) ≠ 1) →
      S.point b m (u, x) ∈ F₂.openPiece φ z := by
    intro u hu hoff
    have hsub : uIcc t u ×ˢ {x} ⊆ slidStrip (S.shape b) m := by
      rintro ⟨u', x'⟩ ⟨hu', rfl⟩
      exact ⟨uIcc_subset_Icc hst.1 hu hu', hst.2⟩
    rw [← openPiece_eq hyK]
    refine ((isPreconnected_uIcc.prod isPreconnected_singleton).image _
      ((S.continuousOn_point hm).mono hsub)).subset_connectedComponentIn
      (mem_image_of_mem _ (show (t, x) ∈ uIcc t u ×ˢ {x} from ⟨left_mem_uIcc, rfl⟩)) ?_
      (mem_image_of_mem _ (show (u, x) ∈ uIcc t u ×ˢ {x} from ⟨right_mem_uIcc, rfl⟩))
    rintro _ ⟨⟨u', x'⟩, hq', rfl⟩
    obtain rfl : x' = x := hq'.2
    obtain ⟨h0, hzero⟩ := S.height_point_nonneg hm (hsub hq')
    exact ⟨h.point_mem hm (hsub hq'), Piece.mem_openCut
      (h0.lt_of_ne fun he' => hx0.ne' (hzero.1 he'.symm)) (hoff u' hq'.1)⟩
  rcases lt_or_ge x (S.top b) with hxt | hxt
  · refine ⟨x, ⟨hx0, hxt⟩, hxl, hpath _ ⟨by linarith, by norm_num⟩ fun u hu h1' => hxl ?_⟩
    obtain ⟨hlo, hhi⟩ := uIcc_subset_Icc (Ioo_subset_Icc_self ht)
      (show (5 / 2 : ℝ) ∈ Icc 2 3 by norm_num) hu
    exact (S.mem_levels_of_two_le hm (show (u, x) ∈ slidStrip (S.shape b) m from
      ⟨⟨by linarith, hhi⟩, hst.2⟩) hlo).1 h1'
  -- above the top level the piece would reach the core
  exfalso
  have hxt' : S.top b < x := hxt.lt_of_ne fun e => hxl (e ▸ he.top_mem.1)
  have hcore : S.point b m (t₁, x) ∈ F₂.openPiece φ z :=
    hpath _ ⟨le_rfl, by linarith⟩ fun u hu =>
      h.ne_one_of_lt hm (⟨uIcc_subset_Icc hst.1 ⟨le_rfl, by linarith⟩ hu, hst.2⟩ :
        (u, x) ∈ slidStrip (S.shape b) m) ((he.top_arc_le _).trans_lt hxt')
  have hst₁ : (t₁, x) ∈ slidStrip (S.shape b) m := ⟨⟨le_rfl, by linarith⟩, hst.2⟩
  obtain ⟨j, -, -, hzero, -⟩ := h.box b _ (he.slidRay_mem hm hst₁).1 hst.2.1
  refine (hR.core_neg_of_mem_closure_piece h.isTransversal h.isSheet.contMDiff.continuous
    (subset_closure hcore) j).ne (hzero.2 ?_)
  show ‖S.shape b ((slidRay (S.shift b) m (t₁, x)).1 - S.shift b x)‖ = 1
  rw [show (slidRay (S.shift b) m (t₁, x)).1 - S.shift b x = t₁ • (⟨-m, 1⟩ : ℂ) from
    Complex.ext (by
      simp [slidRay, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]
      ring) (by simp [slidRay]), map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_cancel₀ (inv_pos.1 hpos).ne']

/-- **Every pocket of a piece free of lines meets the discs**: else an end of it would be the
straight side of a clean half disc or bigon, which passes a segment at `t = 5/2`. -/
theorem IsSlid.not_disjoint_of_isPocket (h : S.IsSlid F₂ G σ ψ φ) (hleast : F.IsLeast φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hn : P.HasNormalRim φ)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hslopes : ∀ b, (S.slopes b).Nonempty)
    (hcollar : ∀ b, ∃ m₀ H, F.IsSquareCollar φ (S.baseSquare b)
      (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
      (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
    {y : N}
    (hoff : ∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ y)
    (s τ : ℝ) (R : Set N) (hR : F₂.IsPocket φ y s τ R) :
    ¬ Disjoint R (discSet P F₂.core F₂.disc) := fun hd => by
  have hφ := h.isSheet
  have hpos := h.isTransversal
  -- the piece comes to no segment at `t = 5/2` up to the top level
  have hfree : ∀ b, ∀ m ∈ S.slopes b, ∀ l ∈ Icc 0 (S.top b),
      S.point b m (5 / 2, l) ∉ closure (F₂.openPiece φ y) := fun b m hm₁ l hl hmem => by
    obtain ⟨x, hx, hxl, hxy⟩ := h.exists_point_mem_openPiece hR hm₁ hl hmem
    exact hoff b m hm₁ x hx hxl hxy
  obtain ⟨n, arc, part, hcover, hconn, hDeq, hinter, hdis, hmap, -⟩ :=
    hR.exists_outer_parts hφ hpos
  have A : F₂.HasOuterParts φ y arc part :=
    ⟨hcover, fun j => (hconn j).1, fun j => (hconn j).2.1, hDeq, hinter, hdis, hmap⟩
  obtain ⟨u, v, -, -, hu, -⟩ := hR.exists_ends hφ hpos A hN hn hP hne hE hm hinc hchild
  rcases hu with ⟨j, -, honly⟩ | ⟨g, hg, rfl, hgE, hgneg, hgK, hlow, hgint, hgR, -, -⟩
  · -- an arc alone at its patch
    obtain ⟨x, hx⟩ := (A.isConnected_arc j).nonempty
    obtain ⟨f, hf, -, hfU⟩ := hR.exists_halfDisc hφ hpos hd A hm hinc hx fun k => honly x hx k
    obtain ⟨b, m, hm₁, l, hl, hmem⟩ :=
      h.exists_level_mem_of_halfDisc hleast hφ hm hslopes hcollar hN hP hne hE hf
    exact hfree b m hm₁ l ⟨((S.isSlideChart b).top_mem.2 l hl).1.le,
      ((S.isSlideChart b).top_mem.2 l hl).2.1⟩ (A.arc_subset_closure j (hfU.le hmem))
  · -- a bigon in the edge, clean of the discs
    have hclean : g '' closedBall 0 1 ∩ discSet P F₂.core F₂.disc =
        g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
      refine Subset.antisymm (fun v hv => hgK.le ⟨hv.1, ?_⟩) fun v hv => ⟨(hgK.ge hv).1, ?_⟩
      · exact hR.mem_closure_piece_of_mem_discSet hφ hpos hd (hgR hv.1) hv.2
      · exact closure_minimal (fun w hw => (F₂.openPiece_subset φ y hw).1)
          F₂.isCompact_discSet.isClosed (hgK.ge hv).2
    obtain ⟨b, m, hm₁, hmem⟩ := h.exists_bottom_mem_of_rimBigon hleast hφ hm hslopes
      hcollar hg hgE hgneg hclean (mapsTo_iff_image_subset.2 hlow) hgint
    exact hfree b m hm₁ 0 ⟨le_rfl, (S.top_mem_Ioo b).1.le⟩ (hgK.ge hmem).2

/-- **No piece free of lines is negative**, if none has a pocket without discs and no column is
negative on all its lines. -/
theorem IsSlid.not_isPocket_of_notMem_line (h : S.IsSlid F₂ G σ ψ φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hlit : ∀ y, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ y) →
      ∀ (s τ : ℝ) (R : Set N), F₂.IsPocket φ y s τ R →
        ¬ Disjoint R (discSet P F₂.core F₂.disc))
    (hcol : ∀ (b : S.Index) (x₀ hi : ℝ),
      0 < x₀ ∧ x₀ < hi ∧ hi ∈ S.levels b ∧ (∀ x ∈ S.levels b, x ∉ Ico x₀ hi) →
      ∃ m ∈ S.slopes b, ∀ (s τ : ℝ) (R : Set N),
        ¬ F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R)
    {z : N}
    (hoff : ∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ z)
    (s τ : ℝ) (R : Set N) : ¬ F₂.IsPocket φ z s τ R := fun hR => by
  have hφ := h.isSheet
  have hpos := h.isTransversal
  have hφc := hφ.contMDiff.continuous
  obtain ⟨y, s', τ', R', hR', hd, -, hy⟩ := hpos.exists_minimal_pocket hφ hN hm hE hchild hR
  -- the smallest pocket is that of a line in the pocket
  obtain ⟨b, m₀, hm₀, x, hx, hxl, hxy⟩ : ∃ b, ∃ m₀ ∈ S.slopes b, ∃ x ∈ Ioo 0 (S.top b),
      x ∉ S.levels b ∧ S.point b m₀ (5 / 2, x) ∈ F₂.openPiece φ y := by
    by_contra! hno
    exact hlit y hno s' τ' R' hR' hd
  replace hy : F₂.openPiece φ y ⊆ R :=
    hy.resolve_left fun hyz => hoff b m₀ hm₀ x hx hxl (hyz ▸ hxy)
  -- the lines of its column lie in the pocket and so are negative
  have hcolumn : ∀ m ∈ S.slopes b, ∃ (s τ : ℝ) (R : Set N),
      F₂.IsPocket φ (S.point b m (5 / 2, x)) s τ R := by
    intro m hmem
    set v := S.point b m (5 / 2, x)
    have hvR : v ∈ R := h.point_mem_pocket hmem hm₀ hx hxl hR
      (fun n hn => hoff b n hn x hx hxl) (hy hxy)
    have hvT : v ∈ discSet P F₂.core F₂.disc ∩ P.openCut φ :=
      ⟨h.point_mem hmem (S.mem_slidStrip ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩),
        (hR.subset hvR).1⟩
    have hvR' : F₂.openPiece φ v ⊆ R := hR.subset_of_isPreconnected hφc
      (F₂.isPreconnected_openPiece φ v) (fun w hw => (F₂.openPiece_subset φ v hw).2)
      (disjoint_left.2 fun w hw hw' => (hR.subset hvR).2 (by
        rw [← openPiece_eq hw', openPiece_eq hw]
        exact mem_openPiece hvT)) ⟨v, mem_openPiece hvT, hvR⟩
    exact hpos.exists_pocket hφ hN hm hE hchild hvT
      (fun i => (hR.disjoint_core hφ hpos i).mono hvR' fun w (hw : F₂.core i w = 0) => hw.ge)
      (((hR.eventually_cutSign_pos hφ hpos).mono fun δ hδ w hw h0 e => by
        simpa [e] using hδ w (hvR' hw) h0).frequently)
  -- the gap of the line
  have hne : ((S.levels b).filter (x ≤ ·)).Nonempty :=
    ⟨S.top b, Finset.mem_filter.2 ⟨(S.isSlideChart b).top_mem.1, hx.2.le⟩⟩
  obtain ⟨hhi, hxhi⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  obtain ⟨m, hmem, hnot⟩ := hcol b x _ ⟨hx.1, hxhi.lt_of_ne fun e => hxl (e ▸ hhi), hhi,
    fun l hl hlI => hlI.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hl, hlI.1⟩))⟩
  obtain ⟨s'', τ'', R'', hR''⟩ := hcolumn m hmem
  exact hnot s'' τ'' R'' hR''

end Canon.Sutured.Frame.Slides

end

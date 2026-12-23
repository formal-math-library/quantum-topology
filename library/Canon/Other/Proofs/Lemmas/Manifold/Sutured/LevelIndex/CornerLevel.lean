import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerClean
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerMove
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerSheet

/-!
# A cornered cut is a cut level

At all small widths a level in position is in position for the cornered cut: it meets the parts
in bordered regions and the sheets in circles and arcs, crosses the sutures of each pattern evenly
and has neither bigons nor trivial seams. So the step lemma applies to it.

Original definition: the step in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.Piece.IsLevelPosition.exists_isCutLevel`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ} {C : CutCollar P φ} {B : C.Bounds} {c ε₁ : ℝ}

/-- **The cornered cut is a cut level.** At all small widths a level in position that is a sphere
partly outside the piece is a cut level of the cornered cut, when the rim has no trivial circle,
the discs among the components of the sheet meet the sutures and the discs of the outer pattern
are clean. -/
theorem IsLevelPosition.exists_isCutLevel (hpos : P.IsLevelPosition φ z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hout : ¬ z ⁻¹' {r} ⊆ P.side) (hφ : P.IsSheet φ)
    (hrim : NoTrivialCircle (P.edge \ P.filled) (P.rim φ))
    (hdisc : ∀ x ∈ P.sheet φ,
      Nonempty (connectedComponentIn (P.sheet φ) x ≃ₜ closedBall (0 : ℂ) 1) →
        (connectedComponentIn (P.sheet φ) x ∩ P.sutures).Nonempty)
    (hC : KeepsLevel C z r) (hε₁ : 0 < ε₁) (hthin : ∀ ε ∈ Ioc 0 ε₁, B.IsThin c ε) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, P.OuterDiscsClean φ c ε →
      IsCutLevel P.pattern (P.cornerCut φ c ε) (z ⁻¹' {r}) := by
  obtain ⟨ε₂, hε₂, htrans⟩ := hpos.exists_transverse_cutHeight hz hφ
  obtain ⟨ε₃, hε₃, hclean⟩ :=
    hpos.exists_trivial_clean_cornerCut hz hφ (hthin ε₁ ⟨hε₁, le_rfl⟩).height_pos
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε hdiscs => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hε
  obtain ⟨h0, h1, h2, h3⟩ := hε
  have hB := hthin ε ⟨h0, h1⟩
  have htr := htrans ε ⟨h0, h2⟩
  set q := P.cornerCut φ c ε
  have hoff : ∀ {b y}, y ∉ (q !b).side → y ∉ seam P.pattern q := fun {b y} h h' => by
    cases b
    exacts [h h'.2.2, h h'.2.1]
  exact
  { isClosed_side := isClosed_cornerCut_side hφ
    union_side := cornerCut_union_side
    edge_subset := fun x (hx : P.height x = 0) => hx.ge
    isClosed_edge := P.isCompact_edge.isClosed
    edge_eq := fun b => Set.ext fun _ => CutCollar.Bounds.IsThin.mem_cornerCut_edge_iff
    hasPlaneCharts_edge := hB.hasPlaneCharts_edge hφ
    isCompact_seam := isCompact_seam_cornerCut hφ c ε
    hasArcs_seam := hB.hasArcs_seam hφ
    sutures_subset := fun b y hy => hy.elim (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨h.1.1, by
      have h' := cornerCut_inter_side.superset h.1.2
      cases b
      exacts [h'.1, h'.2]⟩
    sutures_iff := fun b x hx hn => ⟨fun h =>
      ((cornerCut_sutures_cases h).resolve_right (hoff hn)).1, fun h => Or.inl ⟨h, hx.2⟩⟩
    sutures_seam := fun x hx => hB.cornerCut_sutures_seam hφ hx
    sutures_preconnected := fun b K hK hKc => (hB.cornerCut_preconnected hφ b hK hKc).1
    sutures_circle := fun b x hx => hB.exists_circle_sutures hφ b hx
    filled_subset := fun _ => cornerCut_filled_subset
    isClosed_filled := hB.isClosed_cornerCut_filled hφ
    filled_components := fun b x hx => hB.cornerCut_filled_components hφ b hx
    filled_iff := fun b x hx hn => ⟨fun h =>
      ((cornerCut_filled_cases h).resolve_right (hoff hn)).1, fun h => Or.inl ⟨h, hx.2⟩⟩
    disjoint_filled_seam := hB.disjoint_filled_sheet hφ
    filled_seam := fun b x hx hxs hn => by
      have hxm : x ∈ seam P.pattern q := (cornerCut_filled_cases hx).elim
        (fun h => ⟨hxs.1, by cases b; exacts [⟨h.2, hn⟩, ⟨hn, h.2⟩]⟩) id
      obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hxm
      exact ((hB.window_mem_filled_iff hφ b l hs).1 hx).1.sign_ne_zero
        ((C.sign_window_eq_zero_iff l s).1 hxs.2)
    filled_preconnected := fun b K hK hKc => (hB.cornerCut_preconnected hφ b hK hKc).2
    sphere := hsphere
    not_subset := hout
    bordered := hpos.level.isBorderedRegion hz
    bordered_side := hB.isBorderedRegion_side hφ hz hC hpos htr
    finite_sutures := finite_sutures_inter_level hpos.level hz hpos.sutures_transverse
    finite_seam := hB.finite_seam hφ hz hC hpos
    seam_notMem_sutures := fun x hx => hB.seam_notMem_sutures hφ hC hpos hx
    sheet_components := hB.finite_sheetCurves hφ hz hC hpos htr
    sheet_arc_or_circle := fun x hx => hB.sheet_arc_or_circle hφ hz hC hpos htr hx
    seam_chart := fun b x hx => hB.exists_seamLevelChart hφ hz hC hpos htr b hx
    collar := fun b => hB.exists_seamCollar hφ hC b
    even_crossing := fun b K hK => hB.even_crossing hφ hz hC hpos htr b hK
    crossing_eq := hpos.crossing_eq
    trivial_clean := hclean ε ⟨h0, h3⟩
    no_bigon := hB.no_bigon_cornerCut hφ hC hz hpos
    no_trivial_seam := hB.noTrivialCircle_seam hφ hrim
    sheet_disc := fun f hf hfs hfe => hB.sheet_disc_cornerCut hφ hdisc hf hfs hfe
    band := hB.band_cornerCut hφ hC hpos
    suture_of_disc := fun b f hf hfs x hx hsub => by
      cases b
      exacts [hdiscs f hf hfs x hx hsub, hB.collarDiscsClean hφ hf hfs hx hsub] }

end Canon.Sutured.Piece

end

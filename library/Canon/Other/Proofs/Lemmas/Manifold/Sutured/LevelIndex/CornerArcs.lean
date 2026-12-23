import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerLevelChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.LevelRegion
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary

/-!
# The cornered cut on the level

A level in position meets both parts of a thin cornered cut in bordered regions and the sheets in
finitely many circles and arcs between points of the seams, off the sutures. A collar of a seam
in either part runs along the lines of the window and keeps the level and the sutures.

Original definition: the cut with corners in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.isBorderedRegion_side`
* `Canon.Sutured.CutCollar.Bounds.IsThin.sheet_arc_or_circle`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_seamCollar`
-/

noncomputable section

open Set Metric Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsThin

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}
  (hB : B.IsThin c ε) (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
  (hC : KeepsLevel C z r) (hpos : P.IsLevelPosition φ z r)
  (htr : ∀ y, 0 ≤ P.height y → P.cutHeight φ ε y = 0 → z y = r →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (P.cutHeight φ ε p, z p)) y))

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The edges of both patterns are in their sides. -/
theorem mem_cornerCut_edge_iff {b : Bool} {y : N} :
    y ∈ (P.cornerCut φ c ε b).edge ↔
      y ∈ P.edge ∩ (P.cornerCut φ c ε b).side ∨ y ∈ Sutured.sheet (P.cornerCut φ c ε) := by
  rw [show Sutured.sheet (P.cornerCut φ c ε) = _ from cornerCut_inter_side]
  exact Iff.rfl

include hB hφ hz hC hpos

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] hz in
/-- On the seams the level is off the sutures. -/
theorem seam_notMem_sutures {x : N} (hx : x ∈ seam P.pattern (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) :
    x ∉ P.sutures := fun hs => by
  obtain ⟨l, s, -, rfl⟩ := (hB.mem_seam_iff hφ).1 hx.1
  exact hpos.off_triple l.1 l.2.1 ((C.sign_window_eq_zero_iff l s).1 hs.2) l.2.2
    ((hC.window l s).1 hx.2)

omit [SigmaCompactSpace N] [T2Space N] in
/-- The level crosses the seams finitely often. -/
theorem finite_seam : (seam P.pattern (P.cornerCut φ c ε) ∩ z ⁻¹' {r}).Finite := by
  have hfin : ({l : P.rim φ | z l.1 = r}).Finite :=
    Finite.of_finite_image ((finite_rim_level hφ hz hpos).subset
      (by rintro _ ⟨l, hl, rfl⟩; exact ⟨l.2, hl⟩)) Subtype.val_injective.injOn
  have hs : {s : Ioo (-1 : ℝ) 1 | |s.1| = C.wall (ε / c)}.Finite :=
    Finite.of_finite_image (((finite_singleton (-C.wall (ε / c))).insert (C.wall (ε / c))).subset
      fun x ⟨u, hu, hux⟩ => hux ▸ (abs_eq (hu ▸ abs_nonneg u.1)).1 hu)
      Subtype.val_injective.injOn
  refine ((hfin.prod hs).image fun p => (C.window p).1).subset fun x hx => ?_
  obtain ⟨l, s, hls, rfl⟩ := (hB.mem_seam_iff hφ).1 hx.1
  exact ⟨(l, s), ⟨(hC.window l s).1 hx.2, hls⟩, rfl⟩

include htr

omit [SigmaCompactSpace N] in
/-- The level meets each part in a bordered region. -/
theorem isBorderedRegion_side (b : Bool) :
    IsBorderedRegion (z ⁻¹' {r}) ((P.cornerCut φ c ε b).side ∩ z ⁻¹' {r})
      ((P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r}) := by
  set q := P.cornerCut φ c ε
  have hes : (q b).edge ⊆ (q b).side := fun y hy => by
    rcases mem_cornerCut_edge_iff.1 hy with h | h
    · exact h.2
    · cases b
      exacts [h.1, h.2]
  have hcl := fun e => isClosed_cornerCut_side hφ (c := c) (ε := ε) e
  have hside : ∀ y ∈ P.side, y ∉ (q !b).side → y ∈ (q b).side := fun y hy hn => by
    rw [← cornerCut_union_side (φ := φ) (c := c) (ε := ε)] at hy
    cases b
    exacts [hy.resolve_right hn, hy.resolve_left hn]
  have hsub : (q b).side ⊆ P.side := fun y hy => hy.1
  refine ⟨P.isCompact_side.of_isClosed_subset ((hcl b).inter (isClosed_singleton.preimage
    hz.continuous)) (inter_subset_left.trans hsub), inter_subset_right,
    inter_subset_inter_left _ hes, fun x hx => ?_, fun x hx => ?_⟩
  · have hne : x ∉ (q !b).side := fun h => hx.2 ⟨mem_cornerCut_edge_iff.2 (Or.inr (by
      cases b
      exacts [⟨hx.1.1, h⟩, ⟨h, hx.1.1⟩])), hx.1.2⟩
    have h0 : 0 < P.height x := lt_of_le_of_ne hx.1.1.1 fun h =>
      hx.2 ⟨mem_cornerCut_edge_iff.2 (Or.inl ⟨h.symm, hx.1.1⟩), hx.1.2⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hcl !b).isOpen_compl.mem_nhds hne),
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const P.continuous_height).mem_nhds h0)] with y hy hyn hy0
    exact ⟨hside y (le_of_lt (show 0 < P.height y from hy0)) hyn, hy⟩
  by_cases hxs : x ∈ Sutured.sheet q
  swap
  · -- off the sheets it is the piece
    have hxe := (mem_cornerCut_edge_iff.1 hx.1).resolve_right hxs
    have hxn : x ∉ (q !b).side := fun h => hxs (by
      cases b
      exacts [⟨hxe.2, h⟩, ⟨h, hxe.2⟩])
    obtain ⟨g, O, hg, hO, hgr, hg0, hiff, hOU⟩ :=
      (hpos.level.isBorderedRegion hz).exists_chart_subset ⟨hxe.1, hx.2⟩
        (hcl !b).isOpen_compl hxn
    refine ⟨g, O, hg, hO, hgr, hg0, fun w => ?_⟩
    have hw : g w ∈ z ⁻¹' {r} ∩ O := hgr ▸ mem_range_self w
    have hn : g w ∉ (q !b).side := hOU hw.2
    have hns : g w ∉ Sutured.sheet q := fun h => hn (by
      cases b
      exacts [h.2, h.1])
    constructor
    · rw [← (hiff w).1]
      exact ⟨fun h => ⟨hsub h.1, h.2⟩, fun h => ⟨hside _ h.1 hn, h.2⟩⟩
    · rw [← (hiff w).2]
      exact ⟨fun h => ⟨((mem_cornerCut_edge_iff.1 h.1).resolve_right hns).1, h.2⟩,
        fun h => ⟨mem_cornerCut_edge_iff.2 (Or.inl ⟨h.1, hside _
          (show 0 ≤ P.height (g w) from (show P.height (g w) = 0 from h.1).ge) hn⟩), h.2⟩⟩
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨp⟩ :=
    hB.exists_levelChart hφ hz hC hpos htr hxs hx.2 (univ_mem : univ ∈ 𝓝 x)
  set β : ℝ := bif b then -1 else 1
  have hββ : β * β = 1 := by cases b <;> simp [β]
  have hu : ∀ u, (bif b then u ≤ 0 else 0 ≤ u) ↔ 0 ≤ β * u := fun u => by
    cases b <;> simp [β]
  suffices ∃ k : ℂ ≃ₜ ℝ × ℝ, k 0 = 0 ∧ ∀ w : ℂ,
      ((x ∈ P.edge → 0 ≤ (k w).2) ∧ 0 ≤ β * (k w).1 ↔ 0 ≤ w.im) ∧
      ((x ∈ P.edge ∧ (k w).2 = 0 ∧ 0 ≤ β * (k w).1 ∨
        (x ∈ P.edge → 0 ≤ (k w).2) ∧ (k w).1 = 0) ↔ w.im = 0) by
    obtain ⟨k, hk0, hk⟩ := this
    have h0 : IsEmbedding fun p : ℝ × ℝ => ((0 : ℝ), p) :=
      LeftInverse.isEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd
        (continuous_const.prodMk continuous_id)
    refine ⟨fun w => Ψ (0, k w), range Ψ, hΨ.isEmbedding.comp (h0.comp k.isEmbedding),
      hΨ.isOpen_range, ?_, ?_, fun w => ?_⟩
    · refine Subset.antisymm
        (range_subset_iff.2 fun w => ⟨(hΨp _ _ _).1.2 rfl, mem_range_self _⟩) ?_
      rintro _ ⟨hL, ⟨a, u, v⟩, rfl⟩
      obtain rfl := (hΨp a u v).1.1 hL
      exact ⟨k.symm (u, v), by simp only [k.apply_symm_apply]⟩
    · show Ψ (0, k 0) = x
      rw [hk0]
      exact hΨ0
    obtain ⟨hL, hE, hS⟩ := hΨp 0 (k w).1 (k w).2
    obtain ⟨h1, h2⟩ := hk w
    have hL' : Ψ (0, k w) ∈ z ⁻¹' {r} := hL.2 rfl
    constructor
    · rw [← h1, ← hu]
      exact ⟨fun h => (hS b).1 h.1, fun h => ⟨(hS b).2 h, hL'⟩⟩
    · rw [← h2, ← hu]
      constructor
      · rintro ⟨h, -⟩
        rcases mem_cornerCut_edge_iff.1 h with h | h
        · exact Or.inl ⟨(hE.1 h.1).1, (hE.1 h.1).2, ((hS b).1 h.2).2⟩
        · exact Or.inr ⟨((hS false).1 h.1).1, le_antisymm ((hS true).1 h.2).2 ((hS false).1 h.1).2⟩
      · rintro (⟨he, hv, hb⟩ | ⟨hv, hu0⟩)
        · exact ⟨mem_cornerCut_edge_iff.2 (Or.inl ⟨hE.2 ⟨he, hv⟩,
            (hS b).2 ⟨fun _ => hv.ge, hb⟩⟩), hL'⟩
        · exact ⟨mem_cornerCut_edge_iff.2 (Or.inr
            ⟨(hS false).2 ⟨hv, hu0.ge⟩, (hS true).2 ⟨hv, hu0.le⟩⟩), hL'⟩
  by_cases he : x ∈ P.edge
  · -- at a seam the part is a quadrant
    let k : ℂ ≃ₜ ℝ × ℝ :=
      { toFun := fun w => (β * (w.im + max w.re 0), w.im + max (-w.re) 0)
        invFun := fun p => ((β * p.1 - p.2 : ℝ) : ℂ) + ((min (β * p.1) p.2 : ℝ) : ℂ) * Complex.I
        left_inv := fun w => by
          rcases le_total 0 w.re with h | h <;> refine Complex.ext ?_ ?_ <;>
            simp [← mul_assoc, hββ, h]
        right_inv := fun p => by
          refine Prod.ext ?_ ?_ <;> simp <;>
            rcases le_total (β * p.1) p.2 with h | h <;> simp [h, ← mul_assoc, hββ]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨k, by simp [k], fun w => ?_⟩
    simp only [k, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, ← mul_assoc, hββ, one_mul,
      iff_true_intro he, forall_const, true_and]
    rcases le_total 0 w.re with h | h
    · simp only [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero]
      refine ⟨⟨And.left, fun h' => ⟨h', add_nonneg h' h⟩⟩, ?_, fun h' => Or.inl ⟨h', ?_⟩⟩
      · rintro (⟨h', -⟩ | ⟨h', h''⟩)
        exacts [h', le_antisymm (by
          rcases mul_eq_zero.1 h'' with hb | hb
          · exact absurd (hb ▸ hββ) (by norm_num)
          · linarith) h']
      · linarith
    · simp only [max_eq_right h, max_eq_left (neg_nonneg.2 h), add_zero]
      refine ⟨⟨And.right, fun h' => ⟨by linarith, h'⟩⟩, ?_, fun h' => Or.inr ⟨by linarith, ?_⟩⟩
      · rintro (⟨h', h''⟩ | ⟨-, h''⟩)
        exacts [le_antisymm (by linarith) h'', by
          rcases mul_eq_zero.1 h'' with hb | hb
          · exact absurd (hb ▸ hββ) (by norm_num)
          · exact hb]
      · rw [h', mul_zero]
  · let k : ℂ ≃ₜ ℝ × ℝ :=
      { toFun := fun w => (β * w.im, w.re)
        invFun := fun p => (p.2 : ℂ) + ((β * p.1 : ℝ) : ℂ) * Complex.I
        left_inv := fun w => by refine Complex.ext ?_ ?_ <;> simp [← mul_assoc, hββ]
        right_inv := fun p => by simp [← mul_assoc, hββ]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨k, by simp [k], fun w => ?_⟩
    have hβ : β ≠ 0 := fun h => by simp [h] at hββ
    simp [k, he, ← mul_assoc, hββ, hβ]

omit [SigmaCompactSpace N] in
/-- The sheets meet the level in a one-manifold whose ends are on the seams. -/
theorem oneManifoldBoundary_sheet :
    OneManifoldBoundary fun x : ↥(Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) =>
      P.height x where
  continuous := P.continuous_height.comp continuous_subtype_val
  nonneg x := x.2.1.1.1
  arc := fun ⟨x, hxs, hxL⟩ hx => by
    have hxe : x ∉ P.edge := fun h => hx.ne' (show P.height x = 0 from h)
    obtain ⟨Ψ, hΨ, hΨ0, -, hΨp⟩ :=
      hB.exists_levelChart hφ hz hC hpos htr hxs hxL (univ_mem : univ ∈ 𝓝 x)
    have hon : ∀ t, Ψ (0, 0, t) ∈ Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r} := fun t => by
      obtain ⟨h1, -, h3⟩ := hΨp 0 0 t
      exact ⟨⟨(h3 false).2 ⟨fun h => absurd h hxe, le_rfl⟩,
        (h3 true).2 ⟨fun h => absurd h hxe, le_rfl⟩⟩, h1.2 rfl⟩
    refine ⟨fun t => ⟨_, hon t⟩, (Continuous.subtype_mk (hΨ.continuous.comp (by fun_prop)) _
      ).continuousOn, fun s _ t _ h => ?_, Subtype.ext hΨ0, ?_, fun t _ => ?_⟩
    · exact congrArg (fun w => w.2.2) (hΨ.injective (congrArg Subtype.val h))
    · rw [show (fun t => (⟨_, hon t⟩ : ↥(Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}))) ''
          Ioo (-1) 1 = Subtype.val ⁻¹' (Ψ '' {w | |w.2.2| < 1}) from ?_]
      · exact (hΨ.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
          continuous_subtype_val
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(0, 0, t), abs_lt.2 ht, rfl⟩
      · rintro ⟨⟨a, u, v⟩, hv, he⟩
        obtain ⟨h1, -, h3⟩ := hΨp a u v
        obtain rfl := h1.1 (show z _ = r by rw [he]; exact y.2.2)
        obtain rfl : u = 0 := le_antisymm ((h3 true).1 (he ▸ y.2.1.2)).2
          ((h3 false).1 (he ▸ y.2.1.1)).2
        exact ⟨v, abs_lt.1 hv, Subtype.ext he⟩
    · show 0 < P.height (Ψ (0, 0, t))
      exact lt_of_le_of_ne (hon t).1.1.1 fun h => hxe ((hΨp 0 0 t).2.1.1 h.symm).1
  halfArc := fun ⟨x, hxs, hxL⟩ hx => by
    have hxe : x ∈ P.edge := hx
    obtain ⟨Ψ, hΨ, hΨ0, -, hΨp⟩ :=
      hB.exists_levelChart hφ hz hC hpos htr hxs hxL (univ_mem : univ ∈ 𝓝 x)
    have hon : ∀ t, Ψ (0, 0, max t 0) ∈ Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r} := fun t => by
      obtain ⟨h1, -, h3⟩ := hΨp 0 0 (max t 0)
      exact ⟨⟨(h3 false).2 ⟨fun _ => le_max_right _ _, le_rfl⟩,
        (h3 true).2 ⟨fun _ => le_max_right _ _, le_rfl⟩⟩, h1.2 rfl⟩
    refine ⟨fun t => ⟨_, hon t⟩, (Continuous.subtype_mk (hΨ.continuous.comp (by fun_prop)) _
      ).continuousOn, fun s hs t ht h => ?_, Subtype.ext (by simp only [max_self]; exact hΨ0), ?_,
      fun t ht => ?_⟩
    · simpa [hs.1, ht.1] using congrArg (fun w => w.2.2) (hΨ.injective (congrArg Subtype.val h))
    · rw [show (fun t => (⟨_, hon t⟩ : ↥(Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}))) ''
          Ico 0 1 = Subtype.val ⁻¹' (Ψ '' {w | |w.2.2| < 1}) from ?_]
      · exact (hΨ.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
          continuous_subtype_val
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(0, 0, max t 0), by simpa [abs_of_nonneg, ht.1] using ht.2, rfl⟩
      · rintro ⟨⟨a, u, v⟩, hv, he⟩
        obtain ⟨h1, -, h3⟩ := hΨp a u v
        obtain rfl := h1.1 (show z _ = r by rw [he]; exact y.2.2)
        have hf := (h3 false).1 (he ▸ y.2.1.1)
        obtain rfl : u = 0 := le_antisymm ((h3 true).1 (he ▸ y.2.1.2)).2 hf.2
        exact ⟨v, ⟨hf.1 hxe, (abs_lt.1 hv).2⟩,
          Subtype.ext (by rw [← he]; simp [max_eq_left (hf.1 hxe)])⟩
    · show 0 < P.height (Ψ (0, 0, max t 0))
      refine lt_of_le_of_ne (hon t).1.1.1 fun h => ?_
      exact (lt_max_of_lt_left ht.1).ne' ((hΨp 0 0 (max t 0)).2.1.1 h.symm).2

omit [SigmaCompactSpace N] in
/-- The sheets meet the level in finitely many components. -/
theorem finite_sheetCurves :
    (sheetCurves (P.cornerCut φ c ε) (z ⁻¹' {r})).Finite := by
  have : CompactSpace ↥(Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) :=
    isCompact_iff_compactSpace.1 (P.isCompact_side.of_isClosed_subset
      (((isClosed_cornerCut_side hφ false).inter (isClosed_cornerCut_side hφ true)).inter
        (isClosed_singleton.preimage hz.continuous)) fun _ h => h.1.1.1)
  refine (((hB.oneManifoldBoundary_sheet hφ hz hC hpos htr).finite_components).image
    (Subtype.val '' ·)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, mem_range_self ⟨x, hx⟩, (connectedComponentIn_eq_image hx).symm⟩

omit [SigmaCompactSpace N] in
/-- A component of the level in the sheets is a circle off the edge or an arc with its ends
there. -/
theorem sheet_arc_or_circle {x : N} (hx : x ∈ Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) :
    (∃ γ : C(Circle, N), Injective γ ∧
      range γ = connectedComponentIn (Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) x ∧
      ∀ t, γ t ∉ P.edge) ∨
    ∃ γ : ℝ → N, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = connectedComponentIn (Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ P.edge ↔ t = 0 ∨ t = 1) := by
  have : CompactSpace ↥(Sutured.sheet (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) :=
    isCompact_iff_compactSpace.1 (P.isCompact_side.of_isClosed_subset
      (((isClosed_cornerCut_side hφ false).inter (isClosed_cornerCut_side hφ true)).inter
        (isClosed_singleton.preimage hz.continuous)) fun _ h => h.1.1.1)
  rw [connectedComponentIn_eq_image hx]
  rcases (hB.oneManifoldBoundary_sheet hφ hz hC hpos htr).arc_or_circle ⟨x, hx⟩ with
    ⟨e, he⟩ | ⟨⟨e⟩, he⟩
  · refine Or.inr ⟨fun t => ((e (projIcc 0 1 zero_le_one t)).1).1,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (e.continuous.comp continuous_projIcc))).continuousOn, fun s hs t ht h => ?_, ?_,
      fun t ht => ?_⟩
    · simp only [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext (Subtype.ext h)))
    · ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, (e _).2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(e.symm ⟨p, hp⟩).1, (e.symm ⟨p, hp⟩).2, ?_⟩
        simp [projIcc_val]
    · show P.height _ = 0 ↔ _
      rw [he, projIcc_of_mem _ ht]
  · refine Or.inl ⟨⟨fun t => ((e.symm t).1).1, by fun_prop⟩, fun s t h =>
      e.symm.injective (Subtype.ext (Subtype.ext h)), ?_, fun t h => ?_⟩
    · show range (Subtype.val ∘ Subtype.val ∘ e.symm) = _
      rw [range_comp, e.symm.surjective.range_comp, Subtype.range_coe]
    · exact (he _ (e.symm t).2).ne' (show P.height _ = 0 from h)

omit [SigmaCompactSpace N] in
/-- At a point of a seam on the level the edge of a pattern is a plane across which the level and
the seam run. -/
theorem exists_seamLevelChart (b : Bool) {x : N}
    (hx : x ∈ seam P.pattern (P.cornerCut φ c ε) ∩ z ⁻¹' {r}) :
    ∃ (g : ℂ → N) (O : Set N), IsEmbedding g ∧ IsOpen O ∧
      range g = (P.cornerCut φ c ε b).edge ∩ O ∧ g 0 = x ∧
      ∀ w, (g w ∈ z ⁻¹' {r} ↔ w.re = 0) ∧ (g w ∈ P.edge ↔ 0 ≤ w.im) ∧
        (g w ∈ (P.cornerCut φ c ε !b).side ↔ w.im ≤ 0) ∧ g w ∉ P.sutures := by
  set q := P.cornerCut φ c ε
  have hxe : x ∈ P.edge := hx.1.1
  obtain ⟨Ψ, hΨ, hΨ0, hΨU, hΨp⟩ := hB.exists_levelChart hφ hz hC hpos htr hx.1.2 hx.2
    (P.isCompact_sutures.isClosed.isOpen_compl.mem_nhds
      (hB.seam_notMem_sutures hφ hC hpos hx) : P.suturesᶜ ∈ 𝓝 x)
  set β : ℝ := bif b then -1 else 1
  have hββ : β * β = 1 := by cases b <;> simp [β]
  let h : ℂ → ℝ × ℝ × ℝ := fun w => (w.re, β * max w.im 0, max (-w.im) 0)
  have hh : IsEmbedding h := by
    refine LeftInverse.isEmbedding
      (f := fun p : ℝ × ℝ × ℝ => ((p.1 : ℂ) + ((β * p.2.1 - p.2.2 : ℝ) : ℂ) * Complex.I))
      (fun w => ?_) (by fun_prop) (by fun_prop)
    refine Complex.ext (by simp [h]) ?_
    rcases le_total 0 w.im with hw | hw <;> simp [h, hw, ← mul_assoc, hββ]
  have hedge : ∀ w, Ψ w ∈ (q b).edge ↔ w ∈ range h := fun ⟨a, u, v⟩ => by
    obtain ⟨-, hE, hS⟩ := hΨp a u v
    rw [mem_cornerCut_edge_iff]
    constructor
    · rintro (⟨he, hs⟩ | hs)
      · obtain rfl := (hE.1 he).2
        have h' : 0 ≤ β * u := by
          have := ((hS b).1 hs).2
          cases b <;> simpa [β] using this
        exact ⟨⟨a, β * u⟩, by simp [h, h', ← mul_assoc, hββ]⟩
      · have hf := (hS false).1 hs.1
        obtain rfl : u = 0 := le_antisymm ((hS true).1 hs.2).2 hf.2
        exact ⟨⟨a, -v⟩, by simp [h, hf.1 hxe]⟩
    · rintro ⟨w, hw⟩
      simp only [h, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      rcases le_total 0 w.im with hw0 | hw0
      · refine Or.inl ⟨hE.2 ⟨hxe, by simp [hw0]⟩, (hS b).2 ⟨fun _ => le_max_right _ _, ?_⟩⟩
        cases b <;> simp [β]
      · exact Or.inr ⟨(hS false).2 ⟨fun _ => le_max_right _ _, by simp [hw0]⟩,
          (hS true).2 ⟨fun _ => le_max_right _ _, by simp [hw0]⟩⟩
  refine ⟨fun w => Ψ (h w), range Ψ, hΨ.isEmbedding.comp hh, hΨ.isOpen_range, ?_, ?_, fun w => ?_⟩
  · refine Subset.antisymm
      (range_subset_iff.2 fun w => ⟨(hedge _).2 (mem_range_self w), mem_range_self _⟩) ?_
    rintro _ ⟨hy, p, rfl⟩
    obtain ⟨w, hw⟩ := (hedge p).1 hy
    exact ⟨w, by rw [← hw]⟩
  · show Ψ (h 0) = x
    rw [show h 0 = 0 by simp [h, Prod.ext_iff], hΨ0]
  obtain ⟨hL, hE, hS⟩ := hΨp w.re (β * max w.im 0) (max (-w.im) 0)
  refine ⟨hL, hE.trans ?_, (hS !b).trans ?_, hΨU (mem_range_self (h w))⟩
  · rw [and_iff_right hxe, max_eq_right_iff, neg_nonpos]
  · rw [and_iff_right fun _ => le_max_right _ _]
    cases b <;> simp [β]

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] hz hpos htr in
/-- A collar of the seams in either part along the lines of the window. -/
theorem exists_seamCollar (b : Bool) : ∃ g : N × ℝ → N,
    ContinuousOn g (seam P.pattern (P.cornerCut φ c ε) ×ˢ Icc 0 1) ∧
    InjOn g (seam P.pattern (P.cornerCut φ c ε) ×ˢ Icc 0 1) ∧
    ∀ x ∈ seam P.pattern (P.cornerCut φ c ε), g (x, 0) = x ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      g (x, t) ∈ P.edge ∩ (P.cornerCut φ c ε b).side ∧ g (x, t) ∉ (P.cornerCut φ c ε !b).side ∧
      g (x, t) ∉ P.filled ∧ (g (x, t) ∈ P.sutures ↔ x ∈ P.sutures) ∧
      (g (x, t) ∈ z ⁻¹' {r} ↔ x ∈ z ⁻¹' {r}) := by
  classical
  set q := P.cornerCut φ c ε
  set S := seam P.pattern q
  obtain ⟨hW0, hW8⟩ := C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width
  set W := C.wall (ε / c)
  set β : ℝ := bif b then -1 else 1
  let ι : P.rim φ × Ioo (-1 : ℝ) 1 → N := fun v => (C.window v).1
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp C.isOpenEmbedding_window.isEmbedding
  have hS : ∀ x : S, ∃ v, |v.2.1| = W ∧ ι v = x.1 := fun x => by
    obtain ⟨l, s, hs, he⟩ := (hB.mem_seam_iff hφ).1 x.2
    exact ⟨(l, s), hs, he⟩
  choose f hfW hf using hS
  have hfc : Continuous f := hι.continuous_iff.2 (continuous_subtype_val.congr fun x => (hf x).symm)
  let m : S × ℝ → Ioo (-1 : ℝ) 1 := fun p =>
    ⟨(f p.1).2.1 * (1 + β * (projIcc 0 1 zero_le_one p.2).1 / 2), abs_lt.1 (by
      obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one p.2).2
      rw [abs_mul, hfW]
      have : |1 + β * (projIcc (0 : ℝ) 1 zero_le_one p.2).1 / 2| ≤ 2 := by
        rw [abs_le]
        cases b <;> simp [β] <;> constructor <;> linarith
      nlinarith [abs_nonneg (1 + β * (projIcc (0 : ℝ) 1 zero_le_one p.2).1 / 2)])⟩
  let G : S × ℝ → N := fun p => ι ((f p.1).1, m p)
  have hG : Continuous G := hι.continuous.comp ((hfc.fst.comp continuous_fst).prodMk
    (((continuous_subtype_val.comp (hfc.snd.comp continuous_fst)).mul
      (continuous_const.add ((continuous_const.mul (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_snd))).div_const 2))).subtype_mk _))
  refine ⟨fun p => if h : p.1 ∈ S then G (⟨p.1, h⟩, p.2) else p.1, ?_, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hG.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun p : ↥(S ×ˢ Icc (0 : ℝ) 1) => p.2.1).prodMk
        (continuous_snd.comp continuous_subtype_val))).congr fun p => by
      simp [domRestrict, p.2.1]
  · rintro ⟨x, t⟩ hx ⟨x', t'⟩ hx' h
    simp only [dif_pos hx.1, dif_pos hx'.1] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hι.injective h)
    have h2' := congrArg Subtype.val h2
    simp only [m, projIcc_of_mem _ hx.2, projIcc_of_mem _ hx'.2] at h2'
    have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + β * s / 2 := fun s hs => by
      cases b <;> simp [β] <;> linarith [hs.1, hs.2]
    have habs := congrArg abs h2'
    rw [abs_mul, abs_mul, hfW, hfW, abs_of_pos (hpos t hx.2), abs_of_pos (hpos t' hx'.2)] at habs
    have ht : t = t' := by
      have h3 := mul_left_cancel₀ hW0.ne' habs
      cases b <;> simp [β] at h3 <;> linarith
    subst ht
    have h4 : f ⟨x, hx.1⟩ = f ⟨x', hx'.1⟩ :=
      Prod.ext h1 (Subtype.ext (mul_right_cancel₀ (hpos t hx.2).ne' h2'))
    have h5 : x = x' := (hf ⟨x, hx.1⟩).symm.trans ((congrArg ι h4).trans (hf ⟨x', hx'.1⟩))
    rw [h5]
  simp only [dif_pos hx]
  have hx' : ι (f ⟨x, hx⟩) = x := hf ⟨x, hx⟩
  refine ⟨?_, fun t ht => ?_⟩
  · have h0 : ((f ⟨x, hx⟩).1, m (⟨x, hx⟩, 0)) = f ⟨x, hx⟩ :=
      Prod.ext rfl (Subtype.ext (by simp [m]))
    exact (congrArg ι h0).trans hx'
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hm : |(m (⟨x, hx⟩, t)).1| = W * (1 + β * t / 2) := by
    simp only [m, projIcc_of_mem _ ht', abs_mul, hfW]
    rw [abs_of_pos]
    cases b <;> simp [β] <;> linarith [ht.1, ht.2]
  have hside : ∀ e, G (⟨x, hx⟩, t) ∈ (q e).side ↔
      bif e then |(m (⟨x, hx⟩, t)).1| ≤ W else W ≤ |(m (⟨x, hx⟩, t)).1| := fun e => by
    show (C.window _).1 ∈ _ ↔ _
    rw [← C.collar_zero (C.window _), hB.mem_side_window_iff hφ e _ le_rfl,
      C.wallAt_eq (by simpa using hB.height_pos.le)]
  refine ⟨⟨(C.window _).2, (hside b).2 ?_⟩, fun h => ?_, C.window_notMem_filled hφ _,
    Iff.trans ?_ (iff_of_eq (congrArg (· ∈ P.sutures) hx')),
    Iff.trans ?_ (iff_of_eq (congrArg (· ∈ z ⁻¹' {r}) hx'))⟩
  · rw [hm]
    cases b <;> simp [β] <;> nlinarith [ht.1, hW0]
  · have := (hside !b).1 h
    rw [hm] at this
    cases b <;> simp [β] at this <;> nlinarith [ht.1, hW0]
  · exact ⟨fun h => ⟨(C.window _).2, (C.sign_window_eq_zero_iff _ _).2
        ((C.sign_window_eq_zero_iff _ _).1 h.2)⟩,
      fun h => ⟨(C.window _).2, (C.sign_window_eq_zero_iff _ _).2
        ((C.sign_window_eq_zero_iff _ _).1 h.2)⟩⟩
  · exact (hC.window _ _).trans (hC.window _ _).symm

end Canon.Sutured.CutCollar.Bounds.IsThin

end

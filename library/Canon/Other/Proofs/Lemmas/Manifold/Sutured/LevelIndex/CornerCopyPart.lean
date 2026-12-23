import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCopy

/-!
# The edge of the collar of a cornered cut over a component of the sheet

The edge of the collar is the two copies of the sheet and the band of the window between the
seams. Over the component of the sheet of a point of the rim lie a component of each copy, that
through the seam point of the point, and the band over its circles of the rim. A connected part
of the edge lies over one component, each component of a copy stays connected without the old
edge, and a disc that is one of the two gives one that is the other.

Original definition: the copies in the level argument for the genus bound in zero surgery.

## Main definitions

* `Canon.Sutured.CutCollar.seamPoint`, `Canon.Sutured.CutCollar.copyOver`
* `Canon.Sutured.CutCollar.bandOver`, `Canon.Sutured.CutCollar.edgeOver`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.seamPoint_mem_copyOver_iff`
* `Canon.Sutured.CutCollar.Bounds.IsThin.subset_edgeOver`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_disc_copyOver`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

namespace CutCollar

variable (C : CutCollar P φ) (c ε : ℝ)

/-- The seam point on the side `e` of a point of the rim. -/
def seamPoint (e : Bool) (l : P.rim φ) : N :=
  (C.line (l, (bif e then 1 else -1) * C.wall (ε / c))).1

/-- The component of a copy of the sheet through the seam point of a point of the rim. -/
def copyOver (e : Bool) (l : P.rim φ) : Set N :=
  connectedComponentIn (P.cornerCopy φ c ε e) (C.seamPoint c ε e l)

/-- The band between the seams over the circles of the rim in the component of the sheet of a
point of the rim. -/
def bandOver (l₀ : P.rim φ) : Set N :=
  {y | ∃ l u, |u| ≤ C.wall (ε / c) ∧ (C.line (l, u)).1 = y ∧
    l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1}

/-- The edge of the collar over the component of the sheet of a point of the rim. -/
def edgeOver (l₀ : P.rim φ) : Set N :=
  (⋃ e, C.copyOver c ε e l₀) ∪ C.bandOver c ε l₀

variable {C c ε}

/-- The copies lie in the sheets of the cut. -/
theorem copyOver_subset (e : Bool) (l : P.rim φ) :
    C.copyOver c ε e l ⊆ P.cornerCopy φ c ε e :=
  connectedComponentIn_subset _ _

namespace Bounds.IsThin

variable {B : C.Bounds} (hB : B.IsThin c ε)
include hB

/-- Between the walls the lines of the window are in the edge of the collar. -/
theorem line_mem_edge (hφ : P.IsSheet φ) (l : P.rim φ) {u : ℝ} (hu : |u| ≤ C.wall (ε / c)) :
    (C.line (l, u)).1 ∈ (P.cornerCut φ c ε true).edge ∩ (P.cornerCut φ c ε true).side := by
  have hW := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).2
  have hs : (C.line (l, u)).1 ∈ (P.cornerCut φ c ε true).side := by
    refine ⟨((C.line (l, u)).2 : P.height _ = 0).ge, ?_⟩
    show _ * max _ c ≤ ε
    rw [mul_max_height_of_mem_edge hB.height_pos.le (C.line (l, u)).2,
      ← le_div_iff₀ hB.height_pos]
    refine (C.gauge_window_le_iff (div_pos hB.width_pos hB.height_pos) hB.div_le_width hφ l _).2 ?_
    rwa [CutCollar.middle_eq (show |u| ≤ 1 / 2 by linarith)]
  exact ⟨Or.inl ⟨(C.line (l, u)).2, hs⟩, hs⟩

/-- In the old edge the collar has its edge between the walls. -/
theorem exists_eq_line (hφ : P.IsSheet φ) {y : N} (hy : y ∈ (P.cornerCut φ c ε true).edge)
    (hy0 : P.height y = 0) : ∃ l u, |u| ≤ C.wall (ε / c) ∧ (C.line (l, u)).1 = y := by
  have hys : y ∈ (P.cornerCut φ c ε true).side := hy.elim (·.2) fun h => ⟨h.1, h.2.le⟩
  obtain ⟨⟨l, s⟩, hls⟩ :=
    hB.mem_range_window_of_le (x := ⟨y, hy0⟩) (hB.gauge_le_of_mem_side hys)
  have hs : |s.1| ≤ C.wall (ε / c) := hB.abs_le_wall hφ (l := l) (s := s) (by rwa [hls])
  refine ⟨l, s.1, hs, ?_⟩
  have hW := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).2
  simp only [CutCollar.line, CutCollar.middle_coe (show |s.1| ≤ 1 / 2 by linarith), hls]

/-- Between the walls each point is on one line at one parameter. -/
theorem line_inj {l l' : P.rim φ} {u u' : ℝ} (hu : |u| ≤ C.wall (ε / c))
    (hu' : |u'| ≤ C.wall (ε / c)) (h : (C.line (l, u)).1 = (C.line (l', u')).1) :
    l = l' ∧ u = u' := by
  have hW := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).2
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_window.injective (Subtype.ext h))
  refine ⟨h1, ?_⟩
  rw [← CutCollar.middle_eq (show |u| ≤ 1 / 2 by linarith),
    ← CutCollar.middle_eq (show |u'| ≤ 1 / 2 by linarith)]
  exact congrArg Subtype.val h2

/-- The parameters of the seams are those of the wall. -/
theorem abs_side_mul_wall (e : Bool) :
    |(bif e then 1 else -1) * C.wall (ε / c)| = C.wall (ε / c) := by
  have hW := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1
  cases e <;> simp only [cond_true, cond_false, one_mul, neg_one_mul, abs_neg] <;>
    exact abs_of_pos hW

/-- A seam point is in its copy. -/
theorem seamPoint_mem_cornerCopy (hφ : P.IsSheet φ) (e : Bool) (l : P.rim φ) :
    C.seamPoint c ε e l ∈ P.cornerCopy φ c ε e := by
  have hW := C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width
  have hmid := CutCollar.middle_eq
    (show |(bif e then 1 else -1) * C.wall (ε / c)| ≤ 1 / 2 by
      rw [hB.abs_side_mul_wall]; linarith [hW.2])
  refine ⟨((hB.mem_seam_iff hφ).2
    ⟨l, CutCollar.middle ((bif e then 1 else -1) * C.wall (ε / c)),
      by rw [hmid, hB.abs_side_mul_wall], rfl⟩).2, ?_⟩
  rw [CutCollar.seamPoint, CutCollar.line, C.im_window, hmid]
  cases e <;> simp only [cond_true, cond_false, one_mul, neg_one_mul, mul_neg, neg_neg] <;>
    exact (mul_pos C.width_pos hW.1).le

/-- In the old edge a copy is at its seam points. -/
theorem exists_eq_seamPoint (hφ : P.IsSheet φ) {e : Bool} {y : N}
    (hy : y ∈ P.cornerCopy φ c ε e) (hy0 : P.height y = 0) :
    ∃ l, C.seamPoint c ε e l = y := by
  have hW := C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width
  obtain ⟨l, s, hs, hls⟩ := (hB.mem_seam_iff hφ).1 ⟨hy0, hy.1⟩
  have h1 := hy.2
  rw [← hls, C.im_window] at h1
  have hs' : s.1 = (bif e then 1 else -1) * C.wall (ε / c) := by
    have hw := C.width_pos
    rcases eq_or_eq_neg_of_abs_eq hs with h | h <;> cases e <;>
      simp only [cond_true, one_mul, cond_false, neg_one_mul] at h1 ⊢ <;>
      first | exact h | (rw [h] at h1; nlinarith [mul_pos hw hW.1])
  refine ⟨l, hls ▸ congrArg (fun u => (C.window (l, u)).1) (Subtype.ext ?_)⟩
  exact (CutCollar.middle_eq (by rw [hB.abs_side_mul_wall]; linarith [hW.2])).trans hs'.symm

/-- The copies are disjoint. -/
theorem disjoint_cornerCopy (hφ : P.IsSheet φ) :
    Disjoint (P.cornerCopy φ c ε true) (P.cornerCopy φ c ε false) :=
  disjoint_left.2 fun y hy hy' => by
    have h2 := hy'.2
    have h3 := hy.2
    simp only [cond_true, one_mul, cond_false, neg_one_mul, neg_nonneg] at h2 h3
    obtain ⟨hc1, hc2⟩ : y ∈ P.side ∩ {x | cutGauge φ x * max (P.height x) c = ε} :=
      cornerCut_inter_side.subset hy.1
    exact hB.im_ne_zero_of_copy hφ hc1 hc2 (le_antisymm h2 h3)

omit hB in
/-- The copies are in the edge of the collar. -/
theorem cornerCopy_subset_edge (e : Bool) :
    P.cornerCopy φ c ε e ⊆ (P.cornerCut φ c ε true).edge := fun _ hy =>
  Or.inr (cornerCut_inter_side.subset hy.1)

omit hB in
/-- A point of the edge of the collar off the old edge is in a copy. -/
theorem exists_mem_cornerCopy {y : N} (hy : y ∈ (P.cornerCut φ c ε true).edge)
    (h0 : P.height y ≠ 0) : ∃ e, y ∈ P.cornerCopy φ c ε e := by
  have hys : y ∈ Sutured.sheet (P.cornerCut φ c ε) :=
    cornerCut_inter_side.superset (hy.resolve_left fun h => h0 h.1)
  rcases le_total 0 (φ y).im with h | h
  exacts [⟨true, hys, by simpa using h⟩, ⟨false, hys, by simpa using h⟩]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit hB [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A homeomorphism of subsets carries components to components. -/
private theorem mem_connectedComponentIn_homeomorph {A A' : Set N} (h : A ≃ₜ A') (a b : A) :
    b.1 ∈ connectedComponentIn A a.1 ↔ (h b).1 ∈ connectedComponentIn A' (h a).1 := by
  rw [connectedComponentIn_eq_image a.2, connectedComponentIn_eq_image (h a).2,
    Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image]
  refine ⟨fun hb => h.continuous.image_connectedComponent_subset a (mem_image_of_mem h hb),
    fun hb => ?_⟩
  have h' := h.symm.continuous.image_connectedComponent_subset (h a) (mem_image_of_mem h.symm hb)
  simpa using h'

/-- A component of a copy through a seam point holds the seam points over the circles of the rim
in the component of the sheet, and no others. -/
theorem seamPoint_mem_copyOver_iff (hφ : P.IsSheet φ) (e : Bool) (l₀ l : P.rim φ) :
    C.seamPoint c ε e l ∈ C.copyOver c ε e l₀ ↔
      l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1 := by
  obtain ⟨H, -, hH⟩ := hB.exists_copyGraph hφ e
  have hin : ∀ m : P.rim φ, m.1 ∈ P.sheet φ := fun m => ⟨m.2.1.ge, m.2.2⟩
  have h : ∀ m, (H ⟨_, hB.seamPoint_mem_cornerCopy hφ e m⟩).1 ∈
      connectedComponentIn (P.sheet φ) m.1 := fun m => hH _ m _ rfl
  rw [CutCollar.copyOver, mem_connectedComponentIn_homeomorph H
    ⟨_, hB.seamPoint_mem_cornerCopy hφ e l₀⟩ ⟨_, hB.seamPoint_mem_cornerCopy hφ e l⟩,
    ← connectedComponentIn_eq (h l₀)]
  constructor
  · intro hl
    rw [connectedComponentIn_eq hl, ← connectedComponentIn_eq (h l)]
    exact mem_connectedComponentIn (hin l)
  · intro hl
    rw [connectedComponentIn_eq hl]
    exact h l

/-- A component of a copy without the old edge is connected, and the component lies in the closure
of that. -/
theorem isPreconnected_component_cornerCopy_diff (hφ : P.IsSheet φ) {e : Bool} {y : N}
    (hy : y ∈ P.cornerCopy φ c ε e) :
    IsPreconnected (connectedComponentIn (P.cornerCopy φ c ε e) y \ P.edge) ∧
      connectedComponentIn (P.cornerCopy φ c ε e) y ⊆
        closure (connectedComponentIn (P.cornerCopy φ c ε e) y \ P.edge) := by
  obtain ⟨H, hH, -⟩ := hB.exists_copyGraph hφ e
  set K := connectedComponentIn (P.sheet φ) (H ⟨y, hy⟩).1
  obtain ⟨hp, hcl⟩ := hB.isPreconnected_component_diff_edge hφ (H ⟨y, hy⟩).2
  have hg : Continuous fun v => (H.symm v).1 := continuous_subtype_val.comp H.symm.continuous
  have himg : (fun v => (H.symm v).1) '' (Subtype.val ⁻¹' (K \ P.edge)) =
      connectedComponentIn (P.cornerCopy φ c ε e) y \ P.edge := by
    ext z
    constructor
    · rintro ⟨v, ⟨hv, hve⟩, rfl⟩
      exact ⟨(mem_connectedComponentIn_homeomorph H ⟨y, hy⟩ (H.symm v)).2 (by simpa using hv),
        fun h => hve (by simpa using (hH _).1 h)⟩
    · rintro ⟨hz, hze⟩
      have hzc := connectedComponentIn_subset _ _ hz
      exact ⟨H ⟨z, hzc⟩, ⟨(mem_connectedComponentIn_homeomorph H ⟨y, hy⟩ ⟨z, hzc⟩).1 hz,
        fun h => hze ((hH ⟨z, hzc⟩).2 h)⟩, congrArg Subtype.val (H.symm_apply_apply _)⟩
  have hsub : K \ P.edge ⊆ P.sheet φ := sdiff_subset.trans (connectedComponentIn_subset _ _)
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← himg]
    refine IsPreconnected.image ?_ _ hg.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
    exact hp
  · rw [← himg]
    have hzc := connectedComponentIn_subset _ _ hz
    refine image_closure_subset_closure_image hg
      ⟨H ⟨z, hzc⟩, ?_, congrArg Subtype.val (H.symm_apply_apply _)⟩
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact hcl ((mem_connectedComponentIn_homeomorph H ⟨y, hy⟩ ⟨z, hzc⟩).1 hz)

/-- A component of a copy through a seam point without the old edge is connected, dense in it and
not empty. -/
theorem copyOver_diff_edge (hφ : P.IsSheet φ) (e : Bool) (l : P.rim φ) :
    IsPreconnected (C.copyOver c ε e l \ P.edge) ∧
      C.copyOver c ε e l ⊆ closure (C.copyOver c ε e l \ P.edge) ∧
      (C.copyOver c ε e l \ P.edge).Nonempty := by
  obtain ⟨h1, h2⟩ :=
    hB.isPreconnected_component_cornerCopy_diff hφ (hB.seamPoint_mem_cornerCopy hφ e l)
  exact ⟨h1, h2, closure_nonempty_iff.1
    ⟨_, h2 (mem_connectedComponentIn (hB.seamPoint_mem_cornerCopy hφ e l))⟩⟩

/-- A connected part of the edge of the collar lies over one component of the sheet. -/
theorem subset_edgeOver (hφ : P.IsSheet φ) {A : Set N} (hA : IsPreconnected A)
    (hAe : A ⊆ (P.cornerCut φ c ε true).edge) {l₀ : P.rim φ} {u₀ : ℝ}
    (hu₀ : |u₀| ≤ C.wall (ε / c)) (h₀ : (C.line (l₀, u₀)).1 ∈ A) :
    A ⊆ C.edgeOver c ε l₀ := by
  choose H hHe hH using hB.exists_copyGraph hφ
  set W := C.wall (ε / c)
  let Y := ConnectedComponents (P.sheet φ)
  have hmk : ∀ a b : P.sheet φ, (ConnectedComponents.mk a : Y) = ConnectedComponents.mk b ↔
      b.1 ∈ connectedComponentIn (P.sheet φ) a.1 := fun a b => by
    rw [ConnectedComponents.coe_eq_coe, connectedComponentIn_eq_image a.2]
    refine ⟨fun h => ⟨b, ?_, rfl⟩, fun ⟨b', hb', he⟩ => ?_⟩
    · rw [show connectedComponent (⟨a.1, a.2⟩ : P.sheet φ) = connectedComponent b from h]
      exact mem_connectedComponent
    · rw [← Subtype.ext he]
      exact connectedComponent_eq hb'
  let rimSheet : P.rim φ → P.sheet φ := fun l => ⟨l.1, l.2.1.ge, l.2.2⟩
  -- the edge is a quotient of the copies and the band, and the components agree at the seams
  let q₁ : (P.cornerCopy φ c ε true ⊕ P.cornerCopy φ c ε false) ⊕ (P.rim φ × Icc (-W) W) →
      (P.cornerCut φ c ε true).edge :=
    Sum.elim (Sum.elim (fun z => ⟨z.1, cornerCopy_subset_edge _ z.2⟩)
      fun z => ⟨z.1, cornerCopy_subset_edge _ z.2⟩)
      fun p => ⟨(C.line (p.1, p.2.1)).1, (hB.line_mem_edge hφ p.1 (abs_le.2 p.2.2)).1⟩
  let q₂ : (P.cornerCopy φ c ε true ⊕ P.cornerCopy φ c ε false) ⊕ (P.rim φ × Icc (-W) W) → Y :=
    Sum.elim (Sum.elim (fun z => ConnectedComponents.mk (H true z))
      fun z => ConnectedComponents.mk (H false z))
      fun p => ConnectedComponents.mk (rimSheet p.1)
  have hq₁c : Continuous q₁ := continuous_sum_dom.2 ⟨continuous_sum_dom.2
    ⟨continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩,
    (continuous_subtype_val.comp (C.continuous_line.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
  have hq₂c : Continuous q₂ := continuous_sum_dom.2 ⟨continuous_sum_dom.2
    ⟨ConnectedComponents.continuous_coe.comp (H true).continuous,
      ConnectedComponents.continuous_coe.comp (H false).continuous⟩,
    ConnectedComponents.continuous_coe.comp
      ((show Continuous rimSheet from continuous_subtype_val.subtype_mk _).comp continuous_fst)⟩
  have hq₁s : Surjective q₁ := fun ⟨z, hz⟩ => by
    by_cases h0 : P.height z = 0
    · obtain ⟨l, u, hu, rfl⟩ := hB.exists_eq_line hφ hz h0
      exact ⟨Sum.inr (l, ⟨u, abs_le.1 hu⟩), rfl⟩
    · obtain ⟨e, he⟩ := exists_mem_cornerCopy hz h0
      cases e
      exacts [⟨Sum.inl (Sum.inr ⟨z, he⟩), rfl⟩, ⟨Sum.inl (Sum.inl ⟨z, he⟩), rfl⟩]
  have hsheet : ∀ e (z : P.cornerCopy φ c ε e) (p : P.rim φ × Icc (-W) W),
      z.1 = (C.line (p.1, p.2.1)).1 →
        (ConnectedComponents.mk (H e z) : Y) = ConnectedComponents.mk (rimSheet p.1) :=
    fun e z p hzp => ((hmk _ _).2 (hH e z p.1 _ hzp.symm)).symm
  have hfib : ∀ a b, q₁ a = q₁ b → q₂ a = q₂ b := by
    intro a b hab
    have h : (q₁ a).1 = (q₁ b).1 := congrArg Subtype.val hab
    have hne := hB.disjoint_cornerCopy hφ
    rcases a with ((z | z) | p) <;> rcases b with ((z' | z') | p')
    · exact congrArg (fun v => (ConnectedComponents.mk (H true v) : Y)) (Subtype.ext h)
    · exact (hne.ne_of_mem z.2 z'.2 h).elim
    · exact hsheet true z p' h
    · exact (hne.ne_of_mem z'.2 z.2 h.symm).elim
    · exact congrArg (fun v => (ConnectedComponents.mk (H false v) : Y)) (Subtype.ext h)
    · exact hsheet false z p' h
    · exact (hsheet true z' p h.symm).symm
    · exact (hsheet false z' p h.symm).symm
    · have h' := C.isOpenEmbedding_window.injective (Subtype.ext h)
      exact congrArg (fun v => (ConnectedComponents.mk (rimSheet v) : Y)) (Prod.ext_iff.1 h').1
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  have : CompactSpace (P.sheet φ) := isCompact_iff_compactSpace.1
    (P.isCompact_side.of_isClosed_subset
      ((isClosed_le continuous_const P.continuous_height).inter
        (isClosed_eq hφ.contMDiff.continuous continuous_const)) fun z hz => hz.1)
  have : CompactSpace (P.cornerCopy φ c ε true) := (H true).symm.compactSpace
  have : CompactSpace (P.cornerCopy φ c ε false) := (H false).symm.compactSpace
  let ψ : (P.cornerCut φ c ε true).edge → Y := fun z => q₂ (surjInv hq₁s z)
  have hψ : ∀ a, ψ (q₁ a) = q₂ a := fun a => hfib _ _ (surjInv_eq hq₁s _)
  have hψc : Continuous ψ :=
    (hq₁c.isClosedMap.isQuotientMap hq₁c hq₁s).continuous_iff.2 (hq₂c.congr fun a => (hψ a).symm)
  have hA' : IsPreconnected (Subtype.val ⁻¹' A : Set (P.cornerCut φ c ε true).edge) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hAe]
    exact hA
  intro y hy
  have hconst : ψ ⟨y, hAe hy⟩ = ψ ⟨_, hAe h₀⟩ :=
    (hA'.image ψ hψc.continuousOn).subsingleton ⟨⟨y, hAe hy⟩, hy, rfl⟩ ⟨⟨_, hAe h₀⟩, h₀, rfl⟩
  have h0 : ψ ⟨_, hAe h₀⟩ = ConnectedComponents.mk (rimSheet l₀) :=
    hψ (Sum.inr (l₀, ⟨u₀, abs_le.1 hu₀⟩))
  by_cases hy0 : P.height y = 0
  · obtain ⟨l, u, hu, rfl⟩ := hB.exists_eq_line hφ (hAe hy) hy0
    have h1 : ψ ⟨_, hAe hy⟩ = ConnectedComponents.mk (rimSheet l) :=
      hψ (Sum.inr (l, ⟨u, abs_le.1 hu⟩))
    exact Or.inr ⟨l, u, hu, rfl,
      (hmk (rimSheet l₀) (rimSheet l)).1 (h0.symm.trans (hconst.symm.trans h1))⟩
  obtain ⟨e, he⟩ := exists_mem_cornerCopy (hAe hy) hy0
  have h1 : ψ ⟨y, hAe hy⟩ = ConnectedComponents.mk (H e ⟨y, he⟩) := by
    cases e
    exacts [hψ (Sum.inl (Sum.inr ⟨y, he⟩)), hψ (Sum.inl (Sum.inl ⟨y, he⟩))]
  refine Or.inl (mem_iUnion.2 ⟨e, ?_⟩)
  rw [CutCollar.copyOver, mem_connectedComponentIn_homeomorph (H e)
    ⟨_, hB.seamPoint_mem_cornerCopy hφ e l₀⟩ ⟨y, he⟩,
    ← connectedComponentIn_eq (hH e ⟨_, hB.seamPoint_mem_cornerCopy hφ e l₀⟩ l₀ _ rfl)]
  exact (hmk (rimSheet l₀) _).1 (h0.symm.trans (hconst.symm.trans h1))

/-- A disc that is one of the components over a component of the sheet gives one that is either,
with the rim in the old edge. -/
theorem exists_disc_copyOver (hφ : P.IsSheet φ) {e : Bool} {l₀ : P.rim φ} {G : ℂ → N}
    (hG : IsDiscMap G) (hGc : G '' closedBall 0 1 = C.copyOver c ε e l₀)
    (hGs : G '' sphere 0 1 = C.copyOver c ε e l₀ ∩ P.edge) (b : Bool) :
    ∃ D : ℂ → N, IsDiscMap D ∧ D '' closedBall 0 1 = C.copyOver c ε b l₀ ∧
      D '' sphere 0 1 = C.copyOver c ε b l₀ ∩ P.edge := by
  classical
  choose H hHe hH using hB.exists_copyGraph hφ
  set Z := connectedComponentIn (P.sheet φ) l₀.1
  have hZ : ∀ b (v : P.cornerCopy φ c ε b), v.1 ∈ C.copyOver c ε b l₀ ↔ (H b v).1 ∈ Z :=
    fun b v => by
      rw [CutCollar.copyOver, mem_connectedComponentIn_homeomorph (H b)
        ⟨_, hB.seamPoint_mem_cornerCopy hφ b l₀⟩ v,
        ← connectedComponentIn_eq (hH b ⟨_, hB.seamPoint_mem_cornerCopy hφ b l₀⟩ l₀ _ rfl)]
  have hGm : MapsTo G (closedBall 0 1) (P.cornerCopy φ c ε e) := fun z hz =>
    copyOver_subset e l₀ (hGc.le (mem_image_of_mem G hz))
  let g : ℂ → P.cornerCopy φ c ε e := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨G z, hGm hz⟩
    else ⟨G 0, hGm (mem_closedBall_self zero_le_one)⟩
  have hg : ∀ z ∈ closedBall (0 : ℂ) 1, (g z).1 = G z := fun z hz => by simp only [g, dif_pos hz]
  have hgc : ContinuousOn g (closedBall 0 1) :=
    IsInducing.subtypeVal.continuousOn_iff.2 (hG.continuousOn.congr hg)
  let D : ℂ → N := fun z => ((H b).symm (H e (g z))).1
  have hedge : ∀ z ∈ closedBall (0 : ℂ) 1, (D z ∈ P.edge ↔ G z ∈ C.copyOver c ε e l₀ ∩ P.edge) :=
    fun z hz => by
      rw [hHe b, (H b).apply_symm_apply, ← hHe e, hg z hz]
      exact ⟨fun h => ⟨hGc.le (mem_image_of_mem G hz), h⟩, And.right⟩
  have himg : D '' closedBall 0 1 = C.copyOver c ε b l₀ := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ?_
    · rw [mem_preimage, hZ b, (H b).apply_symm_apply, ← hZ e, hg z hz]
      exact hGc.le (mem_image_of_mem G hz)
    · let v : P.cornerCopy φ c ε b := ⟨y, copyOver_subset b l₀ hy⟩
      have hv : ((H e).symm (H b v)).1 ∈ C.copyOver c ε e l₀ := by
        rw [hZ e, (H e).apply_symm_apply, ← hZ b]
        exact hy
      obtain ⟨z, hz, hzv⟩ := hGc.ge hv
      refine ⟨z, hz, ?_⟩
      simp only [D, show g z = (H e).symm (H b v) from Subtype.ext ((hg z hz).trans hzv),
        Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, v]
  refine ⟨D, ⟨continuous_subtype_val.comp_continuousOn ((H b).symm.continuous.comp_continuousOn
    ((H e).continuous.comp_continuousOn hgc)), fun z hz w hw h => ?_⟩, himg,
    Subset.antisymm ?_ ?_⟩
  · have h' := (H e).injective ((H b).symm.injective (Subtype.ext h))
    exact hG.injOn hz hw (by rw [← hg z hz, ← hg w hw, h'])
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := sphere_subset_closedBall hz
    exact ⟨himg.le (mem_image_of_mem _ hz'),
      (hedge z hz').2 (hGs.le (mem_image_of_mem G hz))⟩
  · rintro y ⟨hy, hy0⟩
    obtain ⟨z, hz, rfl⟩ := himg.ge hy
    obtain ⟨w, hw, hwz⟩ := hGs.ge ((hedge z hz).1 hy0)
    exact ⟨w, hw, by rw [hG.injOn (sphere_subset_closedBall hw) hz hwz]⟩

end Bounds.IsThin

end CutCollar

end Canon.Sutured

end

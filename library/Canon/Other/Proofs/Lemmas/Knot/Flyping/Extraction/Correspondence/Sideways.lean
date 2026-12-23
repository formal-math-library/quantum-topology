import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Chords
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.FaceParity
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Rounds

/-!
# The sides of the second system seen from the first frame

Next to each item of the second system, in either direction along the boundary of its face, the
surface has one side in the first frame. With a potential on the path this gives one value along
each side of an arc, as the parity of a chord changes only at its ends round the face.

## Main definitions

* `Canon.Flyping.FrameCells.HasSideAt`: the side next to an item in one direction.

## Main results

* `Canon.Flyping.FrameCells.IsDrawn.exists_sideEdge`
* `Canon.Flyping.FrameCells.IsDrawn.side_ne`
* `Canon.Flyping.FrameCells.IsDrawn.add_eq_of_sameSide`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Relation Filter Topology
open Function (iterate_add_apply iterate_succ_apply' iterate_zero)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C₁ C₂ : Type} {F₁ : Frame C₁} {F₂ : Frame C₂} {S₁ : FrameCells F₁ E}
  {S₂ : FrameCells F₂ E} {R R₂ : Finset (Finset E)} {M₁ : Marks F₁} {A₂ : ArcSystem F₂}
  {Tr₂ : S₂.Trace S₁.whiteTriangles A₂.toMarks} {node : A₂.FaceItem → E}
  {side : Finset E → Bool} {x : E} {d : Finset E → ZMod 2}

/-- The triangles met next to an item towards the target of one of its sides have one side. -/
def HasSideAt (R : Finset (Finset E)) (side : Finset E → Bool) {M : Marks F₂}
    {T : Finset (Finset E)} (Tr : S₂.Trace T M) (node : M.FaceItem → E) (i : M.FaceItem)
    (b σ : Bool) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ R,
    node i + t • (sideTarget Tr node i b - node i) ∈ convexHull ℝ (s : Set E) → side s = σ

/-- An edge with inner points in a direction points there. -/
private theorem exists_pos_smul {g : Finset E} {y u : E} (hg : g.card = 2) (hy : y ∈ g)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • u ∈ openFace g) :
    ∃ q, g = {y, q} ∧ y ≠ q ∧ ∃ r : ℝ, 0 < r ∧ u = r • (q - y) := by
  obtain ⟨q, hq⟩ := card_eq_one.1 (show (g.erase y).card = 1 by rw [card_erase_of_mem hy, hg])
  have hgq : g = {y, q} := by rw [← insert_erase hy, hq]
  have hyq : y ≠ q := fun e => (mem_erase.1 (hq ▸ mem_singleton_self q : q ∈ g.erase y)).1 e.symm
  obtain ⟨t, ⟨w, hw, hw₁, hwt⟩, (ht : 0 < t)⟩ := (hev.and self_mem_nhdsWithin).exists
  subst hgq
  rw [sum_pair hyq] at hw₁ hwt
  refine ⟨q, rfl, hyq, w q / t, div_pos (hw q (by simp)) ht, ?_⟩
  refine smul_right_injective E ht.ne' ?_
  show t • u = t • ((w q / t) • (q - y))
  rw [smul_smul, mul_div_cancel₀ _ ht.ne', ← add_right_inj y, ← hwt,
    show w y = 1 - w q by linarith]
  module

namespace IsDrawn

variable (hA : S₂.IsDrawn R₂ A₂ Tr₂ node) (h : S₁.IsCut S₂.whiteTriangles R)
  (hparts : ∀ l, IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
  (hlink : S₂.linkSet = S₁.linkSet) (hred₂ : F₂.IsReduced)
  (hs : Sided R (S₁.cutGraph R) side)
  (hU : ∀ k j, j < Tr₂.rimLength k → IsCutSegment R (Tr₂.rim k j) (Tr₂.rim k (j + 1)))

include hA h hparts hlink hred₂ in
/-- The items are vertices of the cut. -/
theorem node_mem_cut (i : A₂.FaceItem) : node i ∈ vertices R := by
  obtain ⟨g, hg, hig⟩ := (hA.linked_facePaths h hparts hlink hred₂ i).1
  obtain ⟨-, s, hs, hgs⟩ := mem_edges.1 (whiteGraph_subset_edges (facePaths_subset hg))
  exact mem_vertices.2 ⟨s, hs, hgs hig⟩

include hA h hparts hlink hred₂ hs hU in
/-- **The edge on a side of an item** is on the boundary of the part of its face, and the
triangles at it have one side. -/
theorem exists_sideEdge (i : A₂.FaceItem) (b : Bool) :
    ∃ g ∈ boundary (surfacePart R (S₂.white (A₂.faceCorner i))), ∃ σ,
      g ∈ edges R ∧ node i ∈ g ∧ sideTarget Tr₂ node i b ≠ node i ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, node i + t • (sideTarget Tr₂ node i b - node i) ∈ openFace g) ∧
      (∀ s ∈ R, g ⊆ s → side s = σ) ∧ HasSideAt R side Tr₂ node i b σ := by
  classical
  set l := A₂.faceCorner i
  set u := sideTarget Tr₂ node i b
  -- the segment that holds both
  obtain ⟨a, f, hcut, hxs, hf, hne⟩ : ∃ a, ∃ f : Finset E, IsCutSegment R a u ∧
      node i ∈ segment ℝ a u ∧
      ((f = {a, u} ∧ ∃ c, f ∈ chainEdges (S₂.axis c) (S₂.axisLength c) ∧
          EqvGen (fun a b => F₂.whiteNext a = b) (c, l.2) l ∧ c = l.1) ∨
        (f = {a, u} ∧ ∃ e, f ∈ chainEdges (Tr₂.rim e) (Tr₂.rimLength e) ∧
          F₂.under e = l)) ∧ u ≠ node i := by
    rcases i with p | v
    · obtain ⟨hj0, hj1⟩ := Tr₂.endPlace_mem p
      obtain ⟨m, hm⟩ : ∃ m, Tr₂.endPlace p = m + 1 := ⟨Tr₂.endPlace p - 1, by omega⟩
      rw [hm] at hj1
      cases b
      · have hu : u = Tr₂.rim p.1 (m + 1 + 1) := by simp [u, sideTarget, hm]
        refine ⟨Tr₂.rim p.1 (m + 1), {Tr₂.rim p.1 (m + 1), u}, hu ▸ hU _ _ hj1, ?_,
          .inr ⟨rfl, p.1, hu ▸ Tr₂.step_mem hj1, rfl⟩, ?_⟩
        · rw [hA.node_end, hm]; exact left_mem_segment ℝ _ _
        · rw [hA.node_end, hm, hu]; exact (Tr₂.rim_ne hj1).symm
      · have hu : u = Tr₂.rim p.1 m := by simp [u, sideTarget, hm]
        refine ⟨Tr₂.rim p.1 (m + 1), {Tr₂.rim p.1 (m + 1), u}, hu ▸ (hU _ _ (by omega)).symm, ?_,
          .inr ⟨rfl, p.1, hu ▸ (pair_comm (Tr₂.rim p.1 m) _ ▸ Tr₂.step_mem (by omega)), rfl⟩, ?_⟩
        · rw [hA.node_end, hm]; exact left_mem_segment ℝ _ _
        · rw [hA.node_end, hm, hu]; exact Tr₂.rim_ne (by omega)
    · obtain ⟨ε, hε, hx, -⟩ := hA.exists_axis v
      obtain ⟨j, a, ha, hj, hxa⟩ := S₂.exists_combo_of_mem_axis hε hx
      have hfl : ⌊S₂.axisPlace v.1.1 (node (.inr v))⌋₊ = j := by
        rw [hxa, S₂.axisPlace_eq hj ha,
          Nat.floor_eq_iff (by linarith [ha.1, (j.cast_nonneg : (0 : ℝ) ≤ j)])]
        constructor <;> linarith [ha.1, ha.2]
      have hmem : ({S₂.axis v.1.1 j, S₂.axis v.1.1 (j + 1)} : Finset E) ∈
          chainEdges (S₂.axis v.1.1) (S₂.axisLength v.1.1) :=
        mem_image.2 ⟨j, mem_range.2 hj, rfl⟩
      have hseg : node (.inr v) ∈ segment ℝ (S₂.axis v.1.1 j) (S₂.axis v.1.1 (j + 1)) :=
        ⟨1 - a, a, by linarith [ha.2], ha.1.le, by ring, hxa.symm⟩
      obtain ⟨he2, τ, hτw, -, hsub⟩ := exists_white_of_mem_axis hmem false
      have hτT := (mem_whiteTriangles (S := S₂)).2 ⟨_, hτw⟩
      have hcut : IsCutSegment R (S₂.axis v.1.1 j) (S₂.axis v.1.1 (j + 1)) := by
        have hsegeq : segment ℝ (S₂.axis v.1.1 j) (S₂.axis v.1.1 (j + 1)) =
            convexHull ℝ (({S₂.axis v.1.1 j, S₂.axis v.1.1 (j + 1)} : Finset E) : Set E) := by
          rw [coe_pair, convexHull_pair]
        refine ⟨S₂.axis_ne hj, hsegeq ▸ (convexHull_mono (coe_subset.2 hsub)).trans
          (h.refinement.subset_space τ hτT), fun s hs' W hW hz w hw => ?_⟩
        rw [hsegeq] at hz ⊢
        set r := s.filter (0 < W ·)
        have hzero : ∀ u ∈ s, u ∉ r → W u = 0 := fun u hu hur =>
          le_antisymm (not_lt.1 fun h0 => hur (mem_filter.2 ⟨hu, h0⟩)) (hW.nonneg u)
        have hzr : ∑ u ∈ s, W u • u ∈ openFace r := by
          refine ⟨W, fun u hu => (mem_filter.1 hu).2, ?_, ?_⟩
          · rw [← hW.sum_eq]; exact sum_subset (filter_subset _ _) hzero
          · exact sum_subset (filter_subset _ _) fun u hu hur => by rw [hzero u hu hur, zero_smul]
        have hws : w ∈ s := by_contra fun hws => hw.ne' (hW.eq_zero w hws)
        exact h.refinement.convexHull_subset_of_mem h.isTransverse.isEmbedded
          (IsEmbedded.mem_complex.2 ⟨by simp, τ, hτT, hsub⟩)
          ⟨⟨w, mem_filter.2 ⟨hws, hw⟩⟩, s, hs', filter_subset _ _⟩ hzr hz
          (subset_convexHull ℝ _ (mem_coe.2 (mem_filter.2 ⟨hws, hw⟩)))
      cases b
      · have hu : u = S₂.axis v.1.1 j := by simp [u, sideTarget, hfl]
        refine ⟨S₂.axis v.1.1 (j + 1), {S₂.axis v.1.1 (j + 1), u}, hu ▸ hcut.symm,
          hu ▸ segment_symm ℝ (S₂.axis v.1.1 j) _ ▸ hseg,
          .inl ⟨rfl, v.1.1, hu ▸ pair_comm (S₂.axis v.1.1 j) _ ▸ hmem, .refl _, rfl⟩, ?_⟩
        rw [hu, hxa]
        intro e
        have : a • (S₂.axis v.1.1 (j + 1) - S₂.axis v.1.1 j) = 0 := by
          rw [← sub_eq_zero] at e; rw [← neg_eq_zero, ← e]; module
        exact S₂.axis_ne hj (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ha.1.ne')).symm
      · have hu : u = S₂.axis v.1.1 (j + 1) := by simp [u, sideTarget, hfl]
        refine ⟨S₂.axis v.1.1 j, {S₂.axis v.1.1 j, u}, hu ▸ hcut, hu ▸ hseg,
          .inl ⟨rfl, v.1.1, hu ▸ hmem, .refl _, rfl⟩, ?_⟩
        rw [hu, hxa]
        intro e
        have : (1 - a) • (S₂.axis v.1.1 (j + 1) - S₂.axis v.1.1 j) = 0 := by
          rw [← sub_eq_zero] at e; rw [← e]; module
        exact S₂.axis_ne hj
          (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (sub_pos.2 ha.2).ne')).symm
  obtain ⟨g, hg, hxg, hev⟩ := hcut.exists_germ h.refinement.isEmbedded
    (hA.node_mem_cut h hparts hlink hred₂ i) hxs hne.symm
  obtain ⟨hgE, hgseg⟩ := mem_subedges.1 hg
  obtain ⟨m, hm⟩ := openFace_nonempty (s := g) ⟨_, hxg⟩
  have hfseg : f = {a, u} := hf.elim (·.1) (·.1)
  have hmf : m ∈ convexHull ℝ (f : Set E) := by
    rw [hfseg, coe_pair, convexHull_pair]
    exact convexHull_min hgseg (convex_segment _ _) (openFace_subset_convexHull _ hm)
  -- it lies on the boundary of the face
  have hmb : ∃ f₀ ∈ boundary (S₂.white l), m ∈ convexHull ℝ (f₀ : Set E) := by
    rcases hf with ⟨-, c, hc, hcl, -⟩ | ⟨-, e, he, hel⟩
    · exact ⟨f, (mem_boundary_white l f).2 (.inl ⟨(c, l.2), hcl, hc⟩), hmf⟩
    · obtain ⟨f₀, hf₀, hmf₀⟩ :=
        Set.mem_iUnion₂.1 ((Tr₂.rim_space e).le (Set.mem_biUnion he hmf))
      exact ⟨f₀, (mem_boundary_white l f₀).2 (.inr ⟨e, hel ▸ .refl _, hf₀⟩), hmf₀⟩
  obtain ⟨f₀, hf₀, hmf₀⟩ := hmb
  obtain ⟨g', hg', hmg'⟩ :=
    Set.mem_iUnion₂.1 ((hparts l).boundary_subset_space f₀ hf₀ hmf₀)
  obtain ⟨w, hw, hw₁, hwm⟩ := hm
  obtain rfl : g = g' := h.refinement.isEmbedded.edge_eq_of_mem_openFace hgE (by
    obtain ⟨h2, s, hs', hgs⟩ := mem_edges.1 (boundary_subset_edges hg')
    exact mem_edges.2 ⟨h2, s, surfacePart_subset hs', hgs⟩) hw hw₁ (hwm ▸ hmg')
  -- it is no edge of the graph off the boundary
  have hone : ∀ s ∈ R, g ⊆ s → ∀ t ∈ R, g ⊆ t → side s = side t := by
    intro s hsR hgs t htR hgt
    by_contra hne'
    have hst : s ≠ t := fun e => hne' (e ▸ rfl)
    have hgG := (hs.side_ne_iff g hgE s hsR t htR hgs hgt hst).1 hne'
    have hgb : g ∉ boundary R := fun hb => hst (card_le_one.1 (mem_filter.1 hb).2.le s
      (mem_filter.2 ⟨hsR, hgs⟩) t (mem_filter.2 ⟨htR, hgt⟩))
    obtain ⟨hml, a₀, ha₀, -, -, hma₀, -, -, -, -⟩ :=
      h.exists_openFace hgG hgb (m := m) ⟨w, hw, hw₁, hwm⟩
    rcases hf with ⟨-, c, hc, -, -⟩ | ⟨-, e, he, -⟩
    · obtain ⟨hf2, τ, hτw, -, hfτ⟩ := exists_white_of_mem_axis hc false
      have := card_le_card (h.isTransverse.isEmbedded.subset_of_mem_openFace ha₀
        (mem_whiteTriangles.2 ⟨_, hτw⟩) subset_rfl hfτ hma₀ hmf)
      rw [h.isTransverse.isEmbedded.card_eq a₀ ha₀] at this
      omega
    · exact hml (hlink ▸ Tr₂.convexHull_subset_linkSet he hmf)
  obtain ⟨-, s₀, hs₀, hgs₀⟩ := mem_edges.1 hgE
  refine ⟨g, hg', side s₀, hgE, hxg, hne, hev, fun s hsR hgs => hone s hsR hgs s₀ hs₀ hgs₀, ?_⟩
  filter_upwards [hev] with t ht s hsR hts
  exact hone s hsR (h.refinement.isEmbedded.subset_of_mem_openFace hs₀ hsR hgs₀ subset_rfl ht hts)
    s₀ hs₀ hgs₀

include hA h hparts hlink hred₂ hs hU in
/-- The side is one. -/
theorem hasSideAt_unique {i : A₂.FaceItem} {b σ σ' : Bool} (hσ : HasSideAt R side Tr₂ node i b σ)
    (hσ' : HasSideAt R side Tr₂ node i b σ') : σ = σ' := by
  obtain ⟨g, -, -, hgE, -, -, hev, -, -⟩ := hA.exists_sideEdge h hparts hlink hred₂ hs hU i b
  obtain ⟨-, s, hsR, hgs⟩ := mem_edges.1 hgE
  obtain ⟨t, ht, ht₁, ht₂⟩ := (hev.and (hσ.and hσ')).exists
  have := convexHull_mono (coe_subset.2 hgs) (openFace_subset_convexHull _ ht)
  exact (ht₁ s hsR this).symm.trans (ht₂ s hsR this)

include hA h hparts hlink hred₂ hs hU in
/-- The two sides of an item lie on two edges. -/
theorem sideEdge_ne (i : A₂.FaceItem) {g : Finset E} (hgE : g ∈ edges R) (hig : node i ∈ g)
    (hf : ∀ᶠ t : ℝ in 𝓝[>] 0, node i + t • (sideTarget Tr₂ node i false - node i) ∈ openFace g)
    {g' : Finset E}
    (ht : ∀ᶠ t : ℝ in 𝓝[>] 0, node i + t • (sideTarget Tr₂ node i true - node i) ∈ openFace g') :
    g ≠ g' := by
  rintro rfl
  obtain ⟨-, -, -, -, -, hne, -⟩ := hA.exists_sideEdge h hparts hlink hred₂ hs hU i false
  obtain ⟨q, hq, hxq, r, hr, hrf⟩ := exists_pos_smul (mem_edges.1 hgE).1 hig hf
  obtain ⟨q', hq', hxq', r', hr', hrt⟩ := exists_pos_smul (mem_edges.1 hgE).1 hig ht
  obtain rfl : q' = q := by
    have : q' ∈ ({node i, q} : Finset E) := by rw [← hq, hq']; simp
    simpa [hxq'.symm] using this
  have hrel : sideTarget Tr₂ node i false - node i =
      (r / r') • (sideTarget Tr₂ node i true - node i) := by
    rw [hrt, hrf, smul_smul, div_mul_cancel₀ _ hr'.ne']
  rcases i with p | v
  · obtain ⟨hj0, hj1⟩ := Tr₂.endPlace_mem p
    obtain ⟨m, hm⟩ : ∃ m, Tr₂.endPlace p = m + 1 := ⟨Tr₂.endPlace p - 1, by omega⟩
    rw [hm] at hj1
    simp only [sideTarget, hm, cond_false, cond_true, Nat.add_sub_cancel, hA.node_end] at hrel hne
    set X := Tr₂.rim p.1 (m + 1)
    set U := Tr₂.rim p.1 (m + 1 + 1)
    set V := Tr₂.rim p.1 m
    obtain ⟨t, ht0, ht1⟩ := exists_between (show (0 : ℝ) < min 1 (r' / r) from
      lt_min one_pos (div_pos hr' hr))
    have ht2 := (lt_min_iff.1 ht1)
    set y := X + t • (U - X) with hy
    have hye : y = X + (t * (r / r')) • (V - X) := by rw [hy, hrel, smul_smul]
    have htt : t * (r / r') ≤ 1 := by
      calc t * (r / r') ≤ r' / r * (r / r') :=
            mul_le_mul_of_nonneg_right ht2.2.le (div_pos hr hr').le
        _ = 1 := by field_simp
    have hedge : ∀ j, j < Tr₂.rimLength p.1 →
        ({Tr₂.rim p.1 j, Tr₂.rim p.1 (j + 1)} : Finset E) ∈ edges S₁.whiteTriangles := fun j hj =>
      boundary_subset_edges ((Tr₂.mem_boundary _).2 ⟨p.1, Tr₂.step_mem hj⟩)
    have hy₁ : y ∈ convexHull ℝ (↑({X, U} : Finset E) : Set E) := by
      rw [coe_pair, convexHull_pair]
      exact (convex_segment X U).add_smul_sub_mem (left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _) ⟨ht0.le, ht2.1.le⟩
    have hy₂ : y ∈ convexHull ℝ (↑({V, X} : Finset E) : Set E) := by
      rw [coe_pair, convexHull_pair, hye]
      exact (convex_segment V X).add_smul_sub_mem (right_mem_segment ℝ _ _)
        (left_mem_segment ℝ _ _) ⟨(mul_pos ht0 (div_pos hr hr')).le, htt⟩
    have hdiff : ({X, U} : Finset E) ≠ {V, X} := fun e => by
      have : U ∈ ({V, X} : Finset E) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' <;>
        have := Tr₂.rim_injOn p.1 (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h' <;>
        omega
    have hmem := hA.isCut.isTransverse.isEmbedded.mem_of_mem_two_edges (hedge _ hj1)
      (hedge m (by omega)) hdiff hy₁ hy₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e
    · rw [hy, add_eq_left, smul_eq_zero] at e
      exact e.elim ht0.ne' fun e => hne (sub_eq_zero.1 e)
    · have : (1 - t) • (U - X) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero, ← add_left_inj X]
        rw [hy, add_comm] at e
        rw [sub_add_cancel, e]
      rcases smul_eq_zero.1 this with e' | e'
      · linarith [ht2.1]
      · exact hne (sub_eq_zero.1 e')
  · obtain ⟨ε, hε, hx, -⟩ := hA.exists_axis v
    obtain ⟨j, a, ha, hj, hxa⟩ := S₂.exists_combo_of_mem_axis hε hx
    have hfl : ⌊S₂.axisPlace v.1.1 (node (.inr v))⌋₊ = j := by
      rw [hxa, S₂.axisPlace_eq hj ha,
        Nat.floor_eq_iff (by linarith [ha.1, (j.cast_nonneg : (0 : ℝ) ≤ j)])]
      constructor <;> linarith [ha.1, ha.2]
    simp only [sideTarget, hfl, cond_false, cond_true, add_zero] at hrel
    rw [hxa] at hrel
    have : (a + r / r' * (1 - a)) • (S₂.axis v.1.1 (j + 1) - S₂.axis v.1.1 j) = 0 := by
      rw [← sub_eq_zero] at hrel
      rw [← neg_eq_zero, ← hrel]
      module
    rcases smul_eq_zero.1 this with e | e
    · have := mul_pos (div_pos hr hr') (sub_pos.2 ha.2)
      linarith [ha.1]
    · exact S₂.axis_ne hj (sub_eq_zero.1 e).symm

variable (hred₁ : F₁.IsReduced) (Tr₁ : S₁.Trace S₂.whiteTriangles M₁)

include hA h hlink hred₂ hred₁ Tr₁ in
/-- At an item all white edges have one value. -/
theorem value_at_node (hd : S₁.PathMarks R x d) (i : A₂.FaceItem)
    (hxi : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node i)) {e g : Finset E}
    (he : e ∈ S₁.whiteGraph R) (hie : node i ∈ e) (hg : g ∈ S₁.whiteGraph R) (hig : node i ∈ g) :
    d e = d g := by
  classical
  by_cases hne : e = g
  · rw [hne]
  rcases i with p | v
  · have hlinkp : node (.inl p) ∈ S₁.linkSet := by
      rw [hA.node_end, ← hlink]
      exact Tr₂.rim_mem_linkSet (Tr₂.endPlace_mem p).2.le
    obtain ⟨q, hq⟩ := h.exists_end_of_mem_linkSet Tr₁ he hie hlinkp
    exact absurd (card_le_one.1 (h.card_whiteGraph_end Tr₁ q).le e
      (mem_filter.2 ⟨he, hq ▸ hie⟩) g (mem_filter.2 ⟨hg, hq ▸ hig⟩)) hne
  · obtain ⟨ε, hε, hx, -⟩ := hA.exists_axis v
    have := hd.add_eq (h.card_whiteGraph_le hred₁ Tr₁ _) hxi hne he hie hg hig
    rwa [axisMark_of_mem_axis h.isTransverse hred₂ hlink hε hx, CharTwo.add_eq_zero] at this

variable (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S₁.parity z = 0)) [Finite C₂]

open Classical in
include hA h hparts hlink hred₁ hred₂ hs hU Tr₁ hpar in
/-- **Across a chord** the side and the value go to the other side of the mate, and the two sides
of an item differ. -/
theorem add_eq_faceMate (hd : S₁.PathMarks R x d) {i : A₂.FaceItem}
    (hxi : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node i)) {b σ σ' σ'' : Bool}
    (hσ : HasSideAt R side Tr₂ node i b σ)
    (hσ' : HasSideAt R side Tr₂ node (A₂.faceMate i) (!b) σ')
    (hσ'' : HasSideAt R side Tr₂ node i (!b) σ'') {e e' : Finset E} (he : e ∈ S₁.whiteGraph R)
    (hie : node i ∈ e) (he' : e' ∈ S₁.whiteGraph R) (hie' : node (A₂.faceMate i) ∈ e') :
    (bif σ then 1 else 0) + d e = (bif σ' then 1 else 0) + d e' ∧ σ ≠ σ'' := by
  set l := A₂.faceCorner i
  set m := A₂.faceMate i
  set P := surfacePart R (S₂.white l)
  have hl := hparts l
  have hm_on : EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner m) l :=
    (A₂.faceMate_same i).symm
  have hPeq : surfacePart R (S₂.white (A₂.faceCorner m)) = P := by rw [white_eq hm_on]
  obtain ⟨L⟩ := hA.nonempty_faceRound hred₂ l
  have hne : node i ≠ node m := fun e =>
    A₂.faceMate_ne i (L.node_injective i m (.refl _) hm_on e).symm
  choose G hGb Gs hGE hGn hGne hGev hGside hGhas using
    fun p b => hA.exists_sideEdge h hparts hlink hred₂ hs hU p b
  have hGP : ∀ p, p = i ∨ p = m → ∀ b, G p b ∈ boundary P := by
    rintro p (rfl | rfl) b
    exacts [hGb _ b, hPeq ▸ hGb m b]
  obtain ⟨π, c, hjump, hc⟩ := hA.exists_faceParity h hparts hlink hred₁ hred₂ Tr₁ hs hpar hd hxi
    hne fun p hp => mem_vertices.2 ⟨G p false, hGP p hp false, hGn p false⟩
  -- the parity on the boundary
  let ρ : Finset E → ZMod 2 := coboundary P π
  have hρ : ∀ f ∈ boundary P, ∃ s ∈ P, f ⊆ s ∧ ρ f = π s := fun f hf => by
    obtain ⟨s, hs'⟩ := card_eq_one.1 ((mem_filter.1 hf).2 : (P.filter (f ⊆ ·)).card = 1)
    obtain ⟨hsP, hfs⟩ := mem_filter.1 (hs' ▸ mem_singleton_self s : s ∈ P.filter (f ⊆ ·))
    exact ⟨s, hsP, hfs, by simp only [ρ, coboundary, hs', sum_singleton]⟩
  have hPE : boundary P ⊆ edges R := fun f hf => by
    obtain ⟨h2, s, hs', hfs⟩ := mem_edges.1 (boundary_subset_edges hf)
    exact mem_edges.2 ⟨h2, s, surfacePart_subset hs', hfs⟩
  have hspace : edgeSpace (boundary (S₂.white l)) ⊆
      ⋃ f ∈ boundary P, convexHull ℝ (f : Set E) :=
    Set.iUnion₂_subset fun f hf => hl.boundary_subset_space f hf
  have hrun : ∀ K : Set E, IsPreconnected K → K ⊆ edgeSpace (boundary (S₂.white l)) →
      (∀ q, EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner q) l → node q ∉ K) →
      ∀ f ∈ boundary P, ∀ g ∈ boundary P, ∀ y ∈ K, ∀ z ∈ K, y ∈ convexHull ℝ (f : Set E) →
        z ∈ convexHull ℝ (g : Set E) → ρ f = ρ g := by
    intro K hK hKs hKn f hf g hg y hy z hz hyf hzg
    refine h.refinement.isEmbedded.eq_of_preconnected hPE hK (hKs.trans hspace) ρ
      (fun f hf g hg v hvK hvf hvg => ?_) hf hg hy hz hyf hzg
    rcases eq_or_ne f g with rfl | hfg
    · rfl
    obtain ⟨s, hs', hfs, hρf⟩ := hρ f hf
    obtain ⟨t, ht, hgt, hρg⟩ := hρ g hg
    have := hjump v f g hf hg hfg hvf hvg s hs' t ht hfs hgt
    rw [if_neg ?_, CharTwo.add_eq_zero] at this
    · rw [hρf, hρg, this]
    · rintro (rfl | rfl)
      exacts [hKn i (.refl _) hvK, hKn m hm_on hvK]
  -- the value of a gap
  let gv : A₂.Gap → ZMod 2 := fun g =>
    if hg : ∃ f ∈ boundary P, L.mid g ∈ convexHull ℝ (f : Set E) then ρ hg.choose else 0
  have hgv : ∀ (g : A₂.Gap) (K : Set E), IsPreconnected K →
      K ⊆ edgeSpace (boundary (S₂.white l)) →
      (∀ q, EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner q) l → node q ∉ K) →
      L.mid g ∈ K → ∀ f ∈ boundary P, ∀ y ∈ K, y ∈ convexHull ℝ (f : Set E) → gv g = ρ f := by
    intro g K hK hKs hKn hgK f hf y hy hyf
    obtain ⟨f₀, hf₀, hmf₀⟩ := Set.mem_iUnion₂.1 (hspace (hKs hgK))
    have hex : ∃ f ∈ boundary P, L.mid g ∈ convexHull ℝ (f : Set E) := ⟨f₀, hf₀, hmf₀⟩
    simp only [gv, dif_pos hex]
    exact hrun K hK hKs hKn _ hex.choose_spec.1 f hf _ hgK y hy hex.choose_spec.2 hyf
  have hgvG : ∀ p, EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner p) l → ∀ b,
      G p b ∈ boundary P ∧ gv (A₂.sideGap p b) = ρ (G p b) := by
    intro p hp b
    have hGp : G p b ∈ boundary P := by
      have := hGb p b
      rwa [white_eq hp] at this
    obtain ⟨t, ⟨K, hK, hKs, hKn, hgK, hyK⟩, hy⟩ := ((L.path p hp b).and (hGev p b)).exists
    exact ⟨hGp, hgv _ K hK hKs hKn hgK _ hGp _ hyK (openFace_subset_convexHull _ hy)⟩
  have hgap : ∀ p, EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner p) l →
      gv (A₂.faceBefore p) + gv (A₂.faceAfter p) = if p = i ∨ p = m then 1 else 0 := by
    intro p hp
    obtain ⟨hf, hf'⟩ := hgvG p hp false
    obtain ⟨ht, ht'⟩ := hgvG p hp true
    obtain ⟨s, hs', hfs, hρf⟩ := hρ _ hf
    obtain ⟨t, ht₀, hgt, hρg⟩ := hρ _ ht
    simp only [Marks.sideGap, cond_false, cond_true] at hf' ht'
    rw [hf', ht', hρf, hρg, hjump (node p) _ _ hf ht
      (hA.sideEdge_ne h hparts hlink hred₂ hs hU p (hGE p false) (hGn p false) (hGev p false)
        (hGev p true)) (hGn p false) (hGn p true) s hs' t ht₀ hfs hgt]
    refine if_congr ⟨fun hp' => hp'.imp (L.node_injective p i hp (.refl _))
      (L.node_injective p m hp hm_on), ?_⟩ rfl rfl
    rintro (rfl | rfl) <;> simp [m]
  -- going round from the gap after the item
  have : Finite A₂.Gap := Finite.of_equiv _ A₂.gapEquiv.symm
  have hround : gv (A₂.faceAfter i) = gv (A₂.faceBefore m) := by
    let next : Equiv.Perm {g // A₂.IsFaceGap g} :=
      Equiv.ofBijective A₂.faceNext (Finite.injective_iff_bijective.1 A₂.faceNext_injective)
    set a := A₂.faceNext (A₂.beforeGap i)
    have hhit : ∃ n, A₂.faceNext^[n] a = A₂.beforeGap i ∨ A₂.faceNext^[n] a = A₂.beforeGap m := by
      have hk := orderOf_pos next
      refine ⟨orderOf next - 1, .inl ?_⟩
      rw [show a = A₂.faceNext^[1] (A₂.beforeGap i) from rfl, ← iterate_add_apply,
        Nat.sub_add_cancel hk]
      have := congrArg (fun f : Equiv.Perm {g // A₂.IsFaceGap g} => f (A₂.beforeGap i))
        (pow_orderOf_eq_one next)
      rwa [Equiv.Perm.coe_pow] at this
    have hon : ∀ n, A₂.WhiteGapOn l (A₂.faceNext^[n] a).1 := by
      have hbefore : ∀ p, EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner p) l ↔
          A₂.WhiteGapOn l (A₂.beforeGap p).1 := by rintro (p | v) <;> rfl
      have hafter : ∀ p, EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner p) l ↔
          A₂.WhiteGapOn l (A₂.faceAfter p) := by rintro (p | v) <;> rfl
      intro n
      induction n with
      | zero =>
        rw [iterate_zero, id_eq, A₂.faceNext_beforeGap i]
        exact (hafter i).1 (.refl _)
      | succ n ih =>
        rw [iterate_succ_apply']
        set g := A₂.faceNext^[n] a
        rcases A₂.faceSeam_faceNext g with ⟨p, hp⟩ | hseam
        · rw [← hp, A₂.faceNext_beforeGap]
          exact (hafter p).1 ((hbefore p).2 (hp ▸ ih))
        · generalize g.1 = u, (A₂.faceNext g).1 = w at hseam ih
          rcases hseam with ⟨k⟩ | ⟨k⟩
          · simpa [Marks.WhiteGapOn] using ih
          · exact (EqvGen.rel _ _ (by simp [Frame.whiteNext]) :
              EqvGen (fun a b => F₂.whiteNext a = b) (F₂.under (Frame.flip k)) k).symm.trans _ _ _ ih
    -- before the first such gap the value stays
    have hstay : ∀ n, (∀ j < n, A₂.faceNext^[j] a ≠ A₂.beforeGap i ∧
        A₂.faceNext^[j] a ≠ A₂.beforeGap m) →
        gv (A₂.faceNext^[n] a).1 = gv (A₂.faceAfter i) := by
      intro n
      induction n with
      | zero => intro; rw [iterate_zero, id_eq, A₂.faceNext_beforeGap i]
      | succ n ih =>
        intro hn
        rw [iterate_succ_apply', ← ih fun j hj => hn j (by omega)]
        obtain ⟨hni, hnm⟩ := hn n (Nat.lt_succ_self n)
        set g := A₂.faceNext^[n] a
        rcases A₂.faceSeam_faceNext g with ⟨p, hp⟩ | hseam
        · have hp_on : EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner p) l := by
            have := hon n
            rw [show A₂.faceNext^[n] a = g from rfl, ← hp] at this
            rcases p with p | v <;> exact this
          have hp' := hgap p hp_on
          rw [if_neg (fun hp' => hp'.elim (fun e => hni (hp.symm.trans (e ▸ rfl)))
            (fun e => hnm (hp.symm.trans (e ▸ rfl)))), CharTwo.add_eq_zero] at hp'
          rw [← hp, A₂.faceNext_beforeGap, A₂.beforeGap_val]
          exact hp'.symm
        · obtain ⟨K, hK, hKs, hKn, hgK, hg'K⟩ := L.seam _ _ hseam (hon n)
          obtain ⟨f, hf, hgf⟩ := Set.mem_iUnion₂.1 (hspace (hKs hgK))
          rw [hgv _ K hK hKs hKn hgK f hf _ hgK hgf, hgv _ K hK hKs hKn hg'K f hf _ hgK hgf]
    have hn := hstay (Nat.find hhit) fun j hj => not_or.1 (Nat.find_min hhit hj)
    rcases Nat.find_spec hhit with hh | hh <;> rw [hh, A₂.beforeGap_val] at hn
    · have := hgap i (.refl _)
      rw [if_pos (.inl rfl), hn, CharTwo.add_self_eq_zero] at this
      exact absurd this zero_ne_one
    · exact hn.symm
  have hgi := hgap i (.refl _)
  have hgm := hgap m hm_on
  rw [if_pos (.inl rfl)] at hgi
  rw [if_pos (.inr rfl)] at hgm
  have hmate : gv (A₂.sideGap i b) = gv (A₂.sideGap m (!b)) := by
    cases b
    · simp only [Marks.sideGap, cond_false, Bool.not_false, cond_true]
      have h1 := hgi
      rw [hround, ← hgm, add_comm (gv (A₂.faceBefore m))] at h1
      exact add_right_cancel h1
    · simpa [Marks.sideGap] using hround
  have hflip : gv (A₂.sideGap i b) + gv (A₂.sideGap i (!b)) = 1 := by
    cases b <;> simp only [Marks.sideGap, cond_false, cond_true, Bool.not_false, Bool.not_true]
    exacts [hgi, add_comm (gv (A₂.faceBefore i)) _ ▸ hgi]
  -- the value with the side
  have hval : ∀ p, p = i ∨ p = m → ∀ b τ, HasSideAt R side Tr₂ node p b τ →
      ∀ e ∈ S₁.whiteGraph R, node p ∈ e →
        (bif τ then 1 else 0) + gv (A₂.sideGap p b) + d e = c := by
    intro p hp b τ hτ e he hpe
    have hp_on : EqvGen (fun a b => F₂.whiteNext a = b) (A₂.faceCorner p) l := by
      rcases hp with rfl | rfl
      exacts [.refl _, hm_on]
    obtain ⟨hGb', hgvb⟩ := hgvG p hp_on b
    obtain ⟨s, hsP, hfs, hρf⟩ := hρ _ hGb'
    obtain ⟨g, hg, hpg⟩ := (hA.linked_facePaths h hparts hlink hred₂ p).1
    have hxp : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node p) := by
      rcases hp with rfl | rfl
      · exact hxi
      · exact hxi.trans (ReflTransGen.mono
          (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, facePaths_subset hc, ha, hb⟩) _ _
          (hA.linked_facePaths h hparts hlink hred₂ i).2)
    have hg' : g ∈ facePaths S₁ S₂ R l := by
      rcases hp with rfl | rfl
      · exact hg
      · rwa [facePaths, white_eq hm_on] at hg
    rw [hA.hasSideAt_unique h hparts hlink hred₂ hs hU hτ (hGhas p b),
      ← hGside p b s (surfacePart_subset hsP) hfs, hgvb, hρf,
      hA.value_at_node h hlink hred₂ hred₁ Tr₁ hd p hxp he hpe (facePaths_subset hg) hpg]
    exact hc p hp s hsP (hfs (hGn p b)) g hg' hpg
  have h1 := hval i (.inl rfl) b σ hσ e he hie
  refine ⟨?_, fun hσσ => ?_⟩
  · have h2 := hval m (.inr rfl) (!b) σ' hσ' e' he' hie'
    rw [← h1, hmate, add_right_comm, add_right_comm _ _ (d e)] at h2
    exact (add_right_cancel h2).symm
  · have h2 := hval i (.inl rfl) (!b) σ'' hσ'' e he hie
    rw [← h1, hσσ] at h2
    have := add_left_cancel (add_right_cancel h2)
    rw [this, CharTwo.add_self_eq_zero] at hflip
    exact zero_ne_one hflip

include hA h hparts hlink hred₁ hred₂ hs hU Tr₁ hpar in
/-- The two sides of an item differ. -/
theorem side_ne (i : A₂.FaceItem) (hd : S₁.PathMarks R (node i) d) {σ σ' : Bool}
    (hσ : HasSideAt R side Tr₂ node i false σ) (hσ' : HasSideAt R side Tr₂ node i true σ') :
    σ ≠ σ' := by
  obtain ⟨g, hg, hig⟩ := (hA.linked_facePaths h hparts hlink hred₂ i).1
  obtain ⟨g', hg', hig'⟩ := (hA.linked_facePaths h hparts hlink hred₂ (A₂.faceMate i)).1
  obtain ⟨-, -, τ, -, -, -, -, -, hτ⟩ :=
    hA.exists_sideEdge h hparts hlink hred₂ hs hU (A₂.faceMate i) true
  exact (hA.add_eq_faceMate h hparts hlink hred₂ hs hU hred₁ Tr₁ hpar hd .refl hσ hτ hσ'
    (facePaths_subset hg) hig (facePaths_subset hg') hig').2

include hA h hparts hlink hred₁ hred₂ hs hU Tr₁ hpar in
/-- **Along a side of an arc** the side and the value stay. -/
theorem add_eq_of_sameSide (hd : S₁.PathMarks R x d) {a b : A₂.FaceItem × Bool}
    (hab : A₂.SameSide a b) :
    (ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node a.1) ↔
      ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node b.1)) ∧
    (ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node a.1) →
      ∀ σ σ', HasSideAt R side Tr₂ node a.1 a.2 σ → HasSideAt R side Tr₂ node b.1 b.2 σ' →
      ∀ e ∈ S₁.whiteGraph R, node a.1 ∈ e → ∀ e' ∈ S₁.whiteGraph R, node b.1 ∈ e' →
        (bif σ then 1 else 0) + d e = (bif σ' then 1 else 0) + d e') := by
  classical
  have hsame : ∀ {i : A₂.FaceItem} {j : A₂.FaceItem} {b : Bool}, node i = node j →
      sideTarget Tr₂ node i b = sideTarget Tr₂ node j b →
      ∀ σ σ', HasSideAt R side Tr₂ node i b σ → HasSideAt R side Tr₂ node j b σ' →
        σ = σ' := by
    intro i j b hn ht σ σ' hσ hσ'
    refine hA.hasSideAt_unique h hparts hlink hred₂ hs hU hσ ?_
    unfold HasSideAt at hσ' ⊢
    rwa [hn, ht]
  induction hab with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · have hl' : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) (node a.1)
          (node (A₂.sideMate a).1) :=
        ReflTransGen.mono (fun u w ⟨c, hc, hu, hw⟩ => ⟨c, facePaths_subset hc, hu, hw⟩) _ _
          (hA.linked_facePaths h hparts hlink hred₂ a.1).2
      refine ⟨⟨fun h' => h'.trans hl', fun h' => h'.trans (reflTransGen_edgeLinked_symm hl')⟩,
        fun hxa σ σ' hσ hσ' e he hae e' he' hbe => ?_⟩
      obtain ⟨-, -, τ, -, -, -, -, -, hτ⟩ :=
        hA.exists_sideEdge h hparts hlink hred₂ hs hU a.1 (!a.2)
      exact (hA.add_eq_faceMate h hparts hlink hred₂ hs hU hred₁ Tr₁ hpar hd hxa hσ hσ' hτ he hae
        he' hbe).1
    · obtain ⟨i, b⟩ := a
      have hn : node (A₂.sideFlip (i, b)).1 = node i := by
        rcases i with p | v
        exacts [rfl, hA.node_flip v]
      have ht : sideTarget Tr₂ node (A₂.sideFlip (i, b)).1 b = sideTarget Tr₂ node i b := by
        rcases i with p | v
        · rfl
        · simp only [ArcSystem.sideFlip, ArcSystem.flipItem, Sum.elim_inr, sideTarget,
            hA.node_flip]
          simp [Marks.eventFlip]
      refine ⟨by rw [hn], fun hxa σ σ' hσ hσ' e he hae e' he' hbe => ?_⟩
      rw [hsame hn.symm ht.symm σ σ' hσ hσ',
        hA.value_at_node h hlink hred₂ hred₁ Tr₁ hd i hxa he hae he' (hn ▸ hbe)]
  | refl a =>
    exact ⟨Iff.rfl, fun hxa σ σ' hσ hσ' e he hae e' he' hbe => by
      rw [hsame rfl rfl σ σ' hσ hσ',
        hA.value_at_node h hlink hred₂ hred₁ Tr₁ hd a.1 hxa he hae he' hbe]⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun hxb σ σ' hσ hσ' e he hbe e' he' hae =>
      (ih.2 (ih.1.2 hxb) σ' σ hσ' hσ e' he' hae e he hbe).symm⟩
  | trans a b c _ _ i₁ i₂ =>
    refine ⟨i₁.1.trans i₂.1, fun hxa σ σ' hσ hσ' e he hae e' he' hce => ?_⟩
    obtain ⟨g, hg, hbg⟩ := (hA.linked_facePaths h hparts hlink hred₂ b.1).1
    obtain ⟨-, -, τ, -, -, -, -, -, hτ⟩ :=
      hA.exists_sideEdge h hparts hlink hred₂ hs hU b.1 b.2
    exact (i₁.2 hxa σ τ hσ hτ e he hae g (facePaths_subset hg) hbg).trans
      (i₂.2 (i₁.1.1 hxa) τ σ' hτ hσ' g (facePaths_subset hg) hbg e' he' hce)

end IsDrawn

end Canon.Flyping.FrameCells

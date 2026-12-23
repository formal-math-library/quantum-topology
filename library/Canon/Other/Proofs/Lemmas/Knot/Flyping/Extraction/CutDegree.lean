import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossingDegree
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex

/-!
# The degrees of the graph of a cut surface

An edge of the graph off the boundary lies in the faces of one corner of one colour only. Where
the surface crosses a vertical arc of a reduced frame four edges meet, one in each of the four
faces at the crossing, and at every other point off the link two, in one face.

## Main results

* `Canon.Flyping.FrameCells.IsCut.eqvGen_of_mem_whiteEdges`,
  `Canon.Flyping.FrameCells.IsCut.eqvGen_of_mem_blackEdges`,
  `Canon.Flyping.FrameCells.IsCut.disjoint_whiteEdges_blackEdges`
* `Canon.Flyping.FrameCells.IsCut.card_axis`, `Canon.Flyping.FrameCells.eqvGen_axis`
* `Canon.Flyping.FrameCells.IsCut.card_inner`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}

/-- A cell whose hull holds an inner point of a face holds that face. -/
theorem subset_of_mem_cell {f τ τ' : Finset E} (hτ : τ ∈ S.triangles) (hf : f ⊆ τ)
    (hτ' : τ' ∈ S.triangles) {x : E} (hxf : x ∈ openFace f)
    (hx : x ∈ convexHull ℝ (τ' : Set E)) : f ⊆ τ' := by
  have hne : f.Nonempty := by
    obtain ⟨w, -, hw, -⟩ := hxf
    exact nonempty_of_sum_ne_zero (hw ▸ one_ne_zero)
  exact face_subset_of_mem (K := S.isEmbedded.complex) ⟨hne, τ, hτ, hf⟩
    ⟨card_pos.1 (by rw [S.isEmbedded.card_eq τ' hτ']; norm_num), τ', hτ', subset_rfl⟩ hxf hx

/-- An edge of a vertical arc has two ends and lies in a white cell of each of its corners. -/
theorem exists_white_of_mem_axis {c : C} {ε : Finset E}
    (hε : ε ∈ chainEdges (S.axis c) (S.axisLength c)) (b : Bool) :
    ε.card = 2 ∧ ∃ τ ∈ S.white (c, b), τ ∈ S.triangles ∧ ε ⊆ τ := by
  obtain ⟨τ, hτ⟩ := card_eq_one.1 (S.card_white_axis (c, b) ε hε)
  obtain ⟨hτw, hsub⟩ := mem_filter.1 (hτ ▸ mem_singleton_self τ)
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hε
  refine ⟨card_pair fun e => ?_, τ, hτw, (S.mem_triangles τ).2 (.inl ⟨_, hτw⟩), hsub⟩
  have := S.axis_injOn c (Set.mem_Iic.2 (mem_range.1 hi).le)
    (Set.mem_Iic.2 (mem_range.1 hi)) e
  omega

/-- In a reduced frame the inner points of the edges of the vertical arcs are off the link. -/
theorem notMem_linkSet_of_mem_axis (hred : F.IsReduced) {c : C} {ε : Finset E}
    (hε : ε ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace ε) :
    x ∉ S.linkSet := by
  intro hlink
  obtain ⟨k, f, hf, hxf⟩ : ∃ k, ∃ f ∈ chainEdges (S.link k) (S.linkLength k),
      x ∈ convexHull ℝ (f : Set E) := by simpa [linkSet] using hlink
  obtain ⟨τ₁, hτ₁⟩ := card_eq_one.1 (S.card_black_link k f hf)
  obtain ⟨hτb, hfτ⟩ := mem_filter.1 (hτ₁ ▸ mem_singleton_self τ₁)
  have hτ₁' : τ₁ ∈ S.triangles := (S.mem_triangles τ₁).2 (.inr ⟨_, hτb⟩)
  have side : ∀ b, Relation.EqvGen (fun a b => F.whiteNext a = b) (c, b) (F.under k) := fun b => by
    obtain ⟨hε2, τ, hτw, hτ, hετ⟩ := exists_white_of_mem_axis hε b
    have hετ₁ := subset_of_mem_cell hτ hετ hτ₁' hx (convexHull_mono (coe_subset.2 hfτ) hxf)
    have hsub := subset_of_mem_openFace (S.isEmbedded.affineIndependent τ₁ hτ₁') hετ₁ hfτ
      hx hxf
    have hf2 : f.card ≤ 2 := by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hf
      exact card_le_two
    obtain rfl : ε = f := eq_of_subset_of_card_le hsub (by omega)
    rcases S.mem_of_mem_link k ε hf τ hτ hετ with h | h
    · exact S.white_apart _ _ τ hτw h
    · exact absurd h (disjoint_left.1 (S.disjoint_white_black _ _) hτw)
  exact (hred (c, false)).2 (by simpa using (side false).trans _ _ _ (side true).symm)

open Classical in
/-- An edge of the graph at a vertical arc is in the face of one of the corners there. -/
theorem eqvGen_axis {c : C} {ε e : Finset E} {x : E}
    (hε : ε ∈ chainEdges (S.axis c) (S.axisLength c)) (hx : x ∈ openFace ε) (hxe : x ∈ e)
    (k : C × Bool) :
    (e ∈ S.whiteEdges R k → ∃ b, Relation.EqvGen (fun a b => F.whiteNext a = b) k (c, b)) ∧
    (e ∈ S.blackEdges R k → ∃ b, Relation.EqvGen (fun a b => F.under a = b) k (c, b)) := by
  obtain ⟨-, τ₀, -, hτ₀, hετ₀⟩ := exists_white_of_mem_axis hε false
  constructor <;> intro he <;> obtain ⟨-, τ, hτ, hsub⟩ := mem_filter.1 he
  · have hτ' := (S.mem_triangles τ).2 (.inl ⟨k, hτ⟩)
    obtain ⟨b, hb | hb⟩ := S.exists_of_mem_axis c ε hε τ hτ'
      (subset_of_mem_cell hτ₀ hετ₀ hτ' hx (hsub hxe))
    · exact ⟨b, S.white_apart _ _ τ hτ hb⟩
    · exact absurd hb (disjoint_left.1 (S.disjoint_white_black _ _) hτ)
  · have hτ' := (S.mem_triangles τ).2 (.inr ⟨k, hτ⟩)
    obtain ⟨b, hb | hb⟩ := S.exists_of_mem_axis c ε hε τ hτ'
      (subset_of_mem_cell hτ₀ hετ₀ hτ' hx (hsub hxe))
    · exact absurd hτ (disjoint_left.1 (S.disjoint_white_black _ _) hb)
    · exact ⟨b, S.black_apart _ _ τ hτ hb⟩

namespace IsCut

variable (h : S.IsCut T R)

include h in
/-- An edge of the graph off the boundary lies in the hull of one cell only. -/
private theorem cell_eq {e τ τ' : Finset E} (he : e ∈ S.cutGraph R) (hb : e ∉ boundary R)
    (hτ : τ ∈ S.triangles) (hτ' : τ' ∈ S.triangles) (hsub : (e : Set E) ⊆ convexHull ℝ (τ : Set E))
    (hsub' : (e : Set E) ⊆ convexHull ℝ (τ' : Set E)) : τ = τ' := by
  obtain ⟨m, hm⟩ := openFace_nonempty (s := e) (card_pos.1 (by
    rw [(mem_edges.1 ((mem_cutGraph.1 he).resolve_left hb).1).1]; norm_num))
  obtain ⟨-, a, -, τ₀, hτ₀, -, hmτ₀, -, -, -⟩ := h.exists_openFace he hb hm
  have key : ∀ {σ : Finset E}, σ ∈ S.triangles → (e : Set E) ⊆ convexHull ℝ (σ : Set E) →
      σ = τ₀ := fun hσ hs => eq_of_mem_openFace hτ₀ hσ hmτ₀
    (convexHull_min hs (convex_convexHull ℝ _) (openFace_subset_convexHull _ hm))
  rw [key hτ hsub, key hτ' hsub']

open Classical in
include h in
/-- The white faces of an edge are one face. -/
theorem eqvGen_of_mem_whiteEdges {e : Finset E} {k l : C × Bool} (hk : e ∈ S.whiteEdges R k)
    (hl : e ∈ S.whiteEdges R l) : Relation.EqvGen (fun a b => F.whiteNext a = b) k l := by
  obtain ⟨he, τ, hτ, hsub⟩ := mem_filter.1 hk
  obtain ⟨-, τ', hτ', hsub'⟩ := mem_filter.1 hl
  have := h.cell_eq (mem_sdiff.1 he).1 (mem_sdiff.1 he).2 ((S.mem_triangles τ).2 (.inl ⟨k, hτ⟩))
    ((S.mem_triangles τ').2 (.inl ⟨l, hτ'⟩)) hsub hsub'
  exact S.white_apart k l τ hτ (this ▸ hτ')

open Classical in
include h in
/-- The black faces of an edge are one face. -/
theorem eqvGen_of_mem_blackEdges {e : Finset E} {k l : C × Bool} (hk : e ∈ S.blackEdges R k)
    (hl : e ∈ S.blackEdges R l) : Relation.EqvGen (fun a b => F.under a = b) k l := by
  obtain ⟨he, τ, hτ, hsub⟩ := mem_filter.1 hk
  obtain ⟨-, τ', hτ', hsub'⟩ := mem_filter.1 hl
  have := h.cell_eq (mem_sdiff.1 he).1 (mem_sdiff.1 he).2 ((S.mem_triangles τ).2 (.inr ⟨k, hτ⟩))
    ((S.mem_triangles τ').2 (.inr ⟨l, hτ'⟩)) hsub hsub'
  exact S.black_apart k l τ hτ (this ▸ hτ')

open Classical in
include h in
/-- No edge is white and black. -/
theorem disjoint_whiteEdges_blackEdges (k l : C × Bool) :
    Disjoint (S.whiteEdges R k) (S.blackEdges R l) := disjoint_left.2 fun e hk hl => by
  obtain ⟨he, τ, hτ, hsub⟩ := mem_filter.1 hk
  obtain ⟨-, τ', hτ', hsub'⟩ := mem_filter.1 hl
  have := h.cell_eq (mem_sdiff.1 he).1 (mem_sdiff.1 he).2 ((S.mem_triangles τ).2 (.inl ⟨k, hτ⟩))
    ((S.mem_triangles τ').2 (.inr ⟨l, hτ'⟩)) hsub hsub'
  exact disjoint_left.1 (S.disjoint_white_black k l) hτ (this ▸ hτ')

include h in
/-- An edge at a point off the link is not on the boundary. -/
theorem notMem_boundary {e : Finset E} {x : E} (hx : x ∉ S.linkSet) (hxe : x ∈ e) :
    e ∉ boundary R := fun hb => hx (h.boundary_space ▸
  Set.mem_iUnion₂.2 ⟨e, hb, subset_convexHull ℝ _ hxe⟩)

open Classical in
include h in
/-- The edges at a crossing point of a face of the surface and a face of the cells which lie in
some cells around the latter. -/
private theorem card_edgesAt {x : E} {a t f : Finset E} (ht : t ∈ T) (hat : a ⊆ t)
    (hxa : x ∈ openFace a) (hxf : x ∈ openFace f) (hlink : x ∉ S.linkSet)
    {Z : Finset (Finset E)} (hZ : ∀ τ ∈ Z, τ ∈ S.triangles ∧ f ⊆ τ) (hne : Z.Nonempty)
    (hxR : x ∈ vertices R) :
    ((edges R).filter fun e : Finset E => x ∈ e ∧ ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set
      E)).card =
      (T.filter (a ⊆ ·)).card * Z.card * (if a.card + f.card = 6 then 2 else 1) := by
  obtain ⟨τ₀, hτ₀⟩ := hne
  have hZe : IsEmbedded Z id := S.isEmbedded.subset fun τ hτ => (hZ τ hτ).1
  have hT := h.isTransverse.isEmbedded
  have hR := h.refinement.isEmbedded
  have hne' : ∀ {s : Finset E}, x ∈ openFace s → s.Nonempty := fun ⟨w, _, hw, _⟩ =>
    nonempty_of_sum_ne_zero (hw ▸ one_ne_zero)
  obtain ⟨hcard, htop⟩ :=
    h.isTransverse.transversal t ht τ₀ (hZ τ₀ hτ₀).1 a hat f (hZ τ₀ hτ₀).2 x hxa hxf hlink
  obtain ⟨s₀, hs₀, hxs₀⟩ := mem_vertices.1 hxR
  have hxK : ({x} : Finset E) ∈ hR.complex.faces :=
    ⟨singleton_nonempty x, s₀, hs₀, singleton_subset_iff.2 hxs₀⟩
  set N : Finset E := (vertices R).filter fun q => q ≠ x ∧ ({x, q} : Finset E) ∈ edges R ∧
    ∃ τ ∈ Z, ((↑({x, q} : Finset E)) : Set E) ⊆ convexHull ℝ (τ : Set E)
  have hN : ∀ q, q ∈ N ↔ q ≠ x ∧ ({x, q} : Finset E) ∈ hR.complex.faces ∧
      openFace ({x, q} : Finset E) ⊆ hZe.complex.space := by
    intro q
    rw [hZe.complex_space]
    constructor
    · intro hq
      obtain ⟨-, hqx, hedge, τ, hτ, hsub⟩ := mem_filter.1 hq
      obtain ⟨-, s, hs, hes⟩ := mem_edges.1 hedge
      exact ⟨hqx, ⟨by simp, s, hs, hes⟩, fun y hy => Set.mem_iUnion₂.2 ⟨τ, hτ,
        convexHull_min hsub (convex_convexHull ℝ _) (openFace_subset_convexHull _ hy)⟩⟩
    · rintro ⟨hqx, ⟨-, s, hs, hes⟩, hsp⟩
      obtain ⟨m, hm⟩ := openFace_nonempty (show ({x, q} : Finset E).Nonempty by simp)
      obtain ⟨τ, hτ, hmτ⟩ := Set.mem_iUnion₂.1 (hsp hm)
      exact mem_filter.2 ⟨mem_vertices.2 ⟨s, hs, hes (by simp)⟩, hqx,
        mem_edges.2 ⟨card_pair (Ne.symm hqx), s, hs, hes⟩, τ, hτ,
        h.subset_of_mem hs hes hm (hZ τ hτ).1 subset_rfl hmτ⟩
  have himage : ((edges R).filter fun e : Finset E => x ∈ e ∧
      ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set E)) = N.image fun q => {x, q} := by
    ext e
    constructor
    · intro he
      obtain ⟨hedge, hxe, hsub⟩ := mem_filter.1 he
      obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 hedge
      obtain ⟨q, hq⟩ := card_eq_one.1 (show (e.erase x).card = 1 by
        rw [card_erase_of_mem hxe, he2])
      have he' : ({x, q} : Finset E) = e := by rw [← insert_erase hxe, hq]
      have hqm : q ∈ e.erase x := hq ▸ mem_singleton_self q
      refine mem_image.2 ⟨q, mem_filter.2 ⟨mem_vertices.2 ⟨s, hs, hes (mem_erase.1 hqm).2⟩,
        (mem_erase.1 hqm).1, ?_⟩, he'⟩
      rw [he']
      exact ⟨hedge, hsub⟩
    · rintro he
      obtain ⟨q, hq, rfl⟩ := mem_image.1 he
      exact mem_filter.2 ⟨(mem_filter.1 hq).2.2.1, by simp, (mem_filter.1 hq).2.2.2⟩
  rw [himage, card_image_of_injOn fun q hq q' hq' e => ?_]
  swap
  · have : q ∈ ({x, q'} : Finset E) := e ▸ mem_insert_of_mem (mem_singleton_self q)
    simpa [(mem_filter.1 hq).2.1] using this
  refine card_crossingNeighbours (K := hR.complex) (K₁ := hT.complex) (K₂ := hZe.complex)
    finrank_euclideanSpace_fin hR.finite_complex (h.refinement.complex_space hT)
    (fun a' ha' r hr ⟨z, hzr, hza⟩ => h.refinement.convexHull_subset_of_mem hT ha' hr hzr hza)
    ?_ hxK (IsEmbedded.mem_complex.2 ⟨hne' hxa, t, ht, hat⟩)
    (IsEmbedded.mem_complex.2 ⟨hne' hxf, τ₀, hτ₀, (hZ τ₀ hτ₀).2⟩) hxa hxf (fun a' => ?_)
    (fun b => ?_) (fun _ => IsEmbedded.card_le_of_mem_complex)
    (fun _ => IsEmbedded.card_le_of_mem_complex) hcard ?_ hN
  · rintro b ⟨-, τ, hτ, hbτ⟩ r ⟨-, s, hs, hrs⟩ ⟨z, hzr, hzb⟩
    exact convexHull_min (h.subset_of_mem hs hrs hzr (hZ τ hτ).1 hbτ hzb) (convex_convexHull ℝ _)
  · rw [mem_filter]
    refine ⟨fun ⟨ha', hsub⟩ => ⟨⟨card_pos.1 (by rw [hT.card_eq a' ha']; norm_num), a', ha',
      subset_rfl⟩, hsub, hT.card_eq a' ha'⟩, ?_⟩
    rintro ⟨⟨-, u, hu, hau⟩, hsub, h3⟩
    obtain rfl := eq_of_subset_of_card_le hau (by rw [hT.card_eq u hu, h3])
    exact ⟨hu, hsub⟩
  · constructor
    · intro hb
      exact ⟨⟨card_pos.1 (by rw [hZe.card_eq b hb]; norm_num), b, hb, subset_rfl⟩, (hZ b hb).2,
        hZe.card_eq b hb⟩
    · rintro ⟨⟨-, u, hu, hbu⟩, -, h3⟩
      obtain rfl := eq_of_subset_of_card_le hbu (by rw [hZe.card_eq u hu, h3])
      exact hu
  · intro a' _ b _ hsa htb
    exact top_le_iff.1
      (htop ▸ affineSpan_mono ℝ (coe_subset.2 (union_subset_union hsa htb)))

open Classical in
include h in
/-- **On a vertical arc** four edges of the graph meet, one in each of the four faces. -/
theorem card_axis (hred : F.IsReduced) {c : C} {ε : Finset E}
    (hε : ε ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace ε)
    (hmem : ∃ t ∈ T, x ∈ convexHull ℝ (t : Set E)) :
    x ∉ S.linkSet ∧ ((S.cutGraph R).filter (x ∈ ·)).card = 4 ∧
      ∀ b, ((S.whiteEdges R (c, b)).filter (x ∈ ·)).card = 1 ∧
        ((S.blackEdges R (c, b)).filter (x ∈ ·)).card = 1 := by
  obtain ⟨t, ht, hxt⟩ := hmem
  have hlink := notMem_linkSet_of_mem_axis hred hε hx
  obtain ⟨hε2, τ₀, -, hτ₀, hετ₀⟩ := exists_white_of_mem_axis hε false
  obtain ⟨a, hat, -, hxa⟩ := exists_mem_openFace hxt
  obtain ⟨hcard, htop⟩ := h.isTransverse.transversal t ht τ₀ hτ₀ a hat ε hετ₀ x hxa hx hlink
  have hat3 := card_le_card hat
  have ht3 := h.isTransverse.isEmbedded.card_eq t ht
  obtain rfl : a = t := eq_of_subset_of_card_le hat (by omega)
  -- the point is a vertex
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 (h.refinement.subset_space a ht hxt)
  obtain ⟨r, hrs, hr, hxr⟩ := exists_mem_openFace hxs
  have hra := h.refinement.convexHull_subset_of_mem h.isTransverse.isEmbedded
    (IsEmbedded.mem_complex.2 ⟨card_pos.1 (by omega), a, ht, subset_rfl⟩)
    ⟨hr, s, hs, hrs⟩ hxr hxt
  have hrε := h.subset_of_mem hs hrs hxr hτ₀ hετ₀ (openFace_subset_convexHull _ hx)
  have hrx : ∀ p ∈ r, p = x := fun p hp => eq_of_five (show a.card + ε.card = 5 by omega) hxt
    (openFace_subset_convexHull _ hx) htop (hra (subset_convexHull ℝ _ hp)) hxt (hrε hp)
    (openFace_subset_convexHull _ hx)
  obtain ⟨p, hp⟩ := hr
  have hxR : x ∈ vertices R := mem_vertices.2 ⟨s, hs, hrs (hrx p hp ▸ hp)⟩
  -- the four cells at the edge
  have hA : T.filter (a ⊆ ·) = {a} := by
    ext u
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hu, hau⟩ => (eq_of_subset_of_card_le hau
      (by rw [h.isTransverse.isEmbedded.card_eq u hu, ht3])).symm, fun e =>
        ⟨e.symm ▸ ht, e.symm ▸ subset_rfl⟩⟩
  have count : ∀ Z : Finset (Finset E), Z.Nonempty → (∀ τ ∈ Z, τ ∈ S.triangles ∧ ε ⊆ τ) →
      ((edges R).filter fun e : Finset E => x ∈ e ∧
        ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set E)).card = Z.card := fun Z hne hZ => by
    rw [h.card_edgesAt ht hat hxa hx hlink hZ hne hxR, hA, card_singleton,
      if_neg (by omega), one_mul, mul_one]
  have hsee : ∀ {e τ : Finset E}, x ∈ e → τ ∈ S.triangles →
      (e : Set E) ⊆ convexHull ℝ (τ : Set E) → ε ⊆ τ := fun hxe hτ hsub =>
    subset_of_mem_cell hτ₀ hετ₀ hτ hx (hsub hxe)
  choose w hw using fun b => card_eq_one.1 (S.card_white_axis (c, b) ε hε)
  choose β hβ using fun b => card_eq_one.1 (S.card_black_axis (c, b) ε hε)
  have hw' : ∀ b, w b ∈ S.white (c, b) ∧ ε ⊆ w b := fun b =>
    mem_filter.1 (hw b ▸ mem_singleton_self _)
  have hβ' : ∀ b, β b ∈ S.black (c, b) ∧ ε ⊆ β b := fun b =>
    mem_filter.1 (hβ b ▸ mem_singleton_self _)
  have hwt : ∀ b, w b ∈ S.triangles := fun b => (S.mem_triangles _).2 (.inl ⟨_, (hw' b).1⟩)
  have hβt : ∀ b, β b ∈ S.triangles := fun b => (S.mem_triangles _).2 (.inr ⟨_, (hβ' b).1⟩)
  have hU : S.triangles.filter (ε ⊆ ·) = {w false, w true, β false, β true} := by
    ext τ
    constructor
    · intro hτ
      obtain ⟨hτ, hετ⟩ := mem_filter.1 hτ
      obtain ⟨b, hb | hb⟩ := S.exists_of_mem_axis c ε hε τ hτ hετ
      · obtain rfl := mem_singleton.1 (hw b ▸ mem_filter.2 ⟨hb, hετ⟩ : τ ∈ ({w b} : Finset _))
        cases b <;> simp
      · obtain rfl := mem_singleton.1 (hβ b ▸ mem_filter.2 ⟨hb, hετ⟩ : τ ∈ ({β b} : Finset _))
        cases b <;> simp
    · simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      exacts [mem_filter.2 ⟨hwt _, (hw' _).2⟩, mem_filter.2 ⟨hwt _, (hw' _).2⟩,
        mem_filter.2 ⟨hβt _, (hβ' _).2⟩, mem_filter.2 ⟨hβt _, (hβ' _).2⟩]
  have hww : w false ≠ w true := fun e => (hred (c, false)).2 (by
    simpa using S.white_apart _ (c, true) _ (hw' false).1 (e ▸ (hw' true).1))
  have hββ : β false ≠ β true := fun e => (hred (c, false)).1 (by
    simpa using S.black_apart _ (c, true) _ (hβ' false).1 (e ▸ (hβ' true).1))
  have hwβ : ∀ b b', w b ≠ β b' := fun b b' e =>
    disjoint_left.1 (S.disjoint_white_black _ _) (hw' b).1 (e ▸ (hβ' b').1)
  have hU4 : (S.triangles.filter (ε ⊆ ·)).card = 4 := by
    simp [hU, hww, hββ, hwβ]
  have hall : (S.cutGraph R).filter (x ∈ ·) = (edges R).filter fun e : Finset E =>
      x ∈ e ∧ ∃ τ ∈ S.triangles.filter (ε ⊆ ·), (e : Set E) ⊆ convexHull ℝ (τ : Set E) := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hxe⟩ := mem_filter.1 he
      obtain ⟨hedge, τ, hτ, hsub⟩ :=
        (mem_cutGraph.1 he).resolve_left (h.notMem_boundary hlink hxe)
      exact mem_filter.2 ⟨hedge, hxe, τ, mem_filter.2 ⟨hτ, hsee hxe hτ hsub⟩, hsub⟩
    · intro he
      obtain ⟨hedge, hxe, τ, hτ, hsub⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_cutGraph.2 (.inr ⟨hedge, τ, (mem_filter.1 hτ).1, hsub⟩), hxe⟩
  have hface : ∀ (P : Finset (Finset E)) (τ₁ : Finset E), P.filter (ε ⊆ ·) = {τ₁} →
      (∀ τ ∈ P, τ ∈ S.triangles) →
      (((S.cutGraph R \ boundary R).filter fun e : Finset E =>
        ∃ τ ∈ P, (e : Set E) ⊆ convexHull ℝ (τ : Set E)).filter (x ∈ ·)).card = 1 := by
    intro P τ₁ hP hsub
    obtain ⟨hτ₁P, hετ₁⟩ := mem_filter.1 (hP ▸ mem_singleton_self τ₁)
    rw [← card_singleton τ₁, ← count {τ₁} (singleton_nonempty _)
      fun τ hτ => mem_singleton.1 hτ ▸ ⟨hsub _ hτ₁P, hετ₁⟩]
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨he, hxe⟩ := mem_filter.1 he
      obtain ⟨he, τ, hτ, heτ⟩ := mem_filter.1 he
      obtain ⟨he, hb⟩ := mem_sdiff.1 he
      refine mem_filter.2 ⟨((mem_cutGraph.1 he).resolve_left hb).1, hxe, τ, ?_, heτ⟩
      exact hP ▸ mem_filter.2 ⟨hτ, hsee hxe (hsub τ hτ) heτ⟩
    · intro he
      obtain ⟨hedge, hxe, τ, hτ, heτ⟩ := mem_filter.1 he
      obtain rfl := mem_singleton.1 hτ
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨mem_cutGraph.2
        (.inr ⟨hedge, τ, hsub _ hτ₁P, heτ⟩), h.notMem_boundary hlink hxe⟩, τ, hτ₁P, heτ⟩, hxe⟩
  refine ⟨hlink, ?_, fun b => ⟨?_, ?_⟩⟩
  · rw [hall, count _ ⟨τ₀, mem_filter.2 ⟨hτ₀, hετ₀⟩⟩ fun τ hτ => mem_filter.1 hτ, hU4]
  · exact hface _ _ (hw b) fun τ hτ => (S.mem_triangles τ).2 (.inl ⟨_, hτ⟩)
  · exact hface _ _ (hβ b) fun τ hτ => (S.mem_triangles τ).2 (.inr ⟨_, hτ⟩)

open Classical in
include h in
/-- **Off the link and the vertical arcs** two edges of the graph meet, in one face. -/
theorem card_inner {x : E} (hx : x ∈ vertices (S.cutGraph R)) (hlink : x ∉ S.linkSet)
    (hax : ∀ c, ∀ ε ∈ chainEdges (S.axis c) (S.axisLength c), x ∉ openFace ε) :
    ((S.cutGraph R).filter (x ∈ ·)).card = 2 ∧
      ∀ e ∈ S.cutGraph R, ∀ e' ∈ S.cutGraph R, x ∈ e → x ∈ e' → ∀ k,
        (e ∈ S.whiteEdges R k → e' ∈ S.whiteEdges R k) ∧
        (e ∈ S.blackEdges R k → e' ∈ S.blackEdges R k) := by
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_vertices.1 hx
  obtain ⟨hedge₀, τ₀, hτ₀, hsub₀⟩ :=
    (mem_cutGraph.1 he₀).resolve_left (h.notMem_boundary hlink hxe₀)
  obtain ⟨f, hfτ, -, hxf⟩ := exists_mem_openFace (hsub₀ hxe₀)
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 hedge₀
  obtain ⟨t, ht, hst⟩ := h.refinement.exists_superset s hs
  obtain ⟨a, hat, -, hxa⟩ := exists_mem_openFace (hst (subset_convexHull ℝ _ (hes hxe₀)))
  obtain ⟨hcard, -⟩ := h.isTransverse.transversal t ht τ₀ hτ₀ a hat f hfτ x hxa hxf hlink
  have hxR : x ∈ vertices R := mem_vertices.2 ⟨s, hs, hes hxe₀⟩
  have hT := h.isTransverse.isEmbedded
  have ha3 : a.card ≤ 3 := (card_le_card hat).trans (hT.card_eq t ht).le
  have hf3 : f.card ≤ 3 := (card_le_card hfτ).trans (S.isEmbedded.card_eq τ₀ hτ₀).le
  set Z := S.triangles.filter (f ⊆ ·) with hZdef
  have hsee : ∀ {e : Finset E}, e ∈ S.cutGraph R → x ∈ e →
      e ∈ edges R ∧ ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set E) := fun he hxe => by
    obtain ⟨hedge, τ, hτ, hsub⟩ := (mem_cutGraph.1 he).resolve_left (h.notMem_boundary hlink hxe)
    exact ⟨hedge, τ, mem_filter.2 ⟨hτ, subset_of_mem_cell hτ₀ hfτ hτ hxf (hsub hxe)⟩, hsub⟩
  have hall : (S.cutGraph R).filter (x ∈ ·) = (edges R).filter fun e : Finset E =>
      x ∈ e ∧ ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set E) := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hxe⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨(hsee he hxe).1, hxe, (hsee he hxe).2⟩
    · intro he
      obtain ⟨hedge, hxe, τ, hτ, hsub⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_cutGraph.2 (.inr ⟨hedge, τ, (mem_filter.1 hτ).1, hsub⟩), hxe⟩
  have hedgeR : f.card = 2 → f ∈ edges S.triangles := fun hf2 =>
    mem_edges.2 ⟨hf2, τ₀, hτ₀, hfτ⟩
  have hfax : ∀ c, f ∉ chainEdges (S.axis c) (S.axisLength c) := fun c hf => hax c f hf hxf
  have hflink : ∀ k, f ∉ chainEdges (S.link k) (S.linkLength k) := fun k hf => hlink
    (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨f, hf, openFace_subset_convexHull _ hxf⟩⟩)
  have hsame : ∀ τ ∈ Z, ∀ τ' ∈ Z, ∀ k,
      (τ ∈ S.white k → τ' ∈ S.white k) ∧ (τ ∈ S.black k → τ' ∈ S.black k) := by
    intro τ hτ τ' hτ' k
    obtain ⟨hτ, hfτ₁⟩ := mem_filter.1 hτ
    obtain ⟨hτ', hfτ₂⟩ := mem_filter.1 hτ'
    rcases (show f.card = 3 ∨ f.card = 2 by omega) with h3 | h2
    · obtain rfl := eq_of_subset_of_card_le hfτ₁ (by rw [S.isEmbedded.card_eq τ hτ, h3])
      obtain rfl := eq_of_subset_of_card_le hfτ₂ (by rw [S.isEmbedded.card_eq τ' hτ', h3])
      exact ⟨id, id⟩
    · exact S.same_face f (hedgeR h2) hfax hflink τ hτ τ' hτ' hfτ₁ hfτ₂ k
  refine ⟨?_, fun e he e' he' hxe hxe' k => ?_⟩
  · rw [hall, h.card_edgesAt ht hat hxa hxf hlink (fun τ hτ => mem_filter.1 hτ)
      ⟨τ₀, mem_filter.2 ⟨hτ₀, hfτ⟩⟩ hxR]
    have one : ∀ {W : Finset (Finset E)} (hW : IsEmbedded W id) {u g : Finset E}, u ∈ W → g ⊆ u →
        g.card = 3 → (W.filter (g ⊆ ·)).card = 1 := fun hW u g hu hgu h3 => by
      refine card_eq_one.2 ⟨u, ?_⟩
      obtain rfl := eq_of_subset_of_card_le hgu (by rw [hW.card_eq u hu, h3])
      ext v
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hv, hgv⟩ => (eq_of_subset_of_card_le hgv (by rw [hW.card_eq v hv, h3])).symm,
        fun e => ⟨e.symm ▸ hu, e.symm ▸ subset_rfl⟩⟩
    rcases (show a.card = 3 ∧ f.card = 3 ∨ a.card = 3 ∧ f.card = 2 ∨
        a.card = 2 ∧ f.card = 3 by omega) with ⟨ha, hf⟩ | ⟨ha, hf⟩ | ⟨ha, hf⟩
    · rw [one hT ht hat ha, one S.isEmbedded hτ₀ hfτ hf, if_pos (by omega)]
    · rw [one hT ht hat ha, S.card_inner f (hedgeR hf) hfax hflink, if_neg (by omega)]
    · have hmem : a ∈ edges T := mem_edges.2 ⟨ha, t, ht, hat⟩
      have hle : degree T a ≤ 2 := h.isTransverse.isSurface.degree_le a hmem
      have hne : degree T a ≠ 1 := fun h1 => hlink (h.isTransverse.boundary_space ▸
        Set.mem_iUnion₂.2 ⟨a, mem_boundary.2 ⟨hmem, h1⟩, openFace_subset_convexHull _ hxa⟩)
      have hpos : 0 < degree T a := card_pos.2 ⟨t, mem_filter.2 ⟨ht, hat⟩⟩
      rw [show (T.filter (a ⊆ ·)).card = 2 from (show degree T a = 2 by omega),
        one S.isEmbedded hτ₀ hfτ hf, if_neg (by omega)]
  · obtain ⟨-, τ', hτ', hsub'⟩ := hsee he' hxe'
    have hout : e' ∈ S.cutGraph R \ boundary R :=
      mem_sdiff.2 ⟨he', h.notMem_boundary hlink hxe'⟩
    constructor <;> intro hk <;> obtain ⟨-, τ, hτ, hsub⟩ := mem_filter.1 hk
    · have hτt := (S.mem_triangles τ).2 (.inl ⟨k, hτ⟩)
      exact mem_filter.2 ⟨hout, τ', (hsame τ (mem_filter.2
        ⟨hτt, subset_of_mem_cell hτ₀ hfτ hτt hxf (hsub hxe)⟩) τ' hτ' k).1 hτ, hsub'⟩
    · have hτt := (S.mem_triangles τ).2 (.inr ⟨k, hτ⟩)
      exact mem_filter.2 ⟨hout, τ', (hsame τ (mem_filter.2
        ⟨hτt, subset_of_mem_cell hτ₀ hfτ hτt hxf (hsub hxe)⟩) τ' hτ' k).2 hτ, hsub'⟩

end IsCut

end Canon.Flyping.FrameCells

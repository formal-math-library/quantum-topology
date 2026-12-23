import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery.Circles

/-!
# The two moves at an arc of crossings

A double arc cuts a folded disc into three discs, the middle one between the two preimages. Two
moves remove the crossing: leave out the middle disc, or turn it over.
-/

namespace Canon.TriangleSurface

open Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {g : α → γ} {σ : α → α}
  {T c c' L B M R : Finset (Finset α)}

omit [DecidableEq γ] in
/-- The partner of a double arc is another arc, apart from it. -/
theorem IsDoubleCurve.disjoint_of_arc (hD : IsDoubleCurve σ T c c') (hT : IsDisc T)
    (hσ : Function.Involutive σ) (hne : ∀ v ∈ vertices (partners σ T), σ v ≠ v)
    (harc : ¬ Disjoint (vertices c) (vertices (boundary T))) :
    Disjoint (vertices c) (vertices c') := by
  refine hD.eq_or_disjoint.resolve_left fun h => ?_
  subst h
  obtain ⟨-, -, -, -, -, hcard⟩ := hT.exists_split_arc hD.curve harc
  have hev : Even (vertices c).card := by
    refine even_card_of_involution σ (fun v hv => ?_)
      (fun v hv => hne v (vertices_mono (subset_union_left.trans hD.subset_partners) hv))
      fun v _ => hσ v
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    exact mem_vertices.2 ⟨_, hD.image_eq.subset (mem_image_of_mem _ he), mem_image_of_mem σ hve⟩
  have hev' : Even c.card := by
    refine even_card_of_involution (Finset.image σ)
      (fun e he => hD.image_eq.subset (mem_image_of_mem _ he))
      (fun e he => (mem_filter.1 (hD.subset_partners (mem_union_left _ he))).2.2)
      fun e _ => by rw [image_image, hσ.comp_self, image_id]
  obtain ⟨k, hk⟩ := hev
  obtain ⟨m, hm⟩ := hev'
  omega

/-- A double arc in a disc with the three discs into which it cuts. -/
structure IsArcCut (σ : α → α) (T c c' L B M R : Finset (Finset α)) : Prop where
  double : IsDoubleCurve σ T c c'
  disjoint_curves : Disjoint (vertices c) (vertices c')
  split : IsSplit T c L B
  split' : IsSplit B c' M R
  disc_left : IsDisc L
  disc_right : IsDisc B
  disc_middle : IsDisc M
  disc_far : IsDisc R
  curve_right : IsCurve B c'
  meets : ¬ Disjoint (vertices c') (vertices (boundary B))
  disjoint_left : Disjoint (vertices c') (vertices L)
  disjoint_far : Disjoint (vertices c) (vertices R)
  subset_middle : c ⊆ edges M

omit [DecidableEq γ] in
/-- A double arc cuts the disc into three discs. -/
theorem IsDoubleCurve.exists_isArcCut (hD : IsDoubleCurve σ T c c') (hT : IsDisc T)
    (hcc : Disjoint (vertices c) (vertices c'))
    (harc : ¬ Disjoint (vertices c) (vertices (boundary T))) :
    ∃ L B M R, IsArcCut σ T c c' L B M R := by
  obtain ⟨A₀, B₀, hs₀, hA₀, hB₀, -⟩ := hT.exists_split_arc hD.curve harc
  obtain ⟨L, B, hs, hL, hB, hc'B, hc'L⟩ : ∃ L B, IsSplit T c L B ∧ IsDisc L ∧ IsDisc B ∧
      c' ⊆ edges B ∧ Disjoint (vertices c') (vertices L) := by
    rcases hs₀.edges_subset_or (fun e he => (mem_sdiff.1 (hD.curve'.subset he)).1)
      hD.curve'.connected hcc.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨B₀, A₀, hs₀.symm, hB₀, hA₀, h1, h2⟩
    · exact ⟨A₀, B₀, hs₀, hA₀, hB₀, h1, h2⟩
  have hBT : B ⊆ T := by rw [← hs.union_eq]; exact subset_union_right
  have hiff : ∀ v ∈ vertices c',
      (v ∈ vertices (boundary B) ↔ v ∈ vertices (boundary T)) := by
    intro v hv
    constructor
    · intro h
      rw [hs.boundary_right] at h
      obtain ⟨e, he, hve⟩ := mem_vertices.1 h
      rcases mem_union.1 he with he | he
      · exact mem_vertices.2 ⟨e, (mem_inter.1 he).2, hve⟩
      · exact absurd (mem_vertices.2 ⟨e, he, hve⟩) (disjoint_right.1 hcc hv)
    · intro h
      obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv
      obtain ⟨e, he, hve⟩ := hs.symm.exists_boundary_edge hB hD.curve h
        (edge_subset_vertices (hc'B hf) hvf)
      exact mem_vertices.2 ⟨e, hs.boundary_right.symm ▸ mem_union_left _ he, hve⟩
  have hcB : IsCurve B c' := by
    refine ⟨fun e he => mem_sdiff.2 ⟨hc'B he, ?_⟩, hD.curve'.nonempty, hD.curve'.connected,
      fun v hv => (hD.curve'.card_at v hv).trans (if_congr (hiff v hv).symm rfl rfl)⟩
    rw [hs.boundary_right, mem_union, not_or]
    refine ⟨fun h => (mem_sdiff.1 (hD.curve'.subset he)).2 (mem_inter.1 h).2, fun h => ?_⟩
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by rw [(mem_edges.1 (hc'B he)).1]; norm_num)
    exact disjoint_left.1 hcc (mem_vertices.2 ⟨e, h, hv⟩) (mem_vertices.2 ⟨e, he, hv⟩)
  have harc' : ¬ Disjoint (vertices c') (vertices (boundary B)) := by
    have := mt hD.disjoint_boundary_iff.1 harc
    rw [disjoint_left] at this ⊢
    exact fun h => this fun v hv hvb => h hv ((hiff v hv).2 hvb)
  obtain ⟨M₀, R₀, hs₂, hM₀, hR₀, -⟩ := hB.exists_split_arc hcB harc'
  rcases hs₂.edges_subset_or (fun e he => hs.symm.mem_edges_left he) hD.curve.connected hcc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨L, B, M₀, R₀, hD, hcc, hs, hs₂, hL, hB, hM₀, hR₀, hcB, harc', hc'L, h2, h1⟩
  · exact ⟨L, B, R₀, M₀, hD, hcc, hs, hs₂.symm, hL, hB, hR₀, hM₀, hcB, harc', hc'L, h2, h1⟩

namespace IsArcCut

variable (h : IsArcCut σ T c c' L B M R)

include h

omit [DecidableEq γ] in
/-- The three discs are parts of the cut disc. -/
theorem subsets : L ⊆ T ∧ M ⊆ B ∧ R ⊆ B ∧ B ⊆ T :=
  ⟨by rw [← h.split.union_eq]; exact subset_union_left,
    by rw [← h.split'.union_eq]; exact subset_union_left,
    by rw [← h.split'.union_eq]; exact subset_union_right,
    by rw [← h.split.union_eq]; exact subset_union_right⟩

omit [DecidableEq γ] in
/-- The arcs are made of edges. -/
theorem card_eq {e : Finset α} (he : e ∈ c ∪ c') : e.card = 2 :=
  (mem_edges.1 (mem_filter.1 (h.double.subset_partners he)).1).1

omit [DecidableEq γ] in
/-- The outer discs do not meet. -/
theorem disjoint_left_far : Disjoint (vertices L) (vertices R) :=
  Finset.disjoint_left.2 fun _ hL hR => Finset.disjoint_left.1 h.disjoint_far
    (h.split.vertices_inter ▸ mem_inter.2 ⟨hL, vertices_mono h.subsets.2.2.1 hR⟩) hR

omit [DecidableEq γ] in
/-- The first arc does not reach the far disc. -/
theorem notMem_edges_far {e : Finset α} (he : e ∈ c) : e ∉ edges R := fun hR => by
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by rw [(mem_edges.1 hR).1]; norm_num)
  exact Finset.disjoint_left.1 h.disjoint_far (mem_vertices.2 ⟨e, he, hv⟩)
    (edge_subset_vertices hR hv)

omit [DecidableEq γ] in
/-- The partner arc does not reach the near disc. -/
theorem notMem_edges_left {e : Finset α} (he : e ∈ c') : e ∉ edges L := fun hL => by
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by rw [(mem_edges.1 hL).1]; norm_num)
  exact Finset.disjoint_left.1 h.disjoint_left (mem_vertices.2 ⟨e, he, hv⟩)
    (edge_subset_vertices hL hv)

omit [DecidableEq γ] in
/-- The rims of the three discs. -/
theorem boundaries :
    boundary L = (edges L ∩ boundary T) ∪ c ∧ boundary R = (edges R ∩ boundary T) ∪ c' ∧
      boundary M = (edges M ∩ boundary T) ∪ (c ∪ c') := by
  refine ⟨h.split.boundary_left, ?_, ?_⟩
  · rw [h.split'.boundary_right, h.split.boundary_right]
    ext e
    simp only [mem_union, mem_inter]
    refine ⟨fun he => he.imp (fun ⟨hR, hb⟩ => ⟨hR, hb.elim And.right fun hc =>
      absurd hR (h.notMem_edges_far hc)⟩) id, fun he => he.imp (fun ⟨hR, hb⟩ =>
      ⟨hR, .inl ⟨edges_mono h.subsets.2.2.1 hR, hb⟩⟩) id⟩
  · rw [h.split'.boundary_left, h.split.boundary_right]
    ext e
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hM, ⟨-, hb⟩ | hc⟩ | hc')
      · exact .inl ⟨hM, hb⟩
      · exact .inr (.inl hc)
      · exact .inr (.inr hc')
    · rintro (⟨hM, hb⟩ | hc | hc')
      · exact .inl ⟨hM, .inl ⟨edges_mono h.subsets.2.1 hM, hb⟩⟩
      · exact .inl ⟨h.subset_middle hc, .inr hc⟩
      · exact .inr hc'

omit [DecidableEq γ] in
/-- Away from the arcs a vertex of an outer disc sees that disc alone. -/
theorem mem_of_mem {v : α} (hv : v ∉ vertices (c ∪ c')) {t : Finset α} (ht : t ∈ T) (hvt : v ∈ t) :
    (v ∈ vertices L → t ∈ L) ∧ (v ∈ vertices R → t ∈ R) ∧ (v ∈ vertices M → t ∈ M) := by
  rw [vertices_union, mem_union, not_or] at hv
  refine ⟨fun hL => h.split.mem_left_of_mem hL hv.1 ht hvt, fun hR => ?_, fun hM => ?_⟩
  · exact h.split'.symm.mem_left_of_mem hR hv.2
      (h.split.symm.mem_left_of_mem (vertices_mono h.subsets.2.2.1 hR) hv.1 ht hvt) hvt
  · exact h.split'.mem_left_of_mem hM hv.2
      (h.split.symm.mem_left_of_mem (vertices_mono h.subsets.2.1 hM) hv.1 ht hvt) hvt

omit [DecidableEq γ] in
/-- The move which leaves out the middle disc. -/
theorem isMove_short : IsMove σ T (c ∪ c') L R where
  subset_partners := h.double.subset_partners
  image_mem := h.double.image_mem
  closed := h.double.closed
  left_subset := h.subsets.1
  right_subset := h.subsets.2.2.1.trans h.subsets.2.2.2
  disjoint := Finset.disjoint_left.2 fun t hL hR =>
    Finset.disjoint_left.1 h.split.disjoint hL (h.subsets.2.2.1 hR)
  vertices_inter v hv := absurd (mem_inter.1 hv).2
    (Finset.disjoint_left.1 h.disjoint_left_far (mem_inter.1 hv).1)
  edges_inter e he := by
    obtain ⟨v, hv⟩ := card_pos.1
      (show 0 < e.card by rw [(mem_edges.1 (mem_inter.1 he).1).1]; norm_num)
    exact absurd (edge_subset_vertices (mem_inter.1 he).2 hv)
      (Finset.disjoint_left.1 h.disjoint_left_far (edge_subset_vertices (mem_inter.1 he).1 hv))
  vertices_out v hv hvZ t ht hvt := (mem_union.1 hv).elim
    (fun hL => mem_union_left _ ((h.mem_of_mem hvZ ht hvt).1 hL))
    fun hR => mem_union_right _ ((h.mem_of_mem hvZ ht hvt).2.1 hR)
  degree_left e he := (mem_union.1 he).elim h.split.degree_le_one fun hc => by
    rw [degree_eq_zero (h.card_eq he) (h.notMem_edges_left hc)]; omega
  degree_right e he := (mem_union.1 he).elim (fun hc => by
    rw [degree_eq_zero (h.card_eq he) (h.notMem_edges_far hc)]; omega) h.split'.symm.degree_le_one
  full_left e he v hve hv := (mem_union.1 he).elim h.split.mem_edges_left fun hc =>
    absurd hv (Finset.disjoint_left.1 h.disjoint_left (mem_vertices.2 ⟨e, hc, hve⟩))
  full_right e he v hve hv := (mem_union.1 he).elim (fun hc =>
    absurd hv (Finset.disjoint_left.1 h.disjoint_far (mem_vertices.2 ⟨e, hc, hve⟩)))
    h.split'.symm.mem_edges_left

omit [DecidableEq γ] in
/-- The move which turns the middle disc over. -/
theorem isMove_long : IsMove σ T (c ∪ c') (L ∪ R) M where
  subset_partners := h.double.subset_partners
  image_mem := h.double.image_mem
  closed := h.double.closed
  left_subset := union_subset h.subsets.1 (h.subsets.2.2.1.trans h.subsets.2.2.2)
  right_subset := h.subsets.2.1.trans h.subsets.2.2.2
  disjoint := disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun t hL hM =>
    Finset.disjoint_left.1 h.split.disjoint hL (h.subsets.2.1 hM), h.split'.disjoint.symm⟩
  vertices_inter v hv := by
    rw [mem_inter, vertices_union, mem_union] at hv
    rw [vertices_union, mem_union]
    exact hv.1.imp
      (fun hL => h.split.vertices_inter ▸ mem_inter.2 ⟨hL, vertices_mono h.subsets.2.1 hv.2⟩)
      fun hR => h.split'.vertices_inter ▸ mem_inter.2 ⟨hv.2, hR⟩
  edges_inter e he := by
    rw [mem_inter, edges_union, mem_union] at he
    rw [mem_union]
    exact he.1.imp
      (fun hL => h.split.edges_inter ▸ mem_inter.2 ⟨hL, edges_mono h.subsets.2.1 he.2⟩)
      fun hR => h.split'.edges_inter ▸ mem_inter.2 ⟨he.2, hR⟩
  vertices_out v hv hvZ t ht hvt := by
    rw [mem_union, vertices_union, mem_union] at hv
    rcases hv with (hv | hv) | hv
    · exact mem_union_left _ (mem_union_left _ ((h.mem_of_mem hvZ ht hvt).1 hv))
    · exact mem_union_left _ (mem_union_right _ ((h.mem_of_mem hvZ ht hvt).2.1 hv))
    · exact mem_union_right _ ((h.mem_of_mem hvZ ht hvt).2.2 hv)
  degree_left e he := by
    have hd : Disjoint L R := Finset.disjoint_left.2 fun t hL hR =>
      Finset.disjoint_left.1 h.split.disjoint hL (h.subsets.2.2.1 hR)
    rw [degree_union hd]
    rcases mem_union.1 he with hc | hc
    · rw [degree_eq_zero (h.card_eq he) (h.notMem_edges_far hc), add_zero]
      exact h.split.degree_le_one hc
    · rw [degree_eq_zero (h.card_eq he) (h.notMem_edges_left hc), zero_add]
      exact h.split'.symm.degree_le_one hc
  degree_right e he := (mem_union.1 he).elim (fun hc =>
    (card_le_card (filter_subset_filter _ h.subsets.2.1)).trans (h.split.symm.degree_le_one hc))
    h.split'.degree_le_one
  full_left e he v _ _ := by
    rw [edges_union]
    exact (mem_union.1 he).elim (fun hc => mem_union_left _ (h.split.mem_edges_left hc))
      fun hc => mem_union_right _ (h.split'.symm.mem_edges_left hc)
  full_right e he v _ _ := (mem_union.1 he).elim (fun hc => h.subset_middle hc)
    h.split'.mem_edges_left

omit [DecidableEq γ] in
/-- Counting the arcs: one vertex more than edges. -/
theorem card_vertices (hT : eulerChar T = 1) : ((vertices c).card : ℤ) = c.card + 1 ∧
    ((vertices c').card : ℤ) = c'.card + 1 := by
  have key : ∀ {T Z A B : Finset (Finset α)}, IsSplit T Z A B → eulerChar T = 1 →
      eulerChar A = 1 → eulerChar B = 1 → ((vertices Z).card : ℤ) = Z.card + 1 := by
    intro T Z A B hs hT hA hB
    have := hs.eulerChar_add
    omega
  exact ⟨key h.split hT h.disc_left.eulerChar_eq h.disc_right.eulerChar_eq,
    key h.split' h.disc_right.eulerChar_eq h.disc_middle.eulerChar_eq h.disc_far.eulerChar_eq⟩

end IsArcCut

end Canon.TriangleSurface

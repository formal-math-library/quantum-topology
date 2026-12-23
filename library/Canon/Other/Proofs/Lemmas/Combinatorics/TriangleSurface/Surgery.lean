import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery.Arcs

/-!
# Removing all crossings of a folded disc

At an arc of crossings one of two moves keeps the product of the labels around the rim
non-trivial, and closed curves of crossings can always be removed. So a folded disc with
non-trivial rim product gives one of the same triangles without crossings.
-/

namespace Canon.TriangleSurface

open Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {g : α → γ} {σ : α → α}
  {G : Type*} [Group G] {ℓ : γ → γ → G} {T₀ T C c c' L B M R : Finset (Finset α)}

omit [DecidableEq α] [DecidableEq γ] in
/-- The product along a relabelled path. -/
theorem pathProd_map (f : α → γ) (l : List α) :
    pathProd ℓ (l.map f) = pathProd (fun a b => ℓ (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [List.map_cons, pathProd] at ih ⊢; rw [ih]

omit [DecidableEq α] [DecidableEq γ] in
/-- The product around a relabelled rim. -/
theorem rimProd_map (f : α → γ) (l : List α) :
    rimProd ℓ (l.map f) = rimProd (fun a b => ℓ (f a) (f b)) l := by
  rw [rimProd, rimProd, cyclicPairs, cyclicPairs, ← List.map_rotate, List.zip_map, List.map_map]
  rfl

omit [DecidableEq γ] in
/-- The vertices of a path with an edge lie on its edges. -/
theorem exists_mem_pathEdges {v a b : α} {l : List α} (hv : v ∈ a :: b :: l) :
    ∃ e ∈ pathEdges (a :: b :: l), v ∈ e := by
  induction l generalizing a b with
  | nil => exact ⟨{a, b}, by simp [pathEdges], by simpa using hv⟩
  | cons c l ih =>
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨{v, b}, by simp [pathEdges], by simp⟩
    · obtain ⟨e, he, hve⟩ := ih hv
      exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

omit [DecidableEq γ] in
/-- A closed path of distinct vertices through the boundary edges of a disc is its rim. -/
theorem IsDisc.isRim_cons (hT : IsDisc T) {x : α} {t : List α} (hn : (x :: t).Nodup)
    (he : (pathEdges (x :: t ++ [x])).toFinset = boundary T) : IsRim T (x :: t) := by
  refine TriangleSurface.isRim_cons hn ?_ he
  by_contra hlt
  obtain ⟨e, heb⟩ := hT.boundary_nonempty
  obtain ⟨v, hv⟩ := card_pos.1
    (show 0 < e.card by rw [(mem_edges.1 (boundary_subset_edges heb)).1]; norm_num)
  have h2 := hT.card_boundary_at v
  rw [if_pos (mem_vertices.2 ⟨e, heb, hv⟩), ← he] at h2
  rcases t with _ | ⟨y, _ | ⟨z, t⟩⟩
  · have := (card_filter_le (pathEdges (x :: [] ++ [x])).toFinset (v ∈ ·))
    simp [pathEdges] at this h2
    omega
  · have := (card_filter_le (pathEdges (x :: [y] ++ [x])).toFinset (v ∈ ·))
    simp [pathEdges, Finset.pair_comm y x] at this h2
    omega
  · simp at hlt

omit [DecidableEq γ] in
/-- A path in the boundary which avoids the cut inside stays on one side. -/
theorem IsSplit.path_side {Z A B : Finset (Finset α)} (h : IsSplit T Z A B) (a z : α)
    (p : List α) (hp : ∀ e ∈ pathEdges (a :: p ++ [z]), e ∈ boundary T)
    (hZ : ∀ v ∈ p, v ∉ vertices Z) :
    (∀ e ∈ pathEdges (a :: p ++ [z]), e ∈ edges A) ∨
      ∀ e ∈ pathEdges (a :: p ++ [z]), e ∉ edges A := by
  induction p generalizing a with
  | nil =>
    by_cases ha : ({a, z} : Finset α) ∈ edges A
    · exact .inl (by simpa [pathEdges] using ha)
    · exact .inr (by simpa [pathEdges] using ha)
  | cons b p ih =>
    have hrest := ih b (fun e he => hp e (List.mem_cons_of_mem _ he))
      fun v hv => hZ v (List.mem_cons_of_mem _ hv)
    have hb := hZ b List.mem_cons_self
    obtain ⟨e₁, he₁, hbe₁⟩ : ∃ e ∈ pathEdges (b :: p ++ [z]), b ∈ e := by
      cases p with
      | nil => exact ⟨{b, z}, by simp [pathEdges], by simp⟩
      | cons c p => exact ⟨{b, c}, by simp [pathEdges], by simp⟩
    have he₀ : ({a, b} : Finset α) ∈ boundary T := hp _ (by simp [pathEdges])
    have hside : ∀ {e : Finset α}, e ∈ boundary T → e ∉ edges A → b ∈ e → b ∈ vertices B := by
      intro e he heA hbe
      have := boundary_subset_edges he
      rw [← h.union_eq, edges_union, mem_union] at this
      exact edge_subset_vertices (this.resolve_left heA) hbe
    have hiff : ({a, b} : Finset α) ∈ edges A ↔ e₁ ∈ edges A := by
      constructor <;> intro hA <;> by_contra hA'
      · exact hb (h.vertices_inter ▸ mem_inter.2 ⟨edge_subset_vertices hA (by simp),
          hside (hp e₁ (List.mem_cons_of_mem _ he₁)) hA' hbe₁⟩)
      · exact hb (h.vertices_inter ▸ mem_inter.2 ⟨edge_subset_vertices hA hbe₁,
          hside he₀ hA' (by simp)⟩)
    simp only [List.cons_append, pathEdges, List.mem_cons, forall_eq_or_imp] at hrest ⊢
    rcases hrest with hr | hr
    · exact .inl ⟨hiff.2 (hr _ he₁), hr⟩
    · exact .inr ⟨fun hA => hr _ he₁ (hiff.1 hA), hr⟩

namespace IsArcCut

variable (h : IsArcCut σ T c c' L B M R)

include h

omit [DecidableEq γ] in
/-- A boundary vertex on one of the three discs ends a boundary edge there. -/
theorem exists_boundary_edge {u : α} (hu : u ∈ vertices (boundary T)) :
    (u ∈ vertices L → ∃ e ∈ edges L ∩ boundary T, u ∈ e) ∧
      (u ∈ vertices R → ∃ e ∈ edges R ∩ boundary T, u ∈ e) ∧
      (u ∈ vertices M → ∃ e ∈ edges M ∩ boundary T, u ∈ e) := by
  have hB : u ∈ vertices B → u ∈ vertices (boundary B) := by
    intro huB
    obtain ⟨e, he, hue⟩ :=
      h.split.symm.exists_boundary_edge h.disc_right h.double.curve hu huB
    exact mem_vertices.2 ⟨e, h.split.boundary_right.symm ▸ mem_union_left _ he, hue⟩
  refine ⟨fun hL => h.split.exists_boundary_edge h.disc_left h.double.curve hu hL,
    fun hR => ?_, fun hM => ?_⟩
  · obtain ⟨e, he, hue⟩ := h.split'.symm.exists_boundary_edge h.disc_far h.curve_right
      (hB (vertices_mono h.subsets.2.2.1 hR)) hR
    rw [mem_inter, h.split.boundary_right, mem_union, mem_inter] at he
    exact ⟨e, mem_inter.2 ⟨he.1, (he.2.resolve_right fun hc =>
      Finset.disjoint_left.1 h.disjoint_far (mem_vertices.2 ⟨e, hc, hue⟩) hR).2⟩, hue⟩
  · by_cases huc : u ∈ vertices c
    · obtain ⟨e, he, hue⟩ := h.split.symm.exists_boundary_edge h.disc_right h.double.curve hu
        (vertices_mono h.subsets.2.1 hM)
      obtain ⟨heB, heb⟩ := mem_inter.1 he
      obtain ⟨hc, t, ht, het⟩ := mem_edges.1 heB
      refine ⟨e, mem_inter.2 ⟨mem_edges.2 ⟨hc, t, ?_, het⟩, heb⟩, hue⟩
      exact h.split'.mem_left_of_mem hM (Finset.disjoint_left.1 h.disjoint_curves huc) ht (het hue)
    · obtain ⟨e, he, hue⟩ := h.split'.exists_boundary_edge h.disc_middle h.curve_right
        (hB (vertices_mono h.subsets.2.1 hM)) hM
      rw [mem_inter, h.split.boundary_right, mem_union, mem_inter] at he
      exact ⟨e, mem_inter.2 ⟨he.1,
        (he.2.resolve_right fun hc => huc (mem_vertices.2 ⟨e, hc, hue⟩)).2⟩, hue⟩

/-- The result of leaving out the middle disc: a disc, with known boundary. -/
theorem short (hF : IsFolded T g σ) :
    IsDisc (reglue σ (c ∪ c') L R) ∧
      boundary (reglue σ (c ∪ c') L R) = (edges L ∩ boundary T) ∪
        (edges R ∩ boundary T).image (Finset.image (swapAt σ (c ∪ c'))) := by
  have hM := h.isMove_short
  obtain ⟨hS, hE, hB, hχ⟩ :=
    hM.isSurface_reglue hF h.disc_left.toIsSurface h.disc_far.toIsSurface
  have hσc : ∀ e ∈ c, e.image σ ∈ c' := fun e he =>
    h.double.image_eq ▸ mem_image_of_mem _ he
  have hZ : (c ∪ c').filter (fun e => e ∈ edges L ∧ e.image σ ∈ edges R) = c := by
    ext e
    simp only [mem_filter, mem_union]
    refine ⟨fun he => he.1.resolve_right fun hc => h.notMem_edges_left hc he.2.1,
      fun he => ⟨.inl he, h.split.mem_edges_left he,
        h.split'.symm.mem_edges_left (hσc e he)⟩⟩
  rw [hZ] at hE hB hχ
  have hr : c'.image (Finset.image (swapAt σ (c ∪ c'))) = c := by
    refine (congrArg (Finset.image (Finset.image (swapAt σ (c ∪ c')))) h.double.image_eq.symm).trans
      ?_
    rw [image_image]
    conv_rhs => rw [← image_id (s := c)]
    refine image_congr fun e he => ?_
    change (e.image σ).image _ = e
    rw [IsMove.image_swapAt_of_mem (mem_union_right _ (hσc e he)), image_image,
      hF.involutive.comp_self, image_id]
  have hb : boundary (reglue σ (c ∪ c') L R) = (edges L ∩ boundary T) ∪
      (edges R ∩ boundary T).image (Finset.image (swapAt σ (c ∪ c'))) := by
    rw [hB, h.boundaries.1, h.boundaries.2.1, image_union, hr, union_union_union_comm, union_self,
      union_sdiff_right, sdiff_eq_self_of_disjoint]
    refine Finset.disjoint_left.2 fun e he hec => ?_
    have hint := hF.partners_interior e (h.double.subset_partners (mem_union_left _ hec))
    rcases mem_union.1 he with he | he
    · exact hint (mem_inter.1 he).2
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      obtain ⟨hfR, hfb⟩ := mem_inter.1 hf
      rcases hF.edge_eq _ (mem_filter.1 (h.double.subset_partners (mem_union_left _ hec))).1 f
        (boundary_subset_edges hfb) (IsMove.image_swapAt hF f) with h' | h'
      · exact hint (h' ▸ hfb)
      · exact hF.partners_interior _ (h.double.subset_partners (mem_union_right _ (hσc _ hec)))
          (h' ▸ hfb)
  refine ⟨⟨hS, ?_, ?_, ?_⟩, hb⟩
  · refine h.disc_left.connected.union
      (h.disc_far.connected.image (hM.swapAt_injective hF).injOn) ?_
    rw [hE]
    exact h.double.curve.nonempty
  · obtain ⟨e, he⟩ := h.double.curve.nonempty
    obtain ⟨v, hv⟩ := not_disjoint_iff.1
      (fun hd : Disjoint (vertices c') (vertices (boundary B)) => h.meets hd)
    obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv.1
    have hvR := edge_subset_vertices (h.split'.symm.mem_edges_left hf) hvf
    obtain ⟨b, hb', hvb⟩ := h.split'.symm.exists_boundary_edge h.disc_far h.curve_right hv.2 hvR
    rw [mem_inter, h.split.boundary_right, mem_union, mem_inter] at hb'
    rw [hb]
    exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_inter.2 ⟨hb'.1, (hb'.2.resolve_right
      fun hc => h.notMem_edges_far hc hb'.1).2⟩))⟩
  · rw [hχ, h.disc_left.eulerChar_eq, h.disc_far.eulerChar_eq,
      (h.card_vertices hF.eulerChar_eq).1]
    ring

/-- The result of turning the middle disc over: a disc, with known boundary. -/
theorem long (hF : IsFolded T g σ) :
    IsDisc (reglue σ (c ∪ c') (L ∪ R) M) ∧
      boundary (reglue σ (c ∪ c') (L ∪ R) M) = (edges L ∩ boundary T) ∪ (edges R ∩ boundary T) ∪
        (edges M ∩ boundary T).image (Finset.image (swapAt σ (c ∪ c'))) := by
  have hM := h.isMove_long
  have hd : Disjoint L R := Finset.disjoint_left.2 fun t hL hR =>
    Finset.disjoint_left.1 h.split.disjoint hL (h.subsets.2.2.1 hR)
  have hv0 : vertices L ∩ vertices R = ∅ :=
    disjoint_iff_inter_eq_empty.1 h.disjoint_left_far
  have he0 : edges L ∩ edges R = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨v, hv⟩ := card_pos.1
      (show 0 < e.card by rw [(mem_edges.1 (mem_inter.1 he).1).1]; norm_num)
    exact Finset.disjoint_left.1 h.disjoint_left_far (edge_subset_vertices (mem_inter.1 he).1 hv)
      (edge_subset_vertices (mem_inter.1 he).2 hv)
  obtain ⟨hLR, hbLR⟩ := h.disc_left.toIsSurface.union h.disc_far.toIsSurface hd (by simp [he0])
    (by simp [he0]) (by simp [hv0])
  obtain ⟨hS, hE, hB, hχ⟩ := hM.isSurface_reglue hF hLR h.disc_middle.toIsSurface
  have hσ : ∀ e ∈ c ∪ c', e.image σ ∈ c ∪ c' := h.double.image_mem
  have hσc : ∀ e ∈ c, e.image σ ∈ c' := fun e he =>
    h.double.image_eq ▸ mem_image_of_mem _ he
  have hσσ : ∀ e : Finset α, (e.image σ).image σ = e := fun e => by
    rw [image_image, hF.involutive.comp_self, image_id]
  have hσc' : ∀ e ∈ c', e.image σ ∈ c := fun e he => by
    obtain ⟨f, hf, rfl⟩ := mem_image.1 (h.double.image_eq.symm ▸ he : e ∈ c.image (Finset.image σ))
    rwa [hσσ]
  have hZ : (c ∪ c').filter (fun e => e ∈ edges (L ∪ R) ∧ e.image σ ∈ edges M) = c ∪ c' := by
    refine filter_eq_self.2 fun e he => ?_
    rw [edges_union]
    rcases mem_union.1 he with he | he
    · exact ⟨mem_union_left _ (h.split.mem_edges_left he),
        h.split'.mem_edges_left (hσc e he)⟩
    · exact ⟨mem_union_right _ (h.split'.symm.mem_edges_left he),
        h.subset_middle (hσc' e he)⟩
  rw [hZ] at hE hB hχ
  have hr : (c ∪ c').image (Finset.image (swapAt σ (c ∪ c'))) = c ∪ c' := by
    refine Subset.antisymm (fun e he => ?_) fun e he => ?_
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      rw [IsMove.image_swapAt_of_mem hf]
      exact hσ f hf
    · exact mem_image.2 ⟨_, hσ e he, by rw [IsMove.image_swapAt_of_mem (hσ e he), hσσ]⟩
  have hb : boundary (reglue σ (c ∪ c') (L ∪ R) M) =
      (edges L ∩ boundary T) ∪ (edges R ∩ boundary T) ∪
        (edges M ∩ boundary T).image (Finset.image (swapAt σ (c ∪ c'))) := by
    rw [hB, hbLR, he0, sdiff_empty, h.boundaries.1, h.boundaries.2.1, h.boundaries.2.2,
      image_union, hr]
    ext e
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨((he | he) | (he | he)) | (he | he), hn⟩
      · exact .inl (.inl he)
      · exact absurd (.inl he) hn
      · exact .inl (.inr he)
      · exact absurd (.inr he) hn
      · exact .inr he
      · exact absurd he hn
    · intro he
      refine ⟨?_, fun hec => ?_⟩
      · rcases he with (he | he) | he
        · exact .inl (.inl (.inl he))
        · exact .inl (.inr (.inl he))
        · exact .inr (.inl he)
      · have hec' : e ∈ c ∪ c' := mem_union.2 hec
        have hint := hF.partners_interior e (h.double.subset_partners hec')
        rcases he with (he | he) | he
        · exact hint (mem_inter.1 he).2
        · exact hint (mem_inter.1 he).2
        · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
          obtain ⟨-, hfb⟩ := mem_inter.1 hf
          rcases hF.edge_eq _ (mem_filter.1 (h.double.subset_partners hec')).1 f
            (boundary_subset_edges hfb) (IsMove.image_swapAt hF f) with h' | h'
          · exact hint (h' ▸ hfb)
          · exact hF.partners_interior _ (h.double.subset_partners (hσ _ hec')) (h' ▸ hfb)
  refine ⟨⟨hS, ?_, ?_, ?_⟩, hb⟩
  · have hinj := (hM.swapAt_injective hF).injOn (s := (vertices M : Set α))
    obtain ⟨e, he⟩ := h.double.curve.nonempty
    obtain ⟨e', he'⟩ := h.double.curve'.nonempty
    have shared : ∀ x ∈ c ∪ c', x.image σ ∈ edges M →
        x ∈ edges (M.image (Finset.image (swapAt σ (c ∪ c')))) := fun x hx hxM => by
      rw [edges_image hinj]
      exact mem_image.2 ⟨_, hxM, by rw [IsMove.image_swapAt_of_mem (hσ x hx), hσσ]⟩
    rw [reglue, union_right_comm]
    exact (h.disc_left.connected.union (h.disc_middle.connected.image hinj)
      ⟨e, mem_inter.2 ⟨h.split.mem_edges_left he,
        shared e (mem_union_left _ he) (h.split'.mem_edges_left (hσc e he))⟩⟩).union
      h.disc_far.connected ⟨e', mem_inter.2 ⟨edges_mono subset_union_right
        (shared e' (mem_union_right _ he') (h.subset_middle (hσc' e' he'))),
        h.split'.symm.mem_edges_left he'⟩⟩
  · obtain ⟨v, hv⟩ := not_disjoint_iff.1
      (fun hd : Disjoint (vertices c') (vertices (boundary B)) => h.meets hd)
    obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv.1
    have hvR := edge_subset_vertices (h.split'.symm.mem_edges_left hf) hvf
    obtain ⟨b, hb', hvb⟩ := h.split'.symm.exists_boundary_edge h.disc_far h.curve_right hv.2 hvR
    rw [mem_inter, h.split.boundary_right, mem_union, mem_inter] at hb'
    rw [hb]
    exact ⟨b, mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hb'.1, (hb'.2.resolve_right
      fun hc => h.notMem_edges_far hc hb'.1).2⟩))⟩
  · have hu := eulerChar_union hd
    rw [hv0, he0, h.disc_left.eulerChar_eq, h.disc_far.eulerChar_eq] at hu
    have hcv : Disjoint (vertices c) (vertices c') := h.disjoint_curves
    have hc2 : ((vertices (c ∪ c')).card : ℤ) - (c ∪ c').card = 2 := by
      obtain ⟨h1, h2⟩ := h.card_vertices hF.eulerChar_eq
      rw [vertices_union, card_union_of_disjoint hcv, card_union_of_disjoint]
      · push_cast
        omega
      · refine Finset.disjoint_left.2 fun e he he' => ?_
        obtain ⟨v, hv⟩ := card_pos.1
          (show 0 < e.card by rw [h.card_eq (mem_union_left _ he)]; norm_num)
        exact Finset.disjoint_left.1 hcv (mem_vertices.2 ⟨e, he, hv⟩) (mem_vertices.2 ⟨e, he', hv⟩)
    rw [hχ, hu, h.disc_middle.eulerChar_eq, hc2]
    simp

end IsArcCut

omit [DecidableEq γ] in
/-- An arc has two ends on the boundary. -/
theorem IsCurve.exists_ends {Z : Finset (Finset α)} (hZ : IsCurve T Z)
    (hcard : ((vertices Z).card : ℤ) = Z.card + 1) :
    ∃ a b, a ≠ b ∧ a ∈ vertices Z ∧ b ∈ vertices Z ∧ a ∈ vertices (boundary T) ∧
      b ∈ vertices (boundary T) ∧
      ∀ v ∈ vertices Z, v ∈ vertices (boundary T) → v = a ∨ v = b := by
  have hsum := sum_card_at (F := Z) fun e he => (mem_edges.1 (mem_sdiff.1 (hZ.subset he)).1).1
  rw [sum_congr rfl hZ.card_at] at hsum
  have h2 : ∑ v ∈ vertices Z, (if v ∈ vertices (boundary T) then 1 else 2) +
      ((vertices Z).filter (· ∈ vertices (boundary T))).card = 2 * (vertices Z).card := by
    rw [card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v _ => by split_ifs <;> rfl
  have hends : ((vertices Z).filter (· ∈ vertices (boundary T))).card = 2 := by omega
  obtain ⟨a, b, hab, heq⟩ := card_eq_two.1 hends
  have ha : a ∈ (vertices Z).filter (· ∈ vertices (boundary T)) := by rw [heq]; simp
  have hb : b ∈ (vertices Z).filter (· ∈ vertices (boundary T)) := by rw [heq]; simp
  refine ⟨a, b, hab, (mem_filter.1 ha).1, (mem_filter.1 hb).1, (mem_filter.1 ha).2,
    (mem_filter.1 hb).2, fun v hv hvb => ?_⟩
  have : v ∈ ({a, b} : Finset α) := heq ▸ mem_filter.2 ⟨hv, hvb⟩
  simpa using this

omit [DecidableEq γ] in
/-- The rim of a disc cut by an arc and its partner, split at their ends: from one end of the arc
along the near disc to the other, then middle, far and middle disc. -/
theorem IsArcCut.exists_rim_split (h : IsArcCut σ T c c' L B M R) (hT : IsDisc T)
    {ℓ : α → α → G} (hℓ : ∀ a b, ℓ b a = (ℓ a b)⁻¹)
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ l ≠ 1) :
    ∃ a₀ p a₁ q₁ x q₂ y q₃,
      (a₀ :: (p ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃)))).Nodup ∧
      a₀ ∈ vertices c ∧ a₁ ∈ vertices c ∧ x ∈ vertices c' ∧ y ∈ vertices c' ∧
      (∀ v ∈ a₀ :: (p ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃))), v ∈ vertices (boundary T)) ∧
      (∀ v ∈ vertices (c ∪ c'), v ∈ vertices (boundary T) →
        v = a₀ ∨ v = a₁ ∨ v = x ∨ v = y) ∧
      (pathEdges (a₀ :: p ++ [a₁])).toFinset = edges L ∩ boundary T ∧
      (pathEdges (x :: q₂ ++ [y])).toFinset = edges R ∩ boundary T ∧
      (pathEdges (a₁ :: q₁ ++ [x])).toFinset ∪ (pathEdges (y :: q₃ ++ [a₀])).toFinset =
        edges M ∩ boundary T ∧
      pathProd ℓ (a₀ :: p ++ [a₁]) * pathProd ℓ (a₁ :: q₁ ++ [x]) *
        pathProd ℓ (x :: q₂ ++ [y]) * pathProd ℓ (y :: q₃ ++ [a₀]) ≠ 1 := by
  obtain ⟨hcL, hcR⟩ := h.card_vertices hT.eulerChar_eq
  obtain ⟨a₀, a₁, haa, ha₀, ha₁, ha₀b, ha₁b, hends⟩ := h.double.curve.exists_ends hcL
  obtain ⟨l, hl, hne⟩ := hl
  obtain ⟨t, htrim, hte, htrot⟩ := hl.exists_start ha₀b
  replace hne : pathProd ℓ (a₀ :: t ++ [a₀]) ≠ 1 := by
    rw [← rimProd_cons]
    exact fun hh => hne ((rimProd_eq_one_iff_of_isRotated ℓ htrot).1 hh)
  have hmemb : ∀ v ∈ a₀ :: t, v ∈ vertices (boundary T) := by
    intro v hv
    obtain ⟨b, l', hl'⟩ : ∃ b l', t ++ [a₀] = b :: l' := by cases t <;> simp
    obtain ⟨e, he, hve⟩ := exists_mem_pathEdges (l := l') (a := a₀) (b := b) (v := v)
      (hl' ▸ by simp only [List.mem_cons, List.mem_append] at hv ⊢; tauto)
    rw [← hl', ← List.cons_append] at he
    exact mem_vertices.2 ⟨e, hte ▸ List.mem_toFinset.2 he, hve⟩
  have hmem : ∀ {e : Finset α}, e ∈ boundary T ↔ e ∈ pathEdges (a₀ :: t ++ [a₀]) := fun {e} => by
    rw [← hte, List.mem_toFinset]
  have ha₁t : a₁ ∈ t := by
    obtain ⟨e, he, hae⟩ := mem_vertices.1 ha₁b
    have := mem_of_mem_pathEdges (hmem.1 he) hae
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      at this
    rcases this with h' | h' | h'
    · exact absurd h'.symm haa
    · exact h'
    · exact absurd h'.symm haa
  obtain ⟨p, q, hpq⟩ := List.mem_iff_append.1 ha₁t
  subst hpq
  have hnotZ : ∀ e ∈ boundary T, e ∉ c := fun e he hec =>
    (mem_sdiff.1 (h.double.curve.subset hec)).2 he
  obtain ⟨p, q, hnd, hte, hmemb, hne, hpL, hqL⟩ : ∃ p q, (a₀ :: (p ++ a₁ :: q)).Nodup ∧
      (pathEdges (a₀ :: (p ++ a₁ :: q) ++ [a₀])).toFinset = boundary T ∧
      (∀ v ∈ a₀ :: (p ++ a₁ :: q), v ∈ vertices (boundary T)) ∧
      pathProd ℓ (a₀ :: (p ++ a₁ :: q) ++ [a₀]) ≠ 1 ∧
      (∀ e ∈ pathEdges (a₀ :: p ++ [a₁]), e ∈ edges L) ∧
      ∀ e ∈ pathEdges (a₁ :: q ++ [a₀]), e ∉ edges L := by
    have hsplitE : pathEdges (a₀ :: (p ++ a₁ :: q) ++ [a₀]) =
        pathEdges (a₀ :: p ++ [a₁]) ++ pathEdges (a₁ :: q ++ [a₀]) := by
      rw [show a₀ :: (p ++ a₁ :: q) ++ [a₀] = (a₀ :: p) ++ a₁ :: (q ++ [a₀]) by simp,
        pathEdges_append]
      rfl
    have hnd := htrim.nodup
    have havoid : ∀ v, v ∈ p ∨ v ∈ q → v ∉ vertices c := by
      intro v hv hvc
      have hvt : v ∈ a₀ :: (p ++ a₁ :: q) := by simp; tauto
      rcases hends v hvc (hmemb v hvt) with rfl | rfl
      · simp [List.nodup_cons] at hnd
        rcases hv with hv | hv <;> simp [hv] at hnd
      · simp [List.nodup_cons, List.nodup_append] at hnd
        rcases hv with hv | hv
        · exact (hnd.2.2.2 v hv).1 rfl
        · exact hnd.2.2.1.1 hv
    have hbdE : ∀ e, e ∈ pathEdges (a₀ :: p ++ [a₁]) ∨ e ∈ pathEdges (a₁ :: q ++ [a₀]) ↔
        e ∈ boundary T := fun e => by rw [hmem, hsplitE, List.mem_append]
    obtain ⟨eL, heL, -⟩ :=
      h.split.exists_boundary_edge h.disc_left h.double.curve ha₀b
        (by
          obtain ⟨e, he, hae⟩ := mem_vertices.1 ha₀
          exact edge_subset_vertices (h.split.mem_edges_left he) hae)
    obtain ⟨eB, heB, -⟩ :=
      h.split.symm.exists_boundary_edge h.disc_right h.double.curve ha₀b
        (by
          obtain ⟨e, he, hae⟩ := mem_vertices.1 ha₀
          exact edge_subset_vertices (h.split.symm.mem_edges_left he) hae)
    obtain ⟨heL, heLb⟩ := mem_inter.1 heL
    obtain ⟨heB, heBb⟩ := mem_inter.1 heB
    have heBL : eB ∉ edges L := fun hh =>
      hnotZ eB heBb (h.split.edges_inter ▸ mem_inter.2 ⟨hh, heB⟩)
    rcases h.split.path_side a₀ a₁ p (fun e he => (hbdE e).1 (.inl he))
      (fun v hv => havoid v (.inl hv)) with hp | hp <;>
      rcases h.split.path_side a₁ a₀ q (fun e he => (hbdE e).1 (.inr he))
        (fun v hv => havoid v (.inr hv)) with hq | hq
    · exact absurd (((hbdE eB).2 heBb).elim (hp eB) (hq eB)) heBL
    · exact ⟨p, q, hnd, hte, hmemb, hne, hp, hq⟩
    · have hrev : a₀ :: (q.reverse ++ a₁ :: p.reverse) ++ [a₀] =
          (a₀ :: (p ++ a₁ :: q) ++ [a₀]).reverse := by simp
      refine ⟨q.reverse, p.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show q.reverse ++ a₁ :: p.reverse = (p ++ a₁ :: q).reverse by simp,
          List.nodup_cons, List.mem_reverse, List.nodup_reverse]
        exact List.nodup_cons.1 hnd
      · rw [hrev, pathEdges_reverse, List.toFinset_reverse, hte]
      · intro v hv
        refine hmemb v ?_
        simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hv ⊢
        tauto
      · rw [hrev, pathProd_reverse ℓ hℓ]
        simpa using hne
      · rw [show a₀ :: q.reverse ++ [a₁] = (a₁ :: q ++ [a₀]).reverse by simp, pathEdges_reverse]
        simpa using hq
      · rw [show a₁ :: p.reverse ++ [a₀] = (a₀ :: p ++ [a₁]).reverse by simp, pathEdges_reverse]
        simpa using hp
    · exact absurd heL (((hbdE eL).2 heLb).elim (hp eL) (hq eL))
  clear ha₁t hmem
  obtain ⟨x₀, y₀, hxy, hx₀, hy₀, hx₀b, hy₀b, hends'⟩ := h.double.curve'.exists_ends hcR
  have hinB : ∀ u ∈ vertices c', u ∈ vertices (boundary T) → u ∈ q := by
    intro u hu hub
    obtain ⟨f, hf, huf⟩ := mem_vertices.1 hu
    have huB : u ∈ vertices B := vertices_mono h.subsets.2.2.1
      (edge_subset_vertices (h.split'.symm.mem_edges_left hf) huf)
    obtain ⟨e, he, hue⟩ := h.split.symm.exists_boundary_edge h.disc_right h.double.curve hub huB
    obtain ⟨heB, heb⟩ := mem_inter.1 he
    rw [← hte, List.mem_toFinset,
      show a₀ :: (p ++ a₁ :: q) ++ [a₀] = (a₀ :: p) ++ a₁ :: (q ++ [a₀]) by simp,
      pathEdges_append, List.mem_append] at heb
    rcases heb with he' | he'
    · have heL := hpL e (by simpa using he')
      exact absurd (h.split.vertices_inter ▸ mem_inter.2 ⟨edge_subset_vertices heL hue, huB⟩)
        (fun hc => Finset.disjoint_left.1 h.disjoint_curves hc hu)
    · have := mem_of_mem_pathEdges he' hue
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with rfl | h' | rfl
      · exact absurd hu (Finset.disjoint_left.1 h.disjoint_curves ha₁)
      · exact h'
      · exact absurd hu (Finset.disjoint_left.1 h.disjoint_curves ha₀)
  obtain ⟨q₁, x, q₂, y, q₃, rfl, hx, hy, hxyset⟩ : ∃ q₁ x q₂ y q₃,
      q = q₁ ++ x :: (q₂ ++ y :: q₃) ∧ x ∈ vertices c' ∧ y ∈ vertices c' ∧
      ∀ v ∈ vertices c', v ∈ vertices (boundary T) → v = x ∨ v = y := by
    obtain ⟨r₁, r₂, hr⟩ := List.mem_iff_append.1 (hinB x₀ hx₀ hx₀b)
    have hy' : y₀ ∈ r₁ ++ x₀ :: r₂ := hr ▸ hinB y₀ hy₀ hy₀b
    simp only [List.mem_append, List.mem_cons] at hy'
    rcases hy' with hy' | hy' | hy'
    · obtain ⟨s₁, s₂, rfl⟩ := List.mem_iff_append.1 hy'
      exact ⟨s₁, y₀, s₂, x₀, r₂, by simp [hr], hy₀, hx₀,
        fun v hv hvb => (hends' v hv hvb).symm⟩
    · exact absurd hy'.symm hxy
    · obtain ⟨s₁, s₂, rfl⟩ := List.mem_iff_append.1 hy'
      exact ⟨r₁, x₀, s₁, y₀, s₂, hr, hx₀, hy₀, hends'⟩
  have hW : ∀ v ∈ vertices (c ∪ c'), v ∈ vertices (boundary T) →
      v = a₀ ∨ v = a₁ ∨ v = x ∨ v = y := by
    intro v hv hvb
    rw [vertices_union, mem_union] at hv
    rcases hv with hv | hv
    · rcases hends v hv hvb with h' | h' <;> simp [h']
    · rcases hxyset v hv hvb with h' | h' <;> simp [h']
  have hall : pathEdges (a₀ :: (p ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃))) ++ [a₀]) =
      pathEdges (a₀ :: p ++ [a₁]) ++ (pathEdges (a₁ :: q₁ ++ [x]) ++
        (pathEdges (x :: q₂ ++ [y]) ++ pathEdges (y :: q₃ ++ [a₀]))) := by
    rw [show a₀ :: (p ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃))) ++ [a₀] =
        (a₀ :: p) ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: (q₃ ++ [a₀]))) by simp, pathEdges_append,
      ← List.cons_append, pathEdges_append (a₁ :: q₁), ← List.cons_append,
      pathEdges_append (x :: q₂)]
    rfl
  have hBE : ∀ e, e ∈ pathEdges (a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃)) ++ [a₀]) ↔
      e ∈ pathEdges (a₁ :: q₁ ++ [x]) ∨ e ∈ pathEdges (x :: q₂ ++ [y]) ∨
        e ∈ pathEdges (y :: q₃ ++ [a₀]) := fun e => by
    rw [show a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃)) ++ [a₀] =
        (a₁ :: q₁) ++ x :: (q₂ ++ y :: (q₃ ++ [a₀])) by simp,
      pathEdges_append (a₁ :: q₁), ← List.cons_append, pathEdges_append (x :: q₂),
      List.mem_append, List.mem_append]
    rfl
  have hbd : ∀ e, e ∈ boundary T ↔ e ∈ pathEdges (a₀ :: p ++ [a₁]) ∨
      e ∈ pathEdges (a₁ :: q₁ ++ [x]) ∨ e ∈ pathEdges (x :: q₂ ++ [y]) ∨
        e ∈ pathEdges (y :: q₃ ++ [a₀]) := fun e => by
    rw [← hte, List.mem_toFinset, hall]
    simp only [List.mem_append]
  have hBside : ∀ e, e ∈ pathEdges (a₁ :: q₁ ++ [x]) ∨ e ∈ pathEdges (x :: q₂ ++ [y]) ∨
      e ∈ pathEdges (y :: q₃ ++ [a₀]) → e ∈ boundary B := by
    intro e he
    have heb := (hbd e).2 (.inr he)
    have := boundary_subset_edges heb
    rw [← h.split.union_eq, edges_union, mem_union] at this
    rw [h.split.boundary_right]
    exact mem_union_left _ (mem_inter.2 ⟨this.resolve_left (hqL e ((hBE e).2 he)), heb⟩)
  have hinq : ∀ v, v ∈ q₁ ∨ v ∈ q₂ ∨ v ∈ q₃ → v ∉ vertices c' := by
    intro v hv hvc
    have hvb := hmemb v (by simp; tauto)
    have hnd' := hnd
    simp [List.nodup_cons, List.nodup_append] at hnd'
    rcases hxyset v hvc hvb with rfl | rfl <;> rcases hv with hv | hv | hv <;>
      grind
  have hnotR : ∀ u ∈ vertices c, u ∉ vertices R :=
    fun u hu => Finset.disjoint_left.1 h.disjoint_far hu
  have hM₁ : ∀ e ∈ pathEdges (a₁ :: q₁ ++ [x]), e ∉ edges R := by
    rcases h.split'.symm.path_side a₁ x q₁ (fun e he => hBside e (.inl he))
      (fun v hv => hinq v (.inl hv)) with hh | hh
    · obtain ⟨b, l, hbl⟩ : ∃ b l, q₁ ++ [x] = b :: l := by cases q₁ <;> simp
      exact absurd (edge_subset_vertices (hh {a₁, b} (by simp [hbl, pathEdges])) (by simp))
        (hnotR a₁ ha₁)
    · exact hh
  have hM₃ : ∀ e ∈ pathEdges (y :: q₃ ++ [a₀]), e ∉ edges R := by
    rcases h.split'.symm.path_side y a₀ q₃ (fun e he => hBside e (.inr (.inr he)))
      (fun v hv => hinq v (.inr (.inr hv))) with hh | hh
    · obtain ⟨b, l, hbl⟩ : ∃ b l, q₃.reverse ++ [y] = b :: l := by cases q₃.reverse <;> simp
      have hmem : ({a₀, b} : Finset α) ∈ pathEdges (y :: q₃ ++ [a₀]) := by
        rw [← List.mem_reverse, ← pathEdges_reverse,
          show (y :: q₃ ++ [a₀]).reverse = a₀ :: (q₃.reverse ++ [y]) by simp, hbl]
        simp [pathEdges]
      exact absurd (edge_subset_vertices (hh _ hmem) (by simp)) (hnotR a₀ ha₀)
    · exact hh
  have hR₂ : ∀ e ∈ pathEdges (x :: q₂ ++ [y]), e ∈ edges R := by
    rcases h.split'.symm.path_side x y q₂ (fun e he => hBside e (.inr (.inl he)))
      (fun v hv => hinq v (.inr (.inl hv))) with hh | hh
    · exact hh
    · exfalso
      obtain ⟨f, hf, hxf⟩ := mem_vertices.1 hx
      obtain ⟨e, he, -⟩ := (h.exists_boundary_edge
        (hmemb x (by simp))).2.1 (edge_subset_vertices (h.split'.symm.mem_edges_left hf) hxf)
      obtain ⟨heR, heb⟩ := mem_inter.1 he
      rcases (hbd e).1 heb with h' | h' | h' | h'
      · exact hnotZ e heb (h.split.edges_inter ▸
          mem_inter.2 ⟨hpL e h', edges_mono h.subsets.2.2.1 heR⟩)
      · exact hM₁ e h' heR
      · exact hh e h' heR
      · exact hM₃ e h' heR
  have hnotc' : ∀ e ∈ boundary T, e ∈ edges M → e ∈ edges R → False := fun e he hM hR =>
    (mem_sdiff.1 (h.double.curve'.subset (h.split'.edges_inter ▸ mem_inter.2 ⟨hM, hR⟩))).2 he
  have hMedge : ∀ e, e ∈ pathEdges (a₁ :: q₁ ++ [x]) ∨ e ∈ pathEdges (y :: q₃ ++ [a₀]) →
      e ∈ edges M := by
    intro e he
    have := boundary_subset_edges (hBside e (he.imp id .inr))
    rw [← h.split'.union_eq, edges_union, mem_union] at this
    exact this.resolve_right (he.elim (hM₁ e) (hM₃ e))
  have hnotL : ∀ e ∈ boundary T, ∀ {P : Finset (Finset α)}, P ⊆ B → e ∈ edges P →
      e ∉ edges L := fun e he P hP heP heL =>
    hnotZ e he (h.split.edges_inter ▸ mem_inter.2 ⟨heL, edges_mono hP heP⟩)
  refine ⟨a₀, p, a₁, q₁, x, q₂, y, q₃, hnd, ha₀, ha₁, hx, hy, hmemb, hW, ?_, ?_, ?_, ?_⟩
  · ext e
    rw [List.mem_toFinset, mem_inter]
    refine ⟨fun he => ⟨hpL e he, (hbd e).2 (.inl he)⟩, fun ⟨heL, heb⟩ => ?_⟩
    exact ((hbd e).1 heb).resolve_right fun h' => hqL e ((hBE e).2 h') heL
  · ext e
    rw [List.mem_toFinset, mem_inter]
    refine ⟨fun he => ⟨hR₂ e he, (hbd e).2 (.inr (.inr (.inl he)))⟩, fun ⟨heR, heb⟩ => ?_⟩
    rcases (hbd e).1 heb with h' | h' | h' | h'
    · exact absurd (hpL e h') (hnotL e heb h.subsets.2.2.1 heR)
    · exact absurd heR (hM₁ e h')
    · exact h'
    · exact absurd heR (hM₃ e h')
  · ext e
    rw [mem_union, List.mem_toFinset, List.mem_toFinset, mem_inter]
    refine ⟨fun he => ⟨hMedge e he, (hbd e).2 (.inr (he.imp id .inr))⟩, fun ⟨heM, heb⟩ => ?_⟩
    rcases (hbd e).1 heb with h' | h' | h' | h'
    · exact absurd (hpL e h') (hnotL e heb h.subsets.2.1 heM)
    · exact .inl h'
    · exact (hnotc' e heb heM (hR₂ e h')).elim
    · exact .inr h'
  · rw [show a₀ :: (p ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: q₃))) ++ [a₀] =
        (a₀ :: p) ++ a₁ :: (q₁ ++ x :: (q₂ ++ y :: (q₃ ++ [a₀]))) by simp, pathProd_append,
      ← List.cons_append, pathProd_append ℓ (a₁ :: q₁), ← List.cons_append,
      pathProd_append ℓ (x :: q₂)] at hne
    simp only [mul_assoc] at hne ⊢
    exact hne

/-- The identity behind the two moves: if both new rims were trivial, so was the old one. -/
theorem eq_one_of_moves {p q r s : G}
    (h : p * r = 1 ∧ p * q⁻¹ * r * s⁻¹ = 1 ∨ p * r⁻¹ = 1 ∧ p * s * r * q = 1) :
    p * q * r * s = 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hr : r = p⁻¹ := eq_inv_of_mul_eq_one_right h1
    subst hr
    have hs : s = p * q⁻¹ * p⁻¹ := (mul_inv_eq_one.1 h2).symm
    subst hs
    simp [mul_assoc]
  · have hr : r = p := (mul_inv_eq_one.1 h1).symm
    subst hr
    have hq : r * q = (r * s)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa only [mul_assoc] using h2)
    rw [hq, mul_assoc]
    exact inv_mul_cancel _

namespace IsArcCut

variable (h : IsArcCut σ T c c' L B M R)

include h

/-- A boundary vertex of the disc is the relabelling of a boundary vertex only. -/
theorem mem_boundary_of_swapAt (hF : IsFolded T g σ) {v u : α} (hv : v ∈ vertices (boundary T))
    (huv : v = swapAt σ (c ∪ c') u) : u ∈ vertices (boundary T) := by
  by_cases hu : u ∈ vertices (c ∪ c')
  · rw [swapAt, if_pos hu] at huv
    exact (hF.mem_boundary_iff (vertices_mono h.double.subset_partners hu)).1 (huv ▸ hv)
  · rw [swapAt, if_neg hu] at huv
    exact huv ▸ hv

omit h in
/-- Below, the boundary edges of a part and their relabellings are boundary edges of the disc. -/
theorem exists_boundary_below (hF : IsFolded T g σ) {P Z : Finset (Finset α)} {e : Finset α}
    (he : e ∈ edges P ∩ boundary T ∨
      e ∈ (edges P ∩ boundary T).image (Finset.image (swapAt σ Z))) :
    ∃ f ∈ boundary T, f.image g = e.image g := by
  rcases he with he | he
  · exact ⟨e, (mem_inter.1 he).2, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact ⟨f, (mem_inter.1 hf).2, (IsMove.image_swapAt hF f).symm⟩

/-- Leaving out the middle disc improves when the new rim is non-trivial. -/
theorem improves_short (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) (hcC : c ∪ c' ⊆ C)
    (hl : ∃ l, IsRim (reglue σ (c ∪ c') L R) l ∧ rimProd (fun a b => ℓ (g a) (g b)) l ≠ 1) :
    Improves g σ ℓ T₀ T C := by
  obtain ⟨l, hl, hlne⟩ := hl
  obtain ⟨hdisc, hb⟩ := h.short hF
  refine improves_of_isMove hC hF₀ hF h.isMove_short hcC
    (h.double.curve.nonempty.mono subset_union_left) hdisc (fun e he => ?_)
    (fun v hv hv' => ?_) ⟨l, hl, by rw [rimProd_map]; exact hlne⟩
  · rw [hb, mem_union] at he
    exact he.elim (fun he => exists_boundary_below (Z := c) hF (.inl he))
      fun he => exists_boundary_below hF (.inr he)
  · rw [hb]
    rcases IsMove.exists_of_mem_vertices hv' with hvL | ⟨u, hu, huv⟩
    · obtain ⟨e, he, hve⟩ := (h.exists_boundary_edge hv).1 hvL
      exact mem_vertices.2 ⟨e, mem_union_left _ he, hve⟩
    · obtain ⟨e, he, hue⟩ := (h.exists_boundary_edge (h.mem_boundary_of_swapAt hF hv huv)).2.1 hu
      exact mem_vertices.2 ⟨_, mem_union_right _ (mem_image_of_mem _ he),
        huv ▸ mem_image_of_mem (swapAt σ (c ∪ c')) hue⟩

/-- Turning the middle disc over improves when the new rim is non-trivial. -/
theorem improves_long (hC : IsCrossingSet g σ T₀ T C) (hF₀ : IsFolded T₀ g σ)
    (hF : IsFolded T g σ) (hcC : c ∪ c' ⊆ C)
    (hl : ∃ l, IsRim (reglue σ (c ∪ c') (L ∪ R) M) l ∧
      rimProd (fun a b => ℓ (g a) (g b)) l ≠ 1) :
    Improves g σ ℓ T₀ T C := by
  obtain ⟨l, hl, hlne⟩ := hl
  obtain ⟨hdisc, hb⟩ := h.long hF
  refine improves_of_isMove hC hF₀ hF h.isMove_long hcC
    (h.double.curve.nonempty.mono subset_union_left) hdisc (fun e he => ?_)
    (fun v hv hv' => ?_) ⟨l, hl, by rw [rimProd_map]; exact hlne⟩
  · rw [hb, mem_union, mem_union] at he
    exact he.elim (fun he => he.elim (fun he => exists_boundary_below (Z := c) hF (.inl he))
      fun he => exists_boundary_below (Z := c) hF (.inl he))
      fun he => exists_boundary_below hF (.inr he)
  · rw [hb]
    rcases IsMove.exists_of_mem_vertices hv' with hvLR | ⟨u, hu, huv⟩
    · rw [vertices_union, mem_union] at hvLR
      rcases hvLR with hvL | hvR
      · obtain ⟨e, he, hve⟩ := (h.exists_boundary_edge hv).1 hvL
        exact mem_vertices.2 ⟨e, mem_union_left _ (mem_union_left _ he), hve⟩
      · obtain ⟨e, he, hve⟩ := (h.exists_boundary_edge hv).2.1 hvR
        exact mem_vertices.2 ⟨e, mem_union_left _ (mem_union_right _ he), hve⟩
    · obtain ⟨e, he, hue⟩ := (h.exists_boundary_edge (h.mem_boundary_of_swapAt hF hv huv)).2.2 hu
      exact mem_vertices.2 ⟨_, mem_union_right _ (mem_image_of_mem _ he),
        huv ▸ mem_image_of_mem (swapAt σ (c ∪ c')) hue⟩

end IsArcCut

/-- An arc where sheets cross can be removed. -/
theorem improves_arc (hℓ : ∀ a b, ℓ b a = (ℓ a b)⁻¹) (hC : IsCrossingSet g σ T₀ T C)
    (hF₀ : IsFolded T₀ g σ) (hF : IsFolded T g σ) (hD : IsDoubleCurve σ T c c')
    (hcC : c ∪ c' ⊆ C) (harc : ¬ Disjoint (vertices c) (vertices (boundary T)))
    (hl : ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) : Improves g σ ℓ T₀ T C := by
  obtain ⟨L, B, M, R, h⟩ := hD.exists_isArcCut hF.toIsDisc
    (hD.disjoint_of_arc hF.toIsDisc hF.involutive hF.ne_self harc) harc
  set ℓ' : α → α → G := fun a b => ℓ (g a) (g b) with hℓ'
  obtain ⟨a₀, p, a₁, q₁, x, q₂, y, q₃, hnd, ha₀, ha₁, hx, hy, hmemb, hW, hPL, hPR, hPM, hne⟩ :=
    h.exists_rim_split hF.toIsDisc (ℓ := ℓ') (fun a b => hℓ _ _)
      (hl.imp fun l hl => ⟨hl.1, by rw [← rimProd_map (ℓ := ℓ)]; exact hl.2⟩)
  set r := swapAt σ (c ∪ c') with hr
  have hrW : ∀ v ∈ vertices (c ∪ c'), r v = σ v := fun v hv => if_pos hv
  have hWc : ∀ v ∈ vertices c, v ∈ vertices (c ∪ c') :=
    fun v hv => vertices_mono subset_union_left hv
  have hWc' : ∀ v ∈ vertices c', v ∈ vertices (c ∪ c') :=
    fun v hv => vertices_mono subset_union_right hv
  have hid : ∀ v, v ∈ p ∨ v ∈ q₁ ∨ v ∈ q₂ ∨ v ∈ q₃ → r v = v := by
    intro v hv
    refine if_neg fun hvW => ?_
    have h1 := List.nodup_iff_count_le_one.1 hnd v
    rcases hW v hvW (hmemb v (by simp; tauto)) with rfl | rfl | rfl | rfl <;>
      rcases hv with hv | hv | hv | hv <;>
      · have := List.count_pos_iff.2 hv
        simp [List.count_cons, List.count_append] at h1
        omega
  have hmap : ∀ (a z : α) (q : List α), (∀ v ∈ q, r v = v) →
      (a :: q ++ [z]).map r = r a :: q ++ [r z] := fun a z q hq => by
    simp [List.map_congr_left hq]
  have hprod : ∀ (a z : α) (q : List α), (∀ v ∈ q, r v = v) →
      pathProd ℓ' (r a :: q ++ [r z]) = pathProd ℓ' (a :: q ++ [z]) := fun a z q hq => by
    rw [← hmap a z q hq, pathProd_map]
    congr 1
    funext u v
    simp only [hℓ', hr, IsMove.map_swapAt hF]
  have himg : ∀ (a z : α) (q : List α), (∀ v ∈ q, r v = v) →
      (pathEdges (r a :: q ++ [r z])).toFinset =
        ((pathEdges (a :: q ++ [z])).toFinset).image (Finset.image r) := fun a z q hq => by
    rw [← hmap a z q hq, pathEdges_map]
    ext e
    simp
  have hpair : r x = a₁ ∧ r y = a₀ ∧ r a₁ = x ∧ r a₀ = y ∨
      r x = a₀ ∧ r y = a₁ ∧ r a₁ = y ∧ r a₀ = x := by
    have hσ : ∀ v ∈ vertices c, σ v ∈ vertices c' := fun v hv => by
      rw [← hD.image_eq, vertices_image]
      exact mem_image_of_mem σ hv
    have hend : ∀ v ∈ vertices c, v ∈ vertices (boundary T) → σ v = x ∨ σ v = y := by
      intro v hv hvb
      have hb := (hF.mem_boundary_iff (vertices_mono (subset_union_left.trans
        hD.subset_partners) hv)).2 hvb
      rcases hW _ (hWc' _ (hσ v hv)) hb with h' | h' | h' | h'
      · exact absurd (hσ v hv) (Finset.disjoint_left.1 h.disjoint_curves (h' ▸ ha₀))
      · exact absurd (hσ v hv) (Finset.disjoint_left.1 h.disjoint_curves (h' ▸ ha₁))
      · exact .inl h'
      · exact .inr h'
    have hne' : a₀ ≠ a₁ := by
      simp [List.nodup_cons] at hnd
      tauto
    rw [hrW x (hWc' x hx), hrW y (hWc' y hy), hrW a₀ (hWc a₀ ha₀), hrW a₁ (hWc a₁ ha₁)]
    have hinj := hF.involutive.injective
    rcases hend a₁ ha₁ (hmemb _ (by simp)) with h1 | h1 <;>
      rcases hend a₀ ha₀ (hmemb _ (by simp)) with h0 | h0
    · exact absurd (hinj (h0.trans h1.symm)) hne'
    · exact .inl ⟨by rw [← h1, hF.involutive], by rw [← h0, hF.involutive], h1, h0⟩
    · exact .inr ⟨by rw [← h0, hF.involutive], by rw [← h1, hF.involutive], h1, h0⟩
    · exact absurd (hinj (h0.trans h1.symm)) hne'
  obtain ⟨hdisc₁, hb₁⟩ := h.short hF
  obtain ⟨hdisc₂, hb₂⟩ := h.long hF
  rw [← hPL, ← hPR] at hb₁
  rw [← hPL, ← hPR, ← hPM, image_union, ← himg _ _ _ (fun v hv => hid v (.inr (.inl hv))),
    ← himg _ _ _ (fun v hv => hid v (.inr (.inr (.inr hv))))] at hb₂
  rw [← himg _ _ _ (fun v hv => hid v (.inr (.inr (.inl hv))))] at hb₁
  have short_move := h.improves_short hC hF₀ hF hcC (ℓ := ℓ)
  have long_move := h.improves_long hC hF₀ hF hcC (ℓ := ℓ)
  have hnodup : ∀ l : List α, (∀ v, l.count v ≤ (a₀ :: (p ++ a₁ ::
      (q₁ ++ x :: (q₂ ++ y :: q₃)))).count v) → l.Nodup := fun l hl =>
    List.nodup_iff_count_le_one.2 fun v =>
      (hl v).trans (List.nodup_iff_count_le_one.1 hnd v)
  have hℓr : ∀ l : List α, pathProd ℓ' l.reverse = (pathProd ℓ' l)⁻¹ := fun l =>
    pathProd_reverse ℓ' (fun a b => hℓ _ _) l
  have hp₁ := hprod a₁ x q₁ (fun v hv => hid v (.inr (.inl hv)))
  have hp₂ := hprod x y q₂ (fun v hv => hid v (.inr (.inr (.inl hv))))
  have hp₃ := hprod y a₀ q₃ (fun v hv => hid v (.inr (.inr (.inr hv))))
  by_contra hfail
  refine hne (eq_one_of_moves ?_)
  rcases hpair with ⟨hx', hy', ha₁', ha₀'⟩ | ⟨hx', hy', ha₁', ha₀'⟩
  · rw [hx', hy'] at hb₁ hp₂
    rw [ha₁', hx', hy', ha₀'] at hb₂
    rw [ha₁', hx'] at hp₁
    rw [hy', ha₀'] at hp₃
    refine .inl ⟨?_, ?_⟩ <;> by_contra hne'
    · refine hfail (short_move ⟨a₀ :: (p ++ a₁ :: q₂), hdisc₁.isRim_cons
        (hnodup _ fun v => by
          simp only [List.count_cons, List.count_append]; omega)
        ?_, ?_⟩)
      · rw [hb₁, show a₀ :: (p ++ a₁ :: q₂) ++ [a₀] = (a₀ :: p) ++ a₁ :: (q₂ ++ [a₀]) by simp,
          pathEdges_append, List.toFinset_append]
        rfl
      · rw [rimProd_cons, show a₀ :: (p ++ a₁ :: q₂) ++ [a₀] = (a₀ :: p) ++ a₁ :: (q₂ ++ [a₀]) by
          simp, pathProd_append]
        rw [← List.cons_append, hp₂]
        exact hne'
    · refine hfail (long_move ⟨a₀ :: (p ++ a₁ :: (q₁.reverse ++ x :: (q₂ ++ y :: q₃.reverse))),
        hdisc₂.isRim_cons (hnodup _ fun v => by
          simp only [List.count_cons, List.count_append, List.count_reverse]; omega) ?_, ?_⟩)
      · rw [hb₂, show a₀ :: (p ++ a₁ :: (q₁.reverse ++ x :: (q₂ ++ y :: q₃.reverse))) ++ [a₀] =
          (a₀ :: p) ++ a₁ :: (q₁.reverse ++ x :: (q₂ ++ y :: (q₃.reverse ++ [a₀]))) by simp,
          pathEdges_append, ← List.cons_append, pathEdges_append (a₁ :: q₁.reverse),
          ← List.cons_append, pathEdges_append (x :: q₂),
          show a₁ :: q₁.reverse ++ [x] = (x :: q₁ ++ [a₁]).reverse by simp,
          show y :: (q₃.reverse ++ [a₀]) = (a₀ :: q₃ ++ [y]).reverse by simp]
        simp only [List.toFinset_append, pathEdges_reverse, List.toFinset_reverse]
        ext e
        simp only [mem_union]
        tauto
      · rw [rimProd_cons,
          show a₀ :: (p ++ a₁ :: (q₁.reverse ++ x :: (q₂ ++ y :: q₃.reverse))) ++ [a₀] =
          (a₀ :: p) ++ a₁ :: (q₁.reverse ++ x :: (q₂ ++ y :: (q₃.reverse ++ [a₀]))) by simp,
          pathProd_append, ← List.cons_append, pathProd_append ℓ' (a₁ :: q₁.reverse),
          ← List.cons_append, pathProd_append ℓ' (x :: q₂),
          show a₁ :: q₁.reverse ++ [x] = (x :: q₁ ++ [a₁]).reverse by simp,
          show y :: (q₃.reverse ++ [a₀]) = (a₀ :: q₃ ++ [y]).reverse by simp,
          hℓr, hℓr, hp₁, hp₃, ← mul_assoc, ← mul_assoc]
        exact hne'
  · rw [hx', hy'] at hb₁ hp₂
    rw [ha₁', hx', hy', ha₀'] at hb₂
    rw [ha₁', hx'] at hp₁
    rw [hy', ha₀'] at hp₃
    refine .inr ⟨?_, ?_⟩ <;> by_contra hne'
    · refine hfail (short_move ⟨a₀ :: (p ++ a₁ :: q₂.reverse), hdisc₁.isRim_cons
        (hnodup _ fun v => by
          simp only [List.count_cons, List.count_append, List.count_reverse]; omega)
        ?_, ?_⟩)
      · rw [hb₁, show a₀ :: (p ++ a₁ :: q₂.reverse) ++ [a₀] =
          (a₀ :: p) ++ a₁ :: (q₂.reverse ++ [a₀]) by simp,
          pathEdges_append,
          show a₁ :: (q₂.reverse ++ [a₀]) = (a₀ :: q₂ ++ [a₁]).reverse by simp,
          pathEdges_reverse, List.toFinset_append, List.toFinset_reverse]
      · rw [rimProd_cons, show a₀ :: (p ++ a₁ :: q₂.reverse) ++ [a₀] =
          (a₀ :: p) ++ a₁ :: (q₂.reverse ++ [a₀]) by simp, pathProd_append,
          show a₁ :: (q₂.reverse ++ [a₀]) = (a₀ :: q₂ ++ [a₁]).reverse by simp, hℓr, hp₂]
        exact hne'
    · refine hfail (long_move ⟨a₀ :: (p ++ a₁ :: (q₃ ++ x :: (q₂ ++ y :: q₁))),
        hdisc₂.isRim_cons (hnodup _ fun v => by
          simp only [List.count_cons, List.count_append]; omega) ?_, ?_⟩)
      · rw [hb₂, show a₀ :: (p ++ a₁ :: (q₃ ++ x :: (q₂ ++ y :: q₁))) ++ [a₀] =
          (a₀ :: p) ++ a₁ :: (q₃ ++ x :: (q₂ ++ y :: (q₁ ++ [a₀]))) by simp,
          pathEdges_append, ← List.cons_append, pathEdges_append (a₁ :: q₃),
          ← List.cons_append, pathEdges_append (x :: q₂)]
        simp only [List.toFinset_append, List.cons_append]
        ext e
        simp only [mem_union]
        tauto
      · rw [rimProd_cons, show a₀ :: (p ++ a₁ :: (q₃ ++ x :: (q₂ ++ y :: q₁))) ++ [a₀] =
          (a₀ :: p) ++ a₁ :: (q₃ ++ x :: (q₂ ++ y :: (q₁ ++ [a₀]))) by simp,
          pathProd_append, ← List.cons_append, pathProd_append ℓ' (a₁ :: q₃),
          ← List.cons_append, pathProd_append ℓ' (x :: q₂), ← List.cons_append, hp₁, hp₃,
          ← mul_assoc, ← mul_assoc]
        exact hne'

/-- A folded disc with non-trivial rim product yields a folded disc of its triangles, with rim
below its own, again non-trivial, along whose double curves the sheets nowhere cross as in it. -/
theorem IsFolded.exists_uncrossed (hF₀ : IsFolded T₀ g σ) (hℓ : ∀ a b, ℓ b a = (ℓ a b)⁻¹)
    (hl : ∃ l, IsRim T₀ l ∧ rimProd ℓ (l.map g) ≠ 1) :
    ∃ T, IsFolded T g σ ∧ T.image (Finset.image g) ⊆ T₀.image (Finset.image g) ∧
      vertices T ⊆ vertices T₀ ∧
      (∀ e ∈ boundary T, ∃ f ∈ boundary T₀, f.image g = e.image g) ∧
      (∀ e ∈ partners σ T, ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → e ⊆ t → s ≠ t →
        ¬ Crosses g T₀ (e.image g) (s.image g) (t.image g)) ∧
      ∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1 := by
  classical
  suffices key : ∀ (n : ℕ) (T C : Finset (Finset α)), C.card ≤ n → IsFolded T g σ →
      IsCrossingSet g σ T₀ T C →
      (∃ l, IsRim T l ∧ rimProd ℓ (l.map g) ≠ 1) →
      ∃ T', IsFolded T' g σ ∧ T'.image (Finset.image g) ⊆ T.image (Finset.image g) ∧
        vertices T' ⊆ vertices T ∧
        (∀ e ∈ boundary T', ∃ f ∈ boundary T, f.image g = e.image g) ∧
        (∀ e ∈ partners σ T', ∀ s ∈ T', ∀ t ∈ T', e ⊆ s → e ⊆ t → s ≠ t →
          ¬ Crosses g T₀ (e.image g) (s.image g) (t.image g)) ∧
        ∃ l, IsRim T' l ∧ rimProd ℓ (l.map g) ≠ 1 by
    refine key _ T₀ (partners σ T₀) le_rfl hF₀ ?_ hl
    refine ⟨subset_rfl, fun e he => hF₀.image_mem_partners he, fun e _ f hf _ => hf,
      fun e he s hs t ht hes het hst => iff_of_true ?_ he⟩
    exact ⟨e, (mem_filter.1 he).1, s, hs, t, ht, hst, hes, het, rfl, rfl, rfl⟩
  intro n
  induction n with
  | zero =>
    intro T C hn hF hC hl
    refine ⟨T, hF, subset_rfl, subset_rfl, fun e he => ⟨e, he, rfl⟩,
      fun e he s hs t ht hes het hst hx => ?_,
      hl⟩
    have := (hC.crosses_iff e he s hs t ht hes het hst).1 hx
    rw [card_eq_zero.1 (show C.card = 0 by omega)] at this
    exact absurd this (notMem_empty _)
  | succ n ih =>
    intro T C hn hF hC hl
    rcases C.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ih T ∅ (by simp) hF hC hl
    obtain ⟨c, c', hD, hcC, -⟩ := hC.exists_isDoubleCurve hF he
    obtain ⟨T₁, C₁, hF₁, hC₁, hlt, himg, hv, hbd, hl₁⟩ : Improves g σ ℓ T₀ T C := by
      by_cases hdis : Disjoint (vertices c) (vertices (boundary T))
      · exact improves_circle hC hF₀ hF hD hcC hdis hl
      · exact improves_arc hℓ hC hF₀ hF hD hcC hdis hl
    obtain ⟨T', hF', himg', hv', hbd', hX, hl'⟩ := ih T₁ C₁ (by omega) hF₁ hC₁ hl₁
    refine ⟨T', hF', himg'.trans himg, hv'.trans hv, fun e he => ?_, hX, hl'⟩
    obtain ⟨f, hf, hfe⟩ := hbd' e he
    obtain ⟨f', hf', hfe'⟩ := hbd f hf
    exact ⟨f', hf', hfe'.trans hfe⟩

end Canon.TriangleSurface

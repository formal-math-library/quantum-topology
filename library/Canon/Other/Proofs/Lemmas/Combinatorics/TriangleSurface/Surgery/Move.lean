import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Fold

/-!
# One move on a folded disc

Two disjoint parts of a folded disc are put together again, the second relabelled by the
involution at the vertices of a pair of double curves. The result is folded when it is a disc,
its sheets no longer cross along those curves, and they cross elsewhere as before.
-/

namespace Canon.TriangleSurface

open Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {g : α → γ} {σ : α → α}
  {T₀ T Z₀ P₀ P₁ : Finset (Finset α)}

/-- The double curves along which the sheets of a folded disc cross as in `T₀`. -/
structure IsCrossingSet (g : α → γ) (σ : α → α) (T₀ T C : Finset (Finset α)) : Prop where
  subset : C ⊆ partners σ T
  image_mem : ∀ e ∈ C, e.image σ ∈ C
  closed : ∀ e ∈ C, ∀ f ∈ partners σ T, (e ∩ f).Nonempty → f ∈ C
  crosses_iff : ∀ e ∈ partners σ T, ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → e ⊆ t → s ≠ t →
    (Crosses g T₀ (e.image g) (s.image g) (t.image g) ↔ e ∈ C)

/-- The involution at the vertices of the given edges, the identity elsewhere. -/
def swapAt (σ : α → α) (Z : Finset (Finset α)) (v : α) : α :=
  if v ∈ vertices Z then σ v else v

/-- The two parts put together, the second relabelled. -/
def reglue (σ : α → α) (Z P₀ P₁ : Finset (Finset α)) : Finset (Finset α) :=
  P₀ ∪ P₁.image (Finset.image (swapAt σ Z))

/-- What a move asks of its curves `Z₀` and its two parts. -/
structure IsMove (σ : α → α) (T Z₀ P₀ P₁ : Finset (Finset α)) : Prop where
  subset_partners : Z₀ ⊆ partners σ T
  image_mem : ∀ e ∈ Z₀, e.image σ ∈ Z₀
  closed : ∀ e ∈ Z₀, ∀ f ∈ partners σ T, (e ∩ f).Nonempty → f ∈ Z₀
  left_subset : P₀ ⊆ T
  right_subset : P₁ ⊆ T
  disjoint : Disjoint P₀ P₁
  vertices_inter : vertices P₀ ∩ vertices P₁ ⊆ vertices Z₀
  edges_inter : edges P₀ ∩ edges P₁ ⊆ Z₀
  vertices_out : ∀ v ∈ vertices P₀ ∪ vertices P₁, v ∉ vertices Z₀ →
    ∀ t ∈ T, v ∈ t → t ∈ P₀ ∪ P₁
  degree_left : ∀ e ∈ Z₀, degree P₀ e ≤ 1
  degree_right : ∀ e ∈ Z₀, degree P₁ e ≤ 1
  full_left : ∀ e ∈ Z₀, ∀ v ∈ e, v ∈ vertices P₀ → e ∈ edges P₀
  full_right : ∀ e ∈ Z₀, ∀ v ∈ e, v ∈ vertices P₁ → e ∈ edges P₁

/-- The partners of edges are partners. -/
theorem IsFolded.image_mem_partners (hF : IsFolded T g σ) {e : Finset α}
    (he : e ∈ partners σ T) : e.image σ ∈ partners σ T := by
  obtain ⟨he, hσ, hne⟩ := mem_filter.1 he
  have hid : (e.image σ).image σ = e := by
    rw [image_image, hF.involutive.comp_self, image_id]
  exact mem_filter.2 ⟨hσ, hid.symm ▸ he, hid.symm ▸ hne.symm⟩

/-- A double vertex and its partner lie on the boundary together. -/
theorem IsFolded.mem_boundary_iff (hF : IsFolded T g σ) {v : α}
    (hv : v ∈ vertices (partners σ T)) :
    σ v ∈ vertices (boundary T) ↔ v ∈ vertices (boundary T) := by
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  have hv' : σ v ∈ vertices (partners σ T) :=
    mem_vertices.2 ⟨_, hF.image_mem_partners he, mem_image_of_mem σ hve⟩
  have hle : ∀ w, ((partners σ T).filter (w ∈ ·)).card ≤
      ((partners σ T).filter (σ w ∈ ·)).card := by
    intro w
    refine card_le_card_of_injOn (Finset.image σ) (fun f hf => ?_) ?_
    · rw [mem_coe, mem_filter] at hf ⊢
      exact ⟨hF.image_mem_partners hf.1, mem_image_of_mem σ hf.2⟩
    · exact (Finset.image_injective hF.involutive.injective).injOn
  have h1 := hle v
  have h2 := hle (σ v)
  rw [hF.involutive v] at h2
  rw [hF.card_at v hv, hF.card_at (σ v) hv'] at h1 h2
  split_ifs at h1 h2 with ha hb <;> simp_all

namespace IsMove

variable (hF : IsFolded T g σ) (hM : IsMove σ T Z₀ P₀ P₁)

include hF hM

omit [DecidableEq γ] hF in
/-- The vertices of the curves are exchanged by the involution. -/
theorem apply_mem_vertices {v : α} (hv : v ∈ vertices Z₀) : σ v ∈ vertices Z₀ := by
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  exact mem_vertices.2 ⟨_, hM.image_mem e he, mem_image_of_mem σ hve⟩

/-- The relabelling is an involution. -/
theorem swapAt_swapAt (v : α) : swapAt σ Z₀ (swapAt σ Z₀ v) = v := by
  by_cases hv : v ∈ vertices Z₀
  · rw [swapAt, swapAt, if_pos hv, if_pos (hM.apply_mem_vertices hv), hF.involutive]
  · simp [swapAt, hv]

/-- The relabelling is injective. -/
theorem swapAt_injective : Function.Injective (swapAt σ Z₀) :=
  Function.Involutive.injective (hM.swapAt_swapAt hF)

omit hM in
/-- The relabelling keeps the images. -/
theorem map_swapAt (v : α) : g (swapAt σ Z₀ v) = g v := by
  unfold swapAt
  split_ifs
  · exact hF.map_eq v
  · rfl

omit hM in
/-- The relabelling keeps the images of sets. -/
theorem image_swapAt (s : Finset α) : (s.image (swapAt σ Z₀)).image g = s.image g := by
  rw [image_image]
  exact image_congr fun v _ => map_swapAt hF v

omit hF hM in
/-- On an edge of the curves the relabelling is the involution. -/
theorem image_swapAt_of_mem {e : Finset α} (he : e ∈ Z₀) :
    e.image (swapAt σ Z₀) = e.image σ :=
  image_congr fun v hv => by rw [swapAt, if_pos (mem_vertices.2 ⟨e, he, hv⟩)]

omit hF hM in
/-- Away from the curves the relabelling changes nothing. -/
theorem image_swapAt_of_disjoint {e : Finset α} (he : ∀ v ∈ e, v ∉ vertices Z₀) :
    e.image (swapAt σ Z₀) = e := by
  conv_rhs => rw [← image_id (s := e)]
  exact image_congr fun v hv => by simp [swapAt, he v hv]

omit hF in
/-- A paired edge at the curves is one of their edges. -/
theorem mem_or_disjoint {e : Finset α} (he : e ∈ partners σ T) :
    e ∈ Z₀ ∨ ∀ v ∈ e, v ∉ vertices Z₀ := by
  by_contra h
  push Not at h
  obtain ⟨h0, v, hve, hv⟩ := h
  obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv
  exact h0 (hM.closed f hf e he ⟨v, mem_inter.2 ⟨hvf, hve⟩⟩)

/-- The triangles of the result are triangles of the parts, the second part relabelled. -/
theorem exists_of_mem {t : Finset α} (ht : t ∈ reglue σ Z₀ P₀ P₁) :
    ∃ s, (s ∈ P₀ ∧ t = s ∨ s ∈ P₁ ∧ t = s.image (swapAt σ Z₀)) ∧ s ∈ T ∧
      t.image g = s.image g := by
  rcases mem_union.1 ht with h | h
  · exact ⟨t, .inl ⟨h, rfl⟩, hM.left_subset h, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 h
    exact ⟨s, .inr ⟨hs, rfl⟩, hM.right_subset hs, image_swapAt hF s⟩

omit [DecidableEq γ] hF hM in
/-- The vertices of the result. -/
theorem exists_of_mem_vertices {v : α} (hv : v ∈ vertices (reglue σ Z₀ P₀ P₁)) :
    v ∈ vertices P₀ ∨ ∃ u ∈ vertices P₁, v = swapAt σ Z₀ u := by
  rw [reglue, vertices_union, vertices_image, mem_union, mem_image] at hv
  exact hv.imp id fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩

omit [DecidableEq γ] hF in
/-- The result has no new vertices. -/
theorem vertices_reglue_subset : vertices (reglue σ Z₀ P₀ P₁) ⊆ vertices T := by
  intro v hv
  rcases exists_of_mem_vertices hv with h | ⟨u, hu, rfl⟩
  · exact vertices_mono hM.left_subset h
  · unfold swapAt
    split_ifs with h
    · obtain ⟨e, he, hue⟩ := mem_vertices.1 h
      exact edge_subset_vertices (mem_filter.1 (hM.subset_partners (hM.image_mem e he))).1
        (mem_image_of_mem σ hue)
    · exact vertices_mono hM.right_subset hu

/-- The edges of the result come from edges of the parts. -/
theorem exists_of_mem_edges {e : Finset α} (he : e ∈ edges (reglue σ Z₀ P₀ P₁)) :
    ∃ f ∈ edges T, e.image g = f.image g ∧
      (f ∈ edges P₀ ∧ e = f ∨ f ∈ edges P₁ ∧ e = f.image (swapAt σ Z₀)) := by
  rw [reglue, edges_union, edges_image (hM.swapAt_injective hF).injOn, mem_union, mem_image] at he
  rcases he with h | ⟨f, hf, rfl⟩
  · exact ⟨e, edges_mono hM.left_subset h, rfl, .inl ⟨h, rfl⟩⟩
  · exact ⟨f, edges_mono hM.right_subset hf, image_swapAt hF f, .inr ⟨hf, rfl⟩⟩

omit [DecidableEq γ] hF in
/-- A paired edge or an interface keeps its place or changes to its partner. -/
theorem image_swapAt_mem {e : Finset α} (he : e ∈ partners σ T ∨ e ∈ Z₀) :
    e.image (swapAt σ Z₀) = e ∨ e.image (swapAt σ Z₀) = e.image σ := by
  rcases he with he | he
  · rcases hM.mem_or_disjoint he with h | h
    · exact .inr (image_swapAt_of_mem h)
    · exact .inl (image_swapAt_of_disjoint h)
  · exact .inr (image_swapAt_of_mem he)

/-- Two edges of the result over one edge are equal or paired in the old disc. -/
theorem eq_or_mem_partners {e f : Finset α} (he : e ∈ edges (reglue σ Z₀ P₀ P₁))
    (hf : f ∈ edges (reglue σ Z₀ P₀ P₁)) (h : e.image g = f.image g) :
    f = e ∨ e ∈ partners σ T ∧ f = e.image σ := by
  obtain ⟨a, haT, hag, ha⟩ := hM.exists_of_mem_edges hF he
  obtain ⟨b, hbT, hbg, hb⟩ := hM.exists_of_mem_edges hF hf
  have hσσ : ∀ s : Finset α, (s.image σ).image σ = s := fun s => by
    rw [image_image, hF.involutive.comp_self, image_id]
  have hpair : ∀ {a : Finset α}, a ∈ partners σ T → ∀ ρ : Finset α,
      ρ = a ∨ ρ = a.image (swapAt σ Z₀) → ρ ∈ partners σ T ∧ (ρ = a ∨ ρ = a.image σ) := by
    intro a ha ρ hρ
    have h' : ρ = a ∨ ρ = a.image σ := by
      rcases hρ with h | h
      · exact .inl h
      · exact (hM.image_swapAt_mem (.inl ha)).imp h.trans h.trans
    refine ⟨?_, h'⟩
    rcases h' with rfl | rfl
    · exact ha
    · exact hF.image_mem_partners ha
  by_cases hab : b = a
  · subst hab
    rcases ha with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;> rcases hb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
    · exact .inl rfl
    · have hZ := hM.edges_inter (mem_inter.2 ⟨ha, hb⟩)
      exact .inr ⟨hM.subset_partners hZ, image_swapAt_of_mem hZ⟩
    · have hZ := hM.edges_inter (mem_inter.2 ⟨hb, ha⟩)
      rw [image_swapAt_of_mem hZ]
      exact .inr ⟨hF.image_mem_partners (hM.subset_partners hZ), (hσσ _).symm⟩
    · exact .inl rfl
  · have hb' : b = a.image σ :=
      (hF.edge_eq a haT b hbT (hag.symm.trans (h.trans hbg))).resolve_left hab
    have hap : a ∈ partners σ T := mem_filter.2 ⟨haT, hb' ▸ hbT, hb' ▸ hab⟩
    obtain ⟨hep, he'⟩ := hpair hap e (ha.imp And.right And.right)
    obtain ⟨-, hf'⟩ := hpair (hb' ▸ hF.image_mem_partners hap) f (hb.imp And.right And.right)
    rw [hb', hσσ] at hf'
    rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
    · exact .inr ⟨hep, rfl⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨hep, (hσσ _).symm⟩

/-- At a vertex of the result the paired edges of the old disc are edges of the result. -/
theorem mem_edges_reglue {v : α} (hv : v ∈ vertices (reglue σ Z₀ P₀ P₁)) {e : Finset α}
    (he : e ∈ partners σ T) (hve : v ∈ e) : e ∈ edges (reglue σ Z₀ P₀ P₁) := by
  rw [reglue, edges_union, edges_image (hM.swapAt_injective hF).injOn, mem_union, mem_image]
  rcases hM.mem_or_disjoint he with hZ | hZ
  · rcases exists_of_mem_vertices hv with h | ⟨u, hu, huv⟩
    · exact .inl (hM.full_left e hZ v hve h)
    · have huW : u ∈ vertices Z₀ := by
        by_contra h
        rw [swapAt, if_neg h] at huv
        exact h (huv ▸ mem_vertices.2 ⟨e, hZ, hve⟩)
      have hue : u ∈ e.image σ := by
        rw [swapAt, if_pos huW] at huv
        exact mem_image.2 ⟨v, hve, by rw [huv, hF.involutive]⟩
      refine .inr ⟨e.image σ, hM.full_right _ (hM.image_mem e hZ) u hue hu, ?_⟩
      rw [image_swapAt_of_mem (hM.image_mem e hZ), image_image, hF.involutive.comp_self,
        image_id]
  · have hvK : v ∈ vertices P₀ ∪ vertices P₁ := by
      rcases exists_of_mem_vertices hv with h | ⟨u, hu, huv⟩
      · exact mem_union_left _ h
      · by_cases h : u ∈ vertices Z₀
        · exact absurd (huv.symm ▸ (show swapAt σ Z₀ u ∈ vertices Z₀ by
            rw [swapAt, if_pos h]; exact hM.apply_mem_vertices h)) (hZ v hve)
        · rw [swapAt, if_neg h] at huv
          exact mem_union_right _ (huv ▸ hu)
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (mem_filter.1 he).1
    rcases mem_union.1 (hM.vertices_out v hvK (hZ v hve) t ht (het hve)) with h | h
    · exact .inl (mem_edges.2 ⟨hc, t, h, het⟩)
    · exact .inr ⟨e, mem_edges.2 ⟨hc, t, h, het⟩, image_swapAt_of_disjoint hZ⟩

/-- The paired edges of the result are paired in the old disc. -/
theorem partners_reglue_subset : partners σ (reglue σ Z₀ P₀ P₁) ⊆ partners σ T := by
  intro e he
  obtain ⟨he, hσe, hne⟩ := mem_filter.1 he
  refine ((hM.eq_or_mem_partners hF he hσe ?_).resolve_left hne).1
  rw [image_image]
  exact image_congr fun v _ => (hF.map_eq v).symm

omit hF hM in
/-- Two triangles on one side of a curve at an edge of it are equal. -/
theorem eq_of_subset {P : Finset (Finset α)} {e a b : Finset α} (hd : degree P e ≤ 1)
    (ha : a ∈ P) (hea : e ⊆ a) (hb : b ∈ P) (heb : e ⊆ b) : a = b :=
  card_le_one.1 hd a (mem_filter.2 ⟨ha, hea⟩) b (mem_filter.2 ⟨hb, heb⟩)

omit hM in
/-- Sheets glued from the two preimages of a crossing do not cross. -/
theorem not_crosses {C : Finset (Finset α)} (hC : IsCrossingSet g σ T₀ T C)
    (hF₀ : IsFolded T₀ g σ) {e s t : Finset α} (heC : e ∈ C) (hs : s ∈ T) (hes : e ⊆ s)
    (ht : t ∈ T) (het : e.image σ ⊆ t) :
    ¬ Crosses g T₀ (e.image g) (s.image g) (t.image g) := by
  rintro ⟨f, hf, a, ha, b, hb, hab, hfa, hfb, hfg, hag, hbg⟩
  have hep := hC.subset heC
  obtain ⟨s', hs', hne⟩ := exists_mem_ne (s := T.filter (e ⊆ ·))
    (show 1 < degree T e by
      rw [degree_eq_two hF.degree_le (mem_sdiff.2 ⟨(mem_filter.1 hep).1,
        hF.partners_interior e hep⟩)]
      omega) s
  obtain ⟨hs', hes'⟩ := mem_filter.1 hs'
  obtain ⟨f₁, hf₁, a₁, ha₁, b₁, hb₁, hab₁, hfa₁, hfb₁, hfg₁, hag₁, hbg₁⟩ :=
    (hC.crosses_iff e hep s hs s' hs' hes hes' hne.symm).2 heC
  obtain rfl : a₁ = a := hF₀.injOn_image ha₁ ha (hag₁.trans hag.symm)
  obtain rfl : f₁ = f := by
    have hsub : ∀ f f' : Finset α, f ⊆ a₁ → f' ⊆ a₁ → f.image g = f'.image g → f ⊆ f' := by
      intro f f' hfa hfa' h x hx
      obtain ⟨y, hy, hyx⟩ := mem_image.1 (h ▸ mem_image_of_mem g hx)
      exact hF₀.injOn_triangle a₁ ha₁ (hfa' hy) (hfa hx) hyx ▸ hy
    exact subset_antisymm (hsub _ _ hfa₁ hfa (hfg₁.trans hfg.symm))
      (hsub _ _ hfa hfa₁ (hfg.trans hfg₁.symm))
  have hb' : b₁ = b := (eq_or_eq_of_subset hF₀.degree_le ha hb hb₁ hfa hfb hfb₁ hab
    (mem_edges.1 hf).1).resolve_left fun h => hab₁ h.symm
  subst hb'
  obtain rfl : s' = t := hF.injOn_image hs' ht (hbg₁.symm.trans hbg)
  obtain ⟨v, hv⟩ := card_pos.1
    (show 0 < e.card by rw [(mem_edges.1 (mem_filter.1 hep).1).1]; norm_num)
  exact hF.ne_self v (mem_vertices.2 ⟨e, hep, hv⟩)
    (hF.injOn_triangle s' hs' (het (mem_image_of_mem σ hv)) (hes' hv) (hF.map_eq v))

/-- The result of a move is folded and has fewer crossings. -/
theorem isFolded_reglue {C : Finset (Finset α)} (hC : IsCrossingSet g σ T₀ T C)
    (hF₀ : IsFolded T₀ g σ) (hZC : Z₀ ⊆ C) (hdisc : IsDisc (reglue σ Z₀ P₀ P₁))
    (hbd : ∀ e ∈ boundary (reglue σ Z₀ P₀ P₁), ∃ f ∈ boundary T, f.image g = e.image g)
    (hbdv : ∀ v ∈ vertices (boundary T), v ∈ vertices (reglue σ Z₀ P₀ P₁) →
      v ∈ vertices (boundary (reglue σ Z₀ P₀ P₁))) :
    IsFolded (reglue σ Z₀ P₀ P₁) g σ ∧
      IsCrossingSet g σ T₀ (reglue σ Z₀ P₀ P₁)
        ((C \ Z₀) ∩ partners σ (reglue σ Z₀ P₀ P₁)) ∧
      (reglue σ Z₀ P₀ P₁).image (Finset.image g) ⊆ T.image (Finset.image g) := by
  set T' := reglue σ Z₀ P₀ P₁ with hT'
  have hpsub := hM.partners_reglue_subset hF
  have hF' : IsFolded T' g σ := by
    refine ⟨hdisc, hF.involutive, hF.map_eq, fun t ht => ?_, ?_, fun v hv w hw => ?_,
      fun e he f hf h => ?_, fun e he hb => ?_, fun v hv => ?_, fun v hv => ?_,
      fun v hv hσv hne => ?_⟩
    · obtain ⟨s, h, hsT, -⟩ := hM.exists_of_mem hF ht
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hF.injOn_triangle _ hsT
      · intro x hx y hy hxy
        rw [mem_coe, mem_image] at hx hy
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        rw [map_swapAt hF, map_swapAt hF] at hxy
        rw [hF.injOn_triangle s hsT hx hy hxy]
    · intro t ht t₁ ht₁ h
      obtain ⟨s, hs, hsT, hsg⟩ := hM.exists_of_mem hF ht
      obtain ⟨s₁, hs₁, hsT₁, hsg₁⟩ := hM.exists_of_mem hF ht₁
      obtain rfl : s = s₁ := hF.injOn_image hsT hsT₁ (hsg.symm.trans (h.trans hsg₁))
      rcases hs with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> rcases hs₁ with ⟨hs₁, rfl⟩ | ⟨hs₁, rfl⟩
      · rfl
      · exact absurd hs₁ (disjoint_left.1 hM.disjoint hs)
      · exact absurd hs (disjoint_left.1 hM.disjoint hs₁)
      · rfl
    · exact hF.vertex_eq v (hM.vertices_reglue_subset hv) w
        (hM.vertices_reglue_subset hw)
    · exact (hM.eq_or_mem_partners hF he hf h).imp id And.right
    · obtain ⟨f, hf, hfg⟩ := hbd e hb
      have hep := hpsub he
      rcases hF.edge_eq e (mem_filter.1 hep).1 f (boundary_subset_edges hf) hfg.symm with h | h
      · exact hF.partners_interior e hep (h ▸ hf)
      · exact hF.partners_interior _ (hF.image_mem_partners hep) (h ▸ hf)
    · exact hF.ne_self v (vertices_mono hpsub hv)
    · obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
      have hv' : v ∈ vertices T' := edge_subset_vertices (mem_filter.1 he).1 hve
      have hσv' : σ v ∈ vertices T' :=
        edge_subset_vertices (mem_filter.1 he).2.1 (mem_image_of_mem σ hve)
      have hpv : (partners σ T').filter (v ∈ ·) = (partners σ T).filter (v ∈ ·) := by
        ext f
        simp only [mem_filter]
        refine ⟨fun h => ⟨hpsub h.1, h.2⟩, fun h => ⟨mem_filter.2 ⟨hM.mem_edges_reglue hF hv'
          h.1 h.2, hM.mem_edges_reglue hF hσv' (hF.image_mem_partners h.1)
          (mem_image_of_mem σ h.2), (mem_filter.1 h.1).2.2⟩, h.2⟩⟩
      rw [hpv, hF.card_at v (vertices_mono hpsub hv)]
      refine if_congr ⟨fun h => hbdv v h hv', fun h => ?_⟩ rfl rfl
      obtain ⟨b, hb, hvb⟩ := mem_vertices.1 h
      obtain ⟨f, hf, hfg⟩ := hbd b hb
      obtain ⟨w, hw, hwv⟩ := mem_image.1 (hfg.symm ▸ mem_image_of_mem g hvb)
      have hwb : w ∈ vertices (boundary T) := mem_vertices.2 ⟨f, hf, hw⟩
      rcases hF.vertex_eq v (hM.vertices_reglue_subset hv') w
        (vertices_boundary_subset hwb) hwv.symm with h' | h'
      · exact h' ▸ hwb
      · exact (hF.mem_boundary_iff (vertices_mono hpsub hv)).1 (h' ▸ hwb)
    · obtain ⟨e, he, hve⟩ := mem_vertices.1 (hF.mem_partners v
        (hM.vertices_reglue_subset hv) (hM.vertices_reglue_subset hσv) hne)
      exact mem_vertices.2 ⟨e, mem_filter.2 ⟨hM.mem_edges_reglue hF hv he hve,
        hM.mem_edges_reglue hF hσv (hF.image_mem_partners he) (mem_image_of_mem σ hve),
        (mem_filter.1 he).2.2⟩, hve⟩
  refine ⟨hF', ⟨inter_subset_right, fun e he => ?_, fun e he f hf h => ?_, ?_⟩, fun x hx => ?_⟩
  · simp only [mem_inter, mem_sdiff] at he ⊢
    refine ⟨⟨hC.image_mem e he.1.1, fun h => he.1.2 ?_⟩, hF'.image_mem_partners he.2⟩
    have := hM.image_mem _ h
    rwa [image_image, hF.involutive.comp_self, image_id] at this
  · simp only [mem_inter, mem_sdiff] at he ⊢
    refine ⟨⟨hC.closed e he.1.1 f (hpsub hf) h, fun hfZ => he.1.2 ?_⟩, hf⟩
    exact hM.closed f hfZ e (hpsub he.2) (by rwa [inter_comm])
  · intro e he s hs t ht hes het hst
    obtain ⟨a, ha, haT, hag⟩ := hM.exists_of_mem hF hs
    obtain ⟨b, hb, hbT, hbg⟩ := hM.exists_of_mem hF ht
    have hep := hpsub he
    rw [hag, hbg]
    rcases hM.mem_or_disjoint hep with hZ | hZ
    · simp only [mem_inter, mem_sdiff, hZ, not_true, and_false, false_and, iff_false]
      have flip : ∀ a : Finset α, e ⊆ a.image (swapAt σ Z₀) → e.image σ ⊆ a := by
        intro a h
        have := image_subset_image (f := swapAt σ Z₀) h
        rw [image_swapAt_of_mem hZ, image_image] at this
        rwa [show (swapAt σ Z₀ ∘ swapAt σ Z₀) = id from funext (hM.swapAt_swapAt hF),
          image_id] at this
      have hσZ := hM.image_mem e hZ
      rcases ha with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;> rcases hb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
      · exact absurd (eq_of_subset (hM.degree_left e hZ) ha hes hb het) hst
      · exact not_crosses hF hC hF₀ (hZC hZ) haT hes hbT (flip _ het)
      · have h := not_crosses hF hC hF₀ (hC.image_mem e (hZC hZ)) haT (flip _ hes) hbT
          (by rw [image_image, hF.involutive.comp_self, image_id]; exact het)
        rwa [image_image, show g ∘ σ = g from funext hF.map_eq] at h
      · exact absurd (congrArg (Finset.image (swapAt σ Z₀))
          (eq_of_subset (hM.degree_right _ hσZ) ha (flip _ hes) hb (flip _ het))) hst
    · have unflip : ∀ {x y : Finset α}, (x ∈ P₀ ∧ y = x ∨
          x ∈ P₁ ∧ y = x.image (swapAt σ Z₀)) → e ⊆ y → e ⊆ x := by
        rintro x y (⟨-, rfl⟩ | ⟨-, rfl⟩) h
        · exact h
        · have := image_subset_image (f := swapAt σ Z₀) h
          rw [image_swapAt_of_disjoint hZ, image_image] at this
          rwa [show (swapAt σ Z₀ ∘ swapAt σ Z₀) = id from funext (hM.swapAt_swapAt hF),
            image_id] at this
      have hne : a ≠ b := fun h =>
        hst (hF'.injOn_image hs ht (hag.trans (h ▸ hbg.symm)))
      rw [hC.crosses_iff e hep a haT b hbT (unflip ha hes) (unflip hb het) hne]
      simp only [mem_inter, mem_sdiff, he, and_true]
      obtain ⟨v, hv⟩ := card_pos.1
        (show 0 < e.card by rw [(mem_edges.1 (mem_filter.1 hep).1).1]; norm_num)
      exact ⟨fun h => ⟨h, fun hZ' => hZ v hv (mem_vertices.2 ⟨e, hZ', hv⟩)⟩, And.left⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨s, -, hsT, hsg⟩ := hM.exists_of_mem hF ht
    exact mem_image.2 ⟨s, hsT, hsg.symm⟩

/-- Two surfaces reglued form a surface, with known boundary and Euler characteristic. -/
theorem isSurface_reglue (h₀ : IsSurface P₀) (h₁ : IsSurface P₁) :
    let Z := Z₀.filter fun e => e ∈ edges P₀ ∧ e.image σ ∈ edges P₁
    IsSurface (reglue σ Z₀ P₀ P₁) ∧
      edges P₀ ∩ edges (P₁.image (Finset.image (swapAt σ Z₀))) = Z ∧
      boundary (reglue σ Z₀ P₀ P₁) =
        (boundary P₀ ∪ (boundary P₁).image (Finset.image (swapAt σ Z₀))) \ Z ∧
      eulerChar (reglue σ Z₀ P₀ P₁) =
        eulerChar P₀ + eulerChar P₁ - ((vertices Z).card - Z.card) := by
  intro Z
  have hinj := hM.swapAt_injective hF
  have hσσ : ∀ s : Finset α, (s.image σ).image σ = s := fun s => by
    rw [image_image, hF.involutive.comp_self, image_id]
  have hE : edges P₀ ∩ edges (P₁.image (Finset.image (swapAt σ Z₀))) = Z := by
    ext e
    simp only [mem_inter, edges_image hinj.injOn, mem_image, Z, mem_filter]
    constructor
    · rintro ⟨he, f, hf, rfl⟩
      rcases hF.edge_eq _ (edges_mono hM.left_subset he) f (edges_mono hM.right_subset hf)
        (image_swapAt hF f) with h | h
      · have hZ := hM.edges_inter (mem_inter.2 ⟨h.symm ▸ he, hf⟩)
        have := image_swapAt_of_mem (σ := σ) hZ
        exact absurd (this.symm.trans h.symm) (mem_filter.1 (hM.subset_partners hZ)).2.2
      · by_cases hfe : f = f.image (swapAt σ Z₀)
        · have hZ := hM.edges_inter (mem_inter.2 ⟨hfe.symm ▸ he, hf⟩)
          have := image_swapAt_of_mem (σ := σ) hZ
          exact absurd (this.symm.trans hfe.symm) (mem_filter.1 (hM.subset_partners hZ)).2.2
        · set e := f.image (swapAt σ Z₀) with he_def
          have hep : e ∈ partners σ T := mem_filter.2
            ⟨edges_mono hM.left_subset he, h ▸ edges_mono hM.right_subset hf, h ▸ hfe⟩
          rcases hM.mem_or_disjoint (h ▸ hF.image_mem_partners hep) with hZ | hZ
          · refine ⟨?_, he, h ▸ hf⟩
            have := hM.image_mem f hZ
            rwa [h, hσσ] at this
          · exact absurd (he_def.trans (image_swapAt_of_disjoint hZ)).symm hfe
    · rintro ⟨heZ, he, heσ⟩
      exact ⟨he, _, heσ, by rw [image_swapAt_of_mem (hM.image_mem e heZ), hσσ]⟩
  have hV : vertices P₀ ∩ vertices (P₁.image (Finset.image (swapAt σ Z₀))) = vertices Z := by
    ext v
    constructor
    · intro hv
      rw [mem_inter, vertices_image, mem_image] at hv
      obtain ⟨hv, u, hu, huv⟩ := hv
      have huW : u ∈ vertices Z₀ := by
        by_contra h
        rw [swapAt, if_neg h] at huv
        exact h (hM.vertices_inter (mem_inter.2 ⟨huv.symm ▸ hv, hu⟩))
      rw [swapAt, if_pos huW] at huv
      subst huv
      obtain ⟨e, he, hue⟩ := mem_vertices.1 huW
      refine mem_vertices.2 ⟨e.image σ, mem_filter.2 ⟨hM.image_mem e he,
        hM.full_left _ (hM.image_mem e he) _ (mem_image_of_mem σ hue) hv, ?_⟩,
        mem_image_of_mem σ hue⟩
      rw [hσσ]
      exact hM.full_right e he u hue hu
    · intro hv
      obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
      rw [← hE] at he
      exact mem_inter.2 ⟨edge_subset_vertices (mem_inter.1 he).1 hve,
        edge_subset_vertices (mem_inter.1 he).2 hve⟩
  have hdisj : Disjoint P₀ (P₁.image (Finset.image (swapAt σ Z₀))) := by
    refine disjoint_left.2 fun s hs hs' => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs'
    have := hF.injOn_image (hM.left_subset hs) (hM.right_subset ht) (image_swapAt hF t)
    exact disjoint_left.1 hM.disjoint hs (this.symm ▸ ht)
  have hbl : ∀ e ∈ Z, e ∈ boundary P₀ := fun e he => by
    obtain ⟨heZ, he, -⟩ := mem_filter.1 he
    exact mem_boundary.2 ⟨he, le_antisymm (hM.degree_left e heZ) (one_le_degree he)⟩
  have hbr : ∀ e ∈ Z, e ∈ boundary (P₁.image (Finset.image (swapAt σ Z₀))) := fun e he => by
    obtain ⟨heZ, -, he⟩ := mem_filter.1 he
    rw [boundary_image hinj.injOn]
    exact mem_image.2 ⟨_, mem_boundary.2 ⟨he, le_antisymm
      (hM.degree_right _ (hM.image_mem e heZ)) (one_le_degree he)⟩,
      by rw [image_swapAt_of_mem (hM.image_mem e heZ), hσσ]⟩
  obtain ⟨hS, hB⟩ := h₀.union (h₁.image hinj.injOn) hdisj (fun e he => hbl e (hE ▸ he))
    (fun e he => hbr e (hE ▸ he)) (fun v hv => by rw [hE, ← hV]; exact hv)
  rw [hE, boundary_image hinj.injOn] at hB
  refine ⟨hS, hE, hB, ?_⟩
  have := eulerChar_union hdisj
  rw [eulerChar_image hinj.injOn, hV, hE] at this
  exact this

end IsMove

end Canon.TriangleSurface

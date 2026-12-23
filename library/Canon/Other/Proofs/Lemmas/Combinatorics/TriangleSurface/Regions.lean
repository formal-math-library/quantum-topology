import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Regions in a surface, unions and relabellings

A colouring of the triangles of a surface splits it into regions along its cut edges. The regions
are surfaces when few cut edges meet at each vertex. Surfaces glue along common boundary edges,
and may be relabelled along maps injective on their vertices.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T A B : Finset (Finset α)}

/-- Sharing an edge is symmetric. -/
theorem adj_symm {P : Finset α → Prop} {s t : Finset α} (h : Adj T P s t) : Adj T P t s :=
  let ⟨hs, ht, e, he, hP, hes, het⟩ := h
  ⟨ht, hs, e, he, hP, het, hes⟩

/-- Being joined through edges is symmetric. -/
theorem reflTransGen_adj_symm {P : Finset α → Prop} {s t : Finset α}
    (h : Relation.ReflTransGen (Adj T P) s t) : Relation.ReflTransGen (Adj T P) t s := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (adj_symm hbc)

/-- Fewer triangles have fewer edges. -/
theorem edges_mono (h : A ⊆ B) : edges A ⊆ edges B :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- Fewer triangles have fewer vertices. -/
theorem vertices_mono (h : A ⊆ B) : vertices A ⊆ vertices B :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- The edges of a union. -/
theorem edges_union : edges (A ∪ B) = edges A ∪ edges B := union_biUnion

/-- The vertices of a union. -/
theorem vertices_union : vertices (A ∪ B) = vertices A ∪ vertices B := union_biUnion

/-- Adjacency in fewer triangles is adjacency in more. -/
theorem Adj.mono {P : Finset α → Prop} {s t : Finset α} (h : Adj A P s t) (hAB : A ⊆ B) :
    Adj B P s t :=
  let ⟨hs, ht, e, he, hP, hes, het⟩ := h
  ⟨hAB hs, hAB ht, e, edges_mono hAB he, hP, hes, het⟩

/-- Being joined in fewer triangles gives being joined in more. -/
theorem reflTransGen_adj_mono {P : Finset α → Prop} {s t : Finset α}
    (h : Relation.ReflTransGen (Adj A P) s t) (hAB : A ⊆ B) :
    Relation.ReflTransGen (Adj B P) s t :=
  Relation.ReflTransGen.mono (fun _ _ h => h.mono hAB) _ _ h

/-- Membership in the boundary. -/
theorem mem_boundary {e : Finset α} : e ∈ boundary T ↔ e ∈ edges T ∧ degree T e = 1 := mem_filter

/-- The Euler characteristic of a union of two disjoint sets of triangles. -/
theorem eulerChar_union (h : Disjoint A B) :
    eulerChar (A ∪ B) = eulerChar A + eulerChar B -
      ((vertices A ∩ vertices B).card - (edges A ∩ edges B).card) := by
  have h1 := card_union_add_card_inter (vertices A) (vertices B)
  have h2 := card_union_add_card_inter (edges A) (edges B)
  have h3 := card_union_of_disjoint h
  rw [eulerChar, eulerChar, eulerChar, vertices_union, edges_union]
  omega

/-- The degree of an edge in a disjoint union. -/
theorem degree_union (h : Disjoint A B) (e : Finset α) :
    degree (A ∪ B) e = degree A e + degree B e := by
  rw [degree, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rfl

/-- An edge outside a set of triangles has degree zero there. -/
theorem degree_eq_zero {e : Finset α} (he : e.card = 2) (h : e ∉ edges A) : degree A e = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht het => h (mem_edges.2 ⟨he, t, ht, het⟩))

/-- Surfaces meeting only in common boundary edges glue to a surface. -/
theorem IsSurface.union (hA : IsSurface A) (hB : IsSurface B) (hdis : Disjoint A B)
    (hZA : edges A ∩ edges B ⊆ boundary A) (hZB : edges A ∩ edges B ⊆ boundary B)
    (hv : vertices A ∩ vertices B ⊆ vertices (edges A ∩ edges B)) :
    IsSurface (A ∪ B) ∧
      boundary (A ∪ B) = (boundary A ∪ boundary B) \ (edges A ∩ edges B) := by
  have hdeg : ∀ e ∈ edges (A ∪ B), e ∈ edges A ∩ edges B ∧ degree (A ∪ B) e = 2 ∨
      e ∈ edges A ∧ e ∉ edges B ∧ degree (A ∪ B) e = degree A e ∨
      e ∉ edges A ∧ e ∈ edges B ∧ degree (A ∪ B) e = degree B e := by
    intro e he
    rw [degree_union hdis]
    have hc : e.card = 2 := (mem_edges.1 he).1
    rw [edges_union, mem_union] at he
    by_cases ha : e ∈ edges A <;> by_cases hb : e ∈ edges B
    · have h := mem_inter.2 ⟨ha, hb⟩
      exact .inl ⟨h, by rw [(mem_boundary.1 (hZA h)).2, (mem_boundary.1 (hZB h)).2]⟩
    · exact .inr (.inl ⟨ha, hb, by rw [degree_eq_zero hc hb, add_zero]⟩)
    · exact .inr (.inr ⟨ha, hb, by rw [degree_eq_zero hc ha, zero_add]⟩)
    · exact absurd he (by simp [ha, hb])
  refine ⟨⟨fun t ht => (mem_union.1 ht).elim (hA.card_eq t) (hB.card_eq t), fun e he => ?_,
    ?_⟩, ?_⟩
  · rcases hdeg e he with ⟨-, h⟩ | ⟨ha, -, h⟩ | ⟨-, hb, h⟩
    · omega
    · exact h ▸ hA.degree_le e ha
    · exact h ▸ hB.degree_le e hb
  · intro v
    have inA : ∀ s ∈ A, v ∈ s → ∀ t ∈ A, v ∈ t →
        Relation.ReflTransGen (Adj (A ∪ B) (v ∈ ·)) s t := fun s hs hvs t ht hvt =>
      reflTransGen_adj_mono (hA.star_connected v s hs hvs t ht hvt) subset_union_left
    have inB : ∀ s ∈ B, v ∈ s → ∀ t ∈ B, v ∈ t →
        Relation.ReflTransGen (Adj (A ∪ B) (v ∈ ·)) s t := fun s hs hvs t ht hvt =>
      reflTransGen_adj_mono (hB.star_connected v s hs hvs t ht hvt) subset_union_right
    have AB : ∀ s ∈ A, v ∈ s → ∀ t ∈ B, v ∈ t →
        Relation.ReflTransGen (Adj (A ∪ B) (v ∈ ·)) s t := by
      intro s hs hvs t ht hvt
      obtain ⟨e, he, hve⟩ := mem_vertices.1
        (hv (mem_inter.2 ⟨mem_vertices.2 ⟨s, hs, hvs⟩, mem_vertices.2 ⟨t, ht, hvt⟩⟩))
      obtain ⟨s', hs', hes⟩ := (mem_edges.1 (mem_inter.1 he).1).2
      obtain ⟨t', ht', het⟩ := (mem_edges.1 (mem_inter.1 he).2).2
      refine ((inA s hs hvs s' hs' (hes hve)).tail ?_).trans (inB t' ht' (het hve) t ht hvt)
      exact ⟨mem_union_left _ hs', mem_union_right _ ht', e,
        edges_mono subset_union_left (mem_inter.1 he).1, hve, hes, het⟩
    intro s hs hvs t ht hvt
    rcases mem_union.1 hs with hs | hs <;> rcases mem_union.1 ht with ht | ht
    · exact inA s hs hvs t ht hvt
    · exact AB s hs hvs t ht hvt
    · exact reflTransGen_adj_symm (AB t ht hvt s hs hvs)
    · exact inB s hs hvs t ht hvt
  · ext e
    simp only [mem_boundary, mem_sdiff, mem_union]
    constructor
    · rintro ⟨he, h1⟩
      rcases hdeg e he with ⟨-, h⟩ | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
      · omega
      · exact ⟨.inl ⟨ha, h ▸ h1⟩, fun h => hb (mem_inter.1 h).2⟩
      · exact ⟨.inr ⟨hb, h ▸ h1⟩, fun h => ha (mem_inter.1 h).1⟩
    · rintro ⟨he, hn⟩
      have he' : e ∈ edges (A ∪ B) :=
        he.elim (fun h => edges_mono subset_union_left h.1)
          (fun h => edges_mono subset_union_right h.1)
      refine ⟨he', ?_⟩
      rcases hdeg e he' with ⟨hi, -⟩ | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
      · exact absurd hi hn
      · exact h ▸ (he.resolve_right fun h => hb h.1).2
      · exact h ▸ (he.resolve_left fun h => ha h.1).2

/-- Connected sets with a common edge have connected union. -/
theorem IsConnected.union (hA : IsConnected A) (hB : IsConnected B)
    (h : (edges A ∩ edges B).Nonempty) : IsConnected (A ∪ B) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha, hea⟩ := (mem_edges.1 (mem_inter.1 he).1).2
  obtain ⟨b, hb, heb⟩ := (mem_edges.1 (mem_inter.1 he).2).2
  have hab : Adj (A ∪ B) (fun _ => True) a b := ⟨mem_union_left _ ha, mem_union_right _ hb, e,
    edges_mono subset_union_left (mem_inter.1 he).1, trivial, hea, heb⟩
  have toA : ∀ s ∈ A ∪ B, Relation.ReflTransGen (Adj (A ∪ B) fun _ => True) s a := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · exact reflTransGen_adj_mono (hA.2 s hs a ha) subset_union_left
    · exact (reflTransGen_adj_mono (hB.2 s hs b hb) subset_union_right).tail (adj_symm hab)
  exact ⟨hA.1.mono subset_union_left,
    fun s hs t ht => (toA s hs).trans (reflTransGen_adj_symm (toA t ht))⟩

/-- The interior edges whose two triangles get different colours. -/
def cutEdges {ι : Type*} [DecidableEq ι] (T : Finset (Finset α)) (col : Finset α → ι) :
    Finset (Finset α) :=
  (interior T).filter fun e => ∃ s ∈ T, ∃ t ∈ T, e ⊆ s ∧ e ⊆ t ∧ col s ≠ col t

/-- Of three triangles at one edge two are equal. -/
theorem eq_or_eq_of_subset (hd : ∀ e ∈ edges T, degree T e ≤ 2) {e : Finset α} {a b c : Finset α}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hea : e ⊆ a) (heb : e ⊆ b) (hec : e ⊆ c)
    (hab : a ≠ b) (he2 : e.card = 2) : c = a ∨ c = b := by
  have hsub : ({a, b} : Finset (Finset α)) ⊆ T.filter (e ⊆ ·) := by
    simp [insert_subset_iff, ha, hb, hea, heb]
  have heq := eq_of_subset_of_card_le hsub
    ((hd e (mem_edges.2 ⟨he2, a, ha, hea⟩)).trans (card_pair hab).ge)
  have hc' : c ∈ ({a, b} : Finset (Finset α)) := heq.symm ▸ mem_filter.2 ⟨hc, hec⟩
  simpa using hc'

/-- An edge shared by two triangles is interior. -/
theorem mem_interior_of_ne {e a b : Finset α} (ha : a ∈ T) (hb : b ∈ T) (hea : e ⊆ a)
    (heb : e ⊆ b) (hab : a ≠ b) (he2 : e.card = 2) : e ∈ interior T := by
  refine mem_sdiff.2 ⟨mem_edges.2 ⟨he2, a, ha, hea⟩, fun h => ?_⟩
  have h1 := (mem_boundary.1 h).2
  have : ({a, b} : Finset (Finset α)) ⊆ T.filter (e ⊆ ·) := by
    simp [insert_subset_iff, ha, hb, hea, heb]
  have := card_le_card this
  rw [card_pair hab] at this
  rw [degree] at h1
  omega

/-- Where few cut edges and boundary edges meet at a vertex, each colour is connected there. -/
theorem star_region {ι : Type*} [DecidableEq ι] (hT : IsSurface T) (col : Finset α → ι) {v : α}
    (hv : ((boundary T).filter (v ∈ ·)).card + ((cutEdges T col).filter (v ∈ ·)).card ≤ 3)
    {s t : Finset α} (hs : s ∈ T) (hvs : v ∈ s) (ht : t ∈ T) (hvt : v ∈ t)
    (hst : col s = col t) :
    Relation.ReflTransGen (Adj (T.filter fun u => col u = col s) (v ∈ ·)) s t := by
  classical
  set S := T.filter fun u => col u = col s with hS
  by_contra hnot
  let D : Finset (Finset α) := (cutEdges T col ∪ boundary T).filter (v ∈ ·)
  let C : Finset α → Finset (Finset α) := fun s₀ =>
    T.filter fun u => v ∈ u ∧ Relation.ReflTransGen (Adj S (v ∈ ·)) s₀ u
  let supp : Finset α → Finset (Finset α) := fun s₀ =>
    (edges T).filter fun e => v ∈ e ∧ coboundary T (fun u => if u ∈ C s₀ then 1 else 0) e ≠ 0
  have hcard : ∀ s₀ e, coboundary T (fun u => if u ∈ C s₀ then 1 else 0) e =
      ((((T.filter (e ⊆ ·)).filter (· ∈ C s₀)).card : ℕ) : ZMod 2) := fun s₀ e => sum_boole _ _
  have hwit : ∀ s₀, ∀ e ∈ supp s₀, ∃ u ∈ T, e ⊆ u ∧ u ∈ C s₀ := by
    intro s₀ e he
    rw [mem_filter, hcard] at he
    obtain ⟨u, hu⟩ := card_ne_zero.1 fun h => he.2.2 (by rw [h]; rfl)
    simp only [mem_filter] at hu
    exact ⟨u, hu.1.1, hu.1.2, hu.2⟩
  have hCcol : ∀ s₀ ∈ S, ∀ u ∈ C s₀, u ∈ S := by
    intro s₀ hs₀ u hu
    rcases Relation.ReflTransGen.cases_tail (mem_filter.1 hu).2.2 with h | ⟨w, -, h⟩
    · exact h ▸ hs₀
    · exact h.2.1
  have hclosed : ∀ s₀ ∈ S, ∀ a ∈ C s₀, ∀ b ∈ T, col b = col a → ∀ e ∈ edges T, v ∈ e →
      e ⊆ a → e ⊆ b → b ∈ C s₀ := by
    intro s₀ hs₀ a ha b hb hcol e he hve hea heb
    have hb' : b ∈ S :=
      mem_filter.2 ⟨hb, hcol.trans (mem_filter.1 (hCcol s₀ hs₀ a ha)).2⟩
    refine mem_filter.2 ⟨hb, heb hve, (mem_filter.1 ha).2.2.tail ⟨hCcol s₀ hs₀ a ha, hb', e,
      mem_edges.2 ⟨(mem_edges.1 he).1, b, hb', heb⟩, hve, hea, heb⟩⟩
  have hsub : ∀ s₀ ∈ S, supp s₀ ⊆ D := by
    intro s₀ hs₀ e he
    obtain ⟨heE, hve, hne⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨mem_union.2 ?_, hve⟩
    by_contra h
    rw [not_or] at h
    have hint : e ∈ interior T := mem_sdiff.2 ⟨heE, h.2⟩
    obtain ⟨u, hu, heu, huC⟩ := hwit s₀ e he
    have hall : (T.filter (e ⊆ ·)).filter (· ∈ C s₀) = T.filter (e ⊆ ·) := by
      refine filter_eq_self.2 fun w hw => ?_
      rw [mem_filter] at hw
      refine hclosed s₀ hs₀ u huC w hw.1 ?_ e heE hve heu hw.2
      by_contra hc
      exact h.1 (mem_filter.2 ⟨hint, w, hw.1, u, hu, hw.2, heu, hc⟩)
    apply hne
    rw [hcard, hall]
    change ((degree T e : ℕ) : ZMod 2) = 0
    rw [degree_eq_two hT.degree_le hint]; rfl
  have htwo : ∀ s₀ ∈ S, v ∈ s₀ → ∀ t₀ ∈ T, v ∈ t₀ → t₀ ∉ C s₀ → 2 ≤ (supp s₀).card := by
    intro s₀ hs₀ hvs₀ t₀ ht₀ hvt₀ htC
    have hs₀C : s₀ ∈ C s₀ := mem_filter.2 ⟨(mem_filter.1 hs₀).1, hvs₀, .refl⟩
    have hexit : ∃ a ∈ C s₀, ∃ b, Adj T (v ∈ ·) a b ∧ b ∉ C s₀ := by
      by_contra h
      push Not at h
      have hP : ∀ u, Relation.ReflTransGen (Adj T (v ∈ ·)) s₀ u → u ∈ C s₀ := fun u hu => by
        induction hu with
        | refl => exact hs₀C
        | tail _ hadj ih => exact h _ ih _ hadj
      exact htC (hP t₀ (hT.star_connected v s₀ (mem_filter.1 hs₀).1 hvs₀ t₀ ht₀ hvt₀))
    obtain ⟨a, ha, b, ⟨haT, hbT, e, he, hve, hea, heb⟩, hb⟩ := hexit
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hone : (T.filter (e ⊆ ·)).filter (· ∈ C s₀) = {a} := by
      ext w
      simp only [mem_filter, mem_singleton]
      refine ⟨fun hw => ?_, fun hw => hw ▸ ⟨⟨haT, hea⟩, ha⟩⟩
      exact (eq_or_eq_of_subset hT.degree_le haT hbT hw.1.1 hea heb hw.1.2 hab
        (mem_edges.1 he).1).resolve_right fun h => hb (h ▸ hw.2)
    have hne : e ∈ supp s₀ := mem_filter.2 ⟨he, hve, by rw [hcard, hone]; simp⟩
    have hpos : 0 < (supp s₀).card := card_pos.2 ⟨e, hne⟩
    have hz := edgeSum_coboundary hT.card_eq (fun u => if u ∈ C s₀ then 1 else 0) v
    rw [edgeSum, ← sum_filter_ne_zero, filter_filter] at hz
    rw [sum_congr rfl (g := fun _ => (1 : ZMod 2))
      (fun e he => (Fin.eq_one_of_ne_zero _ (mem_filter.1 he).2.2)), sum_const, nsmul_one] at hz
    obtain ⟨k, hk⟩ := ZMod.natCast_eq_zero_iff_even.1 hz
    have : (supp s₀).card = k + k := hk
    omega
  have hsS : s ∈ S := mem_filter.2 ⟨hs, rfl⟩
  have htS : t ∈ S := mem_filter.2 ⟨ht, hst.symm⟩
  have htC : t ∉ C s := fun h => hnot (mem_filter.1 h).2.2
  have hsC : s ∉ C t := fun h => hnot (reflTransGen_adj_symm (mem_filter.1 h).2.2)
  have hdisj : Disjoint (supp s) (supp t) := by
    refine disjoint_left.2 fun e hes het => ?_
    obtain ⟨a, ha, hea, haC⟩ := hwit s e hes
    obtain ⟨b, hb, heb, hbC⟩ := hwit t e het
    have hcol : col b = col a :=
      (mem_filter.1 (hCcol t htS b hbC)).2.trans (mem_filter.1 (hCcol s hsS a haC)).2.symm
    have hve := (mem_filter.1 hes).2.1
    have hbCs := hclosed s hsS a haC b hb hcol e (mem_filter.1 hes).1 hve hea heb
    exact hnot ((mem_filter.1 hbCs).2.2.trans (reflTransGen_adj_symm (mem_filter.1 hbC).2.2))
  have hle : (supp s).card + (supp t).card ≤ D.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (hsub s hsS) (hsub t htS))
  have hD : D.card ≤ ((boundary T).filter (v ∈ ·)).card +
      ((cutEdges T col).filter (v ∈ ·)).card := by
    simp only [D, filter_union]
    exact (card_union_le _ _).trans (by omega)
  have := htwo s hsS hvs t ht hvt htC
  have := htwo t htS hvt s hs hvs hsC
  omega

section Image

variable {β : Type*} [DecidableEq β] {r : α → β}

/-- A triangle is determined by its image under a map injective on the vertices. -/
theorem eq_of_image_eq (hr : Set.InjOn r (vertices T)) {e f : Finset α} (he : e ⊆ vertices T)
    (hf : f ⊆ vertices T) (h : e.image r = f.image r) : e = f := by
  ext x
  constructor <;> intro hx
  · obtain ⟨y, hy, hxy⟩ := mem_image.1 (h ▸ mem_image_of_mem r hx)
    exact hr (hf hy) (he hx) hxy ▸ hy
  · obtain ⟨y, hy, hxy⟩ := mem_image.1 (h.symm ▸ mem_image_of_mem r hx)
    exact hr (he hy) (hf hx) hxy ▸ hy

/-- A triangle lies in the vertices. -/
theorem subset_vertices {t : Finset α} (ht : t ∈ T) : t ⊆ vertices T :=
  fun _ hv => mem_vertices.2 ⟨t, ht, hv⟩

/-- An edge lies in the vertices. -/
theorem edge_subset_vertices {e : Finset α} (he : e ∈ edges T) : e ⊆ vertices T :=
  let ⟨_, ht, het⟩ := (mem_edges.1 he).2
  het.trans (subset_vertices ht)

/-- The vertices of a relabelled set. -/
theorem vertices_image : vertices (T.image (Finset.image r)) = (vertices T).image r := by
  simp [vertices, biUnion_image, image_biUnion]

/-- The edges of a relabelled set. -/
theorem edges_image (hr : Set.InjOn r (vertices T)) :
    edges (T.image (Finset.image r)) = (edges T).image (Finset.image r) := by
  ext e
  simp only [mem_edges, mem_image]
  constructor
  · rintro ⟨hc, _, ⟨t, ht, rfl⟩, het⟩
    obtain ⟨f, hft, rfl⟩ := subset_image_iff.1 het
    refine ⟨f, ⟨?_, t, ht, hft⟩, rfl⟩
    rwa [card_image_of_injOn (hr.mono fun x hx => subset_vertices ht (hft hx))] at hc
  · rintro ⟨f, ⟨hc, t, ht, hft⟩, rfl⟩
    exact ⟨(card_image_of_injOn (hr.mono fun x hx => subset_vertices ht (hft hx))).trans hc,
      _, ⟨t, ht, rfl⟩, image_subset_image hft⟩

/-- The degree in a relabelled set. -/
theorem degree_image (hr : Set.InjOn r (vertices T)) {e : Finset α} (he : e ∈ edges T) :
    degree (T.image (Finset.image r)) (e.image r) = degree T e := by
  rw [degree, filter_image, card_image_of_injOn]
  · refine congrArg card (filter_congr fun t ht => ⟨fun h x hx => ?_, image_subset_image⟩)
    obtain ⟨y, hy, hxy⟩ := mem_image.1 (h (mem_image_of_mem r hx))
    exact hr (subset_vertices ht hy) (edge_subset_vertices he hx) hxy ▸ hy
  · intro s hs t ht h
    exact eq_of_image_eq hr (subset_vertices (mem_filter.1 hs).1)
      (subset_vertices (mem_filter.1 ht).1) h

/-- The boundary of a relabelled set. -/
theorem boundary_image (hr : Set.InjOn r (vertices T)) :
    boundary (T.image (Finset.image r)) = (boundary T).image (Finset.image r) := by
  ext e
  simp only [mem_boundary, edges_image hr, mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, h⟩
    exact ⟨f, ⟨hf, degree_image hr hf ▸ h⟩, rfl⟩
  · rintro ⟨f, ⟨hf, h⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, (degree_image hr hf).trans h⟩

/-- Relabelling keeps the Euler characteristic. -/
theorem eulerChar_image (hr : Set.InjOn r (vertices T)) :
    eulerChar (T.image (Finset.image r)) = eulerChar T := by
  rw [eulerChar, eulerChar, vertices_image, edges_image hr, card_image_of_injOn hr,
    card_image_of_injOn (fun e he f hf h => eq_of_image_eq hr (edge_subset_vertices he)
      (edge_subset_vertices hf) h),
    card_image_of_injOn (fun e he f hf h => eq_of_image_eq hr (subset_vertices he)
      (subset_vertices hf) h)]

/-- Relabelling keeps connectedness. -/
theorem IsConnected.image (hT : IsConnected T) (hr : Set.InjOn r (vertices T)) :
    IsConnected (T.image (Finset.image r)) := by
  refine ⟨hT.1.image _, fun s hs t ht => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
  obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
  refine Relation.ReflTransGen.lift (Finset.image r) ?_ _ _ (hT.2 a ha b hb)
  rintro x y ⟨hx, hy, e, he, -, hex, hey⟩
  exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy, e.image r,
    (edges_image hr).symm ▸ mem_image_of_mem _ he, trivial, image_subset_image hex,
    image_subset_image hey⟩

/-- Relabelling keeps surfaces. -/
theorem IsSurface.image (hT : IsSurface T) (hr : Set.InjOn r (vertices T)) :
    IsSurface (T.image (Finset.image r)) := by
  refine ⟨fun t ht => ?_, fun e he => ?_, fun v s hs hvs t ht hvt => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    exact (card_image_of_injOn (hr.mono (subset_vertices ha))).trans (hT.card_eq a ha)
  · rw [edges_image hr] at he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact (degree_image hr hf).trans_le (hT.degree_le f hf)
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
    obtain ⟨x, hxa, rfl⟩ := mem_image.1 hvs
    obtain ⟨y, hyb, hyx⟩ := mem_image.1 hvt
    obtain rfl := hr (subset_vertices hb hyb) (subset_vertices ha hxa) hyx
    refine Relation.ReflTransGen.lift (Finset.image r) ?_ _ _
      (hT.star_connected _ a ha hxa b hb hyb)
    rintro p q ⟨hp, hq, e, he, hye, hep, heq⟩
    exact ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq, e.image r,
      (edges_image hr).symm ▸ mem_image_of_mem _ he, mem_image_of_mem r hye,
      image_subset_image hep, image_subset_image heq⟩

end Image

end Canon.TriangleSurface

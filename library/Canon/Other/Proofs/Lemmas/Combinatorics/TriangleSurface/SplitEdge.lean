import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Splitting an edge of a triangle surface

A new vertex is put on an edge and joined to the opposite corners of the triangles at that edge.
This keeps the degrees at most two, the connectedness and the Euler characteristic, and the
boundary changes only by splitting that edge.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α]

/-- The triangles with the edge `{a, b}` split at the new vertex `w`. -/
def splitEdge (T : Finset (Finset α)) (a b w : α) : Finset (Finset α) :=
  T.biUnion fun t => if a ∈ t ∧ b ∈ t then {insert w (t.erase a), insert w (t.erase b)} else {t}

/-- What is asked of an edge and a new vertex for splitting. -/
structure IsSplittable (T : Finset (Finset α)) (a b w : α) : Prop where
  card_eq : ∀ t ∈ T, t.card = 3
  ne : a ≠ b
  mem_edges : ({a, b} : Finset α) ∈ edges T
  notMem : w ∉ vertices T

variable {T : Finset (Finset α)} {a b w : α}

/-- A triangle of the split surface, by the triangle it comes from. -/
theorem mem_splitEdge {s : Finset α} : s ∈ splitEdge T a b w ↔
    ∃ t ∈ T, (¬(a ∈ t ∧ b ∈ t) ∧ s = t) ∨
      (a ∈ t ∧ b ∈ t ∧ (s = insert w (t.erase a) ∨ s = insert w (t.erase b))) := by
  simp only [splitEdge, mem_biUnion]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  split_ifs with h <;> simp [h]; tauto

/-- Splitting an edge exchanges the two ends. -/
theorem splitEdge_comm : splitEdge T b a w = splitEdge T a b w := by
  ext s
  simp only [mem_splitEdge]
  exact exists_congr fun t => and_congr_right fun _ => by tauto

namespace IsSplittable

variable (h : IsSplittable T a b w)
include h

/-- The same edge the other way round. -/
theorem symm : IsSplittable T b a w :=
  ⟨h.card_eq, h.ne.symm, by rw [pair_comm]; exact h.mem_edges, h.notMem⟩

/-- The new vertex is in no old triangle. -/
theorem notMem_of_mem {t : Finset α} (ht : t ∈ T) : w ∉ t :=
  fun hw => h.notMem (mem_vertices.2 ⟨t, ht, hw⟩)

/-- The new vertex is neither end. -/
theorem ne_ends : w ≠ a ∧ w ≠ b := by
  obtain ⟨t, ht, he⟩ := (TriangleSurface.mem_edges.1 h.mem_edges).2
  exact ⟨fun e => h.notMem_of_mem ht (e ▸ he (by simp)),
    fun e => h.notMem_of_mem ht (e ▸ he (by simp))⟩

/-- Split surfaces are made of triangles. -/
theorem card_eq_three : ∀ s ∈ splitEdge T a b w, s.card = 3 := fun s hs => by
  obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨ha, hb, rfl | rfl⟩⟩ := mem_splitEdge.1 hs
  · exact h.card_eq _ ht
  · rw [card_insert_of_notMem fun hw => h.notMem_of_mem ht (mem_of_mem_erase hw),
      card_erase_of_mem ha, h.card_eq t ht]
  · rw [card_insert_of_notMem fun hw => h.notMem_of_mem ht (mem_of_mem_erase hw),
      card_erase_of_mem hb, h.card_eq t ht]

/-- A triangle at the edge is the edge and its third corner. -/
theorem exists_eq {t : Finset α} (ht : t ∈ T) (ha : a ∈ t) (hb : b ∈ t) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ c ≠ w ∧ t = {a, b, c} ∧ insert w (t.erase a) = {w, b, c} ∧
      insert w (t.erase b) = {w, a, c} := by
  obtain ⟨c, hc⟩ : ∃ c, (t.erase a).erase b = {c} := card_eq_one.1 (by
    rw [card_erase_of_mem (mem_erase.2 ⟨h.ne.symm, hb⟩), card_erase_of_mem ha, h.card_eq t ht])
  have hmem : c ∈ (t.erase a).erase b := hc.ge (mem_singleton_self c)
  simp only [mem_erase] at hmem
  have ht' : t = {a, b, c} := by
    rw [← insert_erase ha, ← insert_erase (mem_erase.2 ⟨h.ne.symm, hb⟩ : b ∈ t.erase a), hc]
  refine ⟨c, hmem.2.1, hmem.1, fun e => h.notMem_of_mem ht (e ▸ hmem.2.2), ht', ?_, ?_⟩ <;>
    rw [ht'] <;> ext v <;> simp only [mem_insert, mem_singleton, mem_erase] <;>
    grind [h.ne]

/-- An old edge other than the split one keeps its degree; the split one is gone. -/
theorem degree_old {f : Finset α} (hf : f.card = 2) (hw : w ∉ f) :
    degree (splitEdge T a b w) f = if f = {a, b} then 0 else degree T f := by
  split_ifs with he
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs hfs => ?_)
    subst he
    obtain ⟨t, ht, ⟨hn, rfl⟩ | ⟨ha, hb, rfl | rfl⟩⟩ := mem_splitEdge.1 hs
    · exact hn ⟨hfs (by simp), hfs (by simp)⟩
    · exact (mem_insert.1 (hfs (mem_insert_self a {b}))).elim h.ne_ends.1.symm
        fun ha' => (mem_erase.1 ha').1 rfl
    · exact (mem_insert.1 (hfs (mem_insert_of_mem (mem_singleton_self b)))).elim
        h.ne_ends.2.symm fun hb' => (mem_erase.1 hb').1 rfl
  refine (card_bij (fun t _ => if a ∈ t ∧ b ∈ t then
    (if a ∈ f then insert w (t.erase b) else insert w (t.erase a)) else t) ?_ ?_ ?_).symm
  · intro t ht
    obtain ⟨ht, hft⟩ := mem_filter.1 ht
    refine mem_filter.2 ?_
    split_ifs with hab haf
    · refine ⟨mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inr rfl⟩⟩, fun v hv => ?_⟩
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e => he ?_, hft hv⟩)
      exact (eq_of_subset_of_card_le (by simp [insert_subset_iff, haf, ← e, hv])
        (by rw [hf, card_pair h.ne])).symm
    · exact ⟨mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩, fun v hv =>
        mem_insert_of_mem (mem_erase.2 ⟨fun e => haf (e ▸ hv), hft hv⟩)⟩
    · exact ⟨mem_splitEdge.2 ⟨t, ht, .inl ⟨hab, rfl⟩⟩, hft⟩
  · intro t ht t' ht' e
    obtain ⟨ht, -⟩ := mem_filter.1 ht
    obtain ⟨ht', -⟩ := mem_filter.1 ht'
    have key : ∀ {u : Finset α}, u ∈ T →
        (if a ∈ u ∧ b ∈ u then (if a ∈ f then insert w (u.erase b) else insert w (u.erase a))
          else u).erase w = if a ∈ u ∧ b ∈ u then (if a ∈ f then u.erase b else u.erase a)
          else u := fun {u} hu => by
      have := h.notMem_of_mem hu
      split_ifs <;> simp [this]
    have e' := congrArg (·.erase w) e
    rw [key ht, key ht'] at e'
    by_cases h1 : a ∈ t ∧ b ∈ t <;> by_cases h2 : a ∈ t' ∧ b ∈ t' <;>
      simp only [h1, h2, and_self, if_true, if_false] at e e'
    · by_cases haf : a ∈ f <;> simp only [haf, if_true, if_false] at e'
      · rw [← insert_erase h1.2, e', insert_erase h2.2]
      · rw [← insert_erase h1.1, e', insert_erase h2.1]
    · split_ifs at e <;> exact absurd (e ▸ mem_insert_self w _) (h.notMem_of_mem ht')
    · split_ifs at e <;> exact absurd (e.symm ▸ mem_insert_self w _) (h.notMem_of_mem ht)
    · exact e
  · intro s hs
    obtain ⟨hs, hfs⟩ := mem_filter.1 hs
    obtain ⟨t, ht, ⟨hn, rfl⟩ | ⟨ha, hb, hs'⟩⟩ := mem_splitEdge.1 hs
    · exact ⟨s, mem_filter.2 ⟨ht, hfs⟩, if_neg hn⟩
    have hft : f ⊆ t := fun v hv => by
      rcases hs' with rfl | rfl <;>
        exact mem_of_mem_erase ((mem_insert.1 (hfs hv)).resolve_left fun e => hw (e ▸ hv))
    refine ⟨t, mem_filter.2 ⟨ht, hft⟩, ?_⟩
    rw [if_pos ⟨ha, hb⟩]
    rcases hs' with rfl | rfl
    · rw [if_neg fun haf => ?_]
      simpa [h.ne_ends.1.symm] using hfs haf
    · -- an edge in this piece avoids `b`, so it contains `a`
      rw [if_pos ?_]
      by_contra haf
      have hsub : f ⊆ (t.erase a).erase b := fun v hv => mem_erase.2
        ⟨fun e => by simpa [h.ne_ends.2.symm, e] using hfs hv,
          mem_erase.2 ⟨fun e => haf (e ▸ hv), hft hv⟩⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.2 ⟨h.ne.symm, hb⟩), card_erase_of_mem ha, h.card_eq t ht,
        hf] at this
      omega

/-- An edge at the new vertex and an end of the split edge has the degree of that edge. -/
theorem degree_end : degree (splitEdge T a b w) {w, a} = degree T {a, b} := by
  refine (card_bij (fun t _ => insert w (t.erase b)) ?_ ?_ ?_).symm
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.1 ht
    have ha : a ∈ t := he (by simp)
    exact mem_filter.2 ⟨mem_splitEdge.2 ⟨t, ht, .inr ⟨ha, he (by simp), .inr rfl⟩⟩,
      by simp [insert_subset_iff, ha, h.ne]⟩
  · intro t ht t' ht' e
    obtain ⟨ht, he⟩ := mem_filter.1 ht
    obtain ⟨ht', he'⟩ := mem_filter.1 ht'
    have e' := congrArg (·.erase w) e
    simp only [erase_insert (fun hw => h.notMem_of_mem ht (mem_of_mem_erase hw)),
      erase_insert (fun hw => h.notMem_of_mem ht' (mem_of_mem_erase hw))] at e'
    rw [← insert_erase (he (by simp : b ∈ {a, b})), e', insert_erase (he' (by simp))]
  · intro s hs
    obtain ⟨hs, hfs⟩ := mem_filter.1 hs
    obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨ha, hb, rfl | rfl⟩⟩ := mem_splitEdge.1 hs
    · exact absurd (hfs (mem_insert_self w _)) (h.notMem_of_mem ht)
    · exact ((mem_insert.1 (hfs (by simp : a ∈ ({w, a} : Finset α)))).elim h.ne_ends.1.symm
        fun ha' => (mem_erase.1 ha').1 rfl).elim
    · exact ⟨t, mem_filter.2 ⟨ht, by simp [insert_subset_iff, ha, hb]⟩, rfl⟩

/-- An edge at the new vertex and a third corner lies in two triangles. -/
theorem degree_third {c : α} {t : Finset α} (ht : t ∈ T)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) (hca : c ≠ a) (hcb : c ≠ b) :
    degree (splitEdge T a b w) {w, c} = 2 := by
  obtain ⟨c', hca', hcb', hcw', rfl, e1, e2⟩ := h.exists_eq ht hat hbt
  obtain rfl : c = c' := by simpa [hca, hcb] using hct
  have hne : ({w, b, c} : Finset α) ≠ {w, a, c} := fun e => by
    have : a ∈ ({w, b, c} : Finset α) := e ▸ by simp
    simp [h.ne_ends.1.symm, h.ne, hca.symm] at this
  refine card_eq_two.2 ⟨_, _, hne, ?_⟩
  ext s
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hs, hfs⟩
    obtain ⟨u, hu, ⟨-, rfl⟩ | ⟨hau, hbu, hs'⟩⟩ := mem_splitEdge.1 hs
    · exact absurd (hfs (mem_insert_self w _)) (h.notMem_of_mem hu)
    have hcu : c ∈ u := by
      rcases hs' with rfl | rfl <;>
        exact mem_of_mem_erase ((mem_insert.1 (hfs (by simp : c ∈ {w, c}))).resolve_left hcw')
    obtain rfl : u = {a, b, c} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hau, hbu, hcu])
      (by rw [h.card_eq u hu, h.card_eq _ ht])).symm
    rcases hs' with rfl | rfl
    exacts [.inl e1, .inr e2]
  · rintro (rfl | rfl)
    · exact ⟨mem_splitEdge.2 ⟨_, ht, .inr ⟨hat, hbt, .inl e1.symm⟩⟩, by simp [insert_subset_iff]⟩
    · exact ⟨mem_splitEdge.2 ⟨_, ht, .inr ⟨hat, hbt, .inr e2.symm⟩⟩, by simp [insert_subset_iff]⟩

omit h in
/-- The corners of the triangles at the split edge. -/
theorem mem_corners {v : α} : v ∈ vertices (T.filter ({a, b} ⊆ ·)) ↔
    ∃ t ∈ T, a ∈ t ∧ b ∈ t ∧ v ∈ t := by
  simp [TriangleSurface.mem_vertices, insert_subset_iff, and_assoc]

/-- The edges after splitting. -/
theorem edges_splitEdge : edges (splitEdge T a b w) =
    (edges T).erase {a, b} ∪ (vertices (T.filter ({a, b} ⊆ ·))).image fun v => {w, v} := by
  ext f
  simp only [mem_union, mem_erase, mem_image, mem_corners, TriangleSurface.mem_edges]
  have pos : ∀ {T' : Finset (Finset α)} {f : Finset α}, (∃ s ∈ T', f ⊆ s) ↔ 0 < degree T' f :=
    fun {T' f} => by simp [degree, card_pos, filter_nonempty_iff]
  constructor
  · rintro ⟨hf, s, hs, hfs⟩
    by_cases hw : w ∈ f
    · obtain ⟨v, hv⟩ := card_eq_one.1
        (show (f.erase w).card = 1 by rw [card_erase_of_mem hw, hf])
      have hvf : v ∈ f.erase w := hv.ge (mem_singleton_self v)
      obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨ha, hb, hs'⟩⟩ := mem_splitEdge.1 hs
      · exact absurd (hfs hw) (h.notMem_of_mem ht)
      refine .inr ⟨v, ⟨t, ht, ha, hb, ?_⟩, by rw [← insert_erase hw, hv]⟩
      rcases hs' with rfl | rfl <;>
        exact mem_of_mem_erase ((mem_insert.1 (hfs (mem_of_mem_erase hvf))).resolve_left
          (mem_erase.1 hvf).1)
    · have hp := pos.1 ⟨s, hs, hfs⟩
      rw [h.degree_old hf hw] at hp
      split_ifs at hp with he
      · exact absurd hp (lt_irrefl 0)
      · exact .inl ⟨he, hf, pos.2 hp⟩
  · rintro (⟨he, hf, t, ht, hft⟩ | ⟨v, ⟨t, ht, ha, hb, hv⟩, rfl⟩)
    · refine ⟨hf, pos.2 ?_⟩
      rw [h.degree_old hf fun hw => h.notMem_of_mem ht (hft hw), if_neg he]
      exact pos.1 ⟨t, ht, hft⟩
    · refine ⟨card_pair fun e => h.notMem_of_mem ht (e ▸ hv), ?_⟩
      by_cases hva : v = a
      · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨ha, hb, .inr rfl⟩⟩,
          by simp [insert_subset_iff, hva, ha, h.ne]⟩
      · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨ha, hb, .inl rfl⟩⟩,
          by simp [insert_subset_iff, hva, hv]⟩

/-- Degrees stay at most two. -/
theorem degree_le (hd : ∀ e ∈ edges T, degree T e ≤ 2) :
    ∀ f ∈ edges (splitEdge T a b w), degree (splitEdge T a b w) f ≤ 2 := fun f hf => by
  rw [h.edges_splitEdge, mem_union, mem_erase, mem_image] at hf
  obtain ⟨he, hf⟩ | ⟨v, hv, rfl⟩ := hf
  · obtain ⟨hf2, t, ht, hft⟩ := TriangleSurface.mem_edges.1 hf
    rw [h.degree_old hf2 fun hw => h.notMem_of_mem ht (hft hw), if_neg he]
    exact hd f hf
  · obtain ⟨t, ht, ha, hb, hv⟩ := mem_corners.1 hv
    rcases eq_or_ne v a with rfl | hva
    · rw [h.degree_end]; exact hd _ h.mem_edges
    rcases eq_or_ne v b with rfl | hvb
    · rw [← splitEdge_comm, h.symm.degree_end, pair_comm]; exact hd _ h.mem_edges
    · exact (h.degree_third ht ha hb hv hva hvb).le

/-- The boundary changes only when the split edge is on it. -/
theorem boundary_splitEdge :
    boundary (splitEdge T a b w) = if ({a, b} : Finset α) ∈ boundary T then
      (boundary T).erase {a, b} ∪ {{w, a}, {w, b}} else boundary T := by
  have key : ∀ f, f ∈ boundary (splitEdge T a b w) ↔ (f ≠ {a, b} ∧ f ∈ boundary T) ∨
      (({a, b} : Finset α) ∈ boundary T ∧ (f = {w, a} ∨ f = {w, b})) := by
    intro f
    rw [boundary, mem_filter, h.edges_splitEdge, mem_union, mem_erase, mem_image]
    constructor
    · rintro ⟨⟨he, hf⟩ | ⟨v, hv, rfl⟩, h1⟩
      · obtain ⟨hf2, t, ht, hft⟩ := TriangleSurface.mem_edges.1 hf
        rw [h.degree_old hf2 fun hw => h.notMem_of_mem ht (hft hw), if_neg he] at h1
        exact .inl ⟨he, mem_filter.2 ⟨hf, h1⟩⟩
      · obtain ⟨t, ht, ha, hb, hv⟩ := mem_corners.1 hv
        rcases eq_or_ne v a with rfl | hva
        · rw [h.degree_end] at h1
          exact .inr ⟨mem_filter.2 ⟨h.mem_edges, h1⟩, .inl rfl⟩
        rcases eq_or_ne v b with rfl | hvb
        · rw [← splitEdge_comm, h.symm.degree_end, pair_comm] at h1
          exact .inr ⟨mem_filter.2 ⟨h.mem_edges, h1⟩, .inr rfl⟩
        · rw [h.degree_third ht ha hb hv hva hvb] at h1; omega
    · rintro (⟨he, hf⟩ | ⟨hb', hf⟩)
      · obtain ⟨hf, h1⟩ := mem_filter.1 hf
        obtain ⟨hf2, t, ht, hft⟩ := TriangleSurface.mem_edges.1 hf
        exact ⟨.inl ⟨he, hf⟩,
          by rw [h.degree_old hf2 fun hw => h.notMem_of_mem ht (hft hw), if_neg he]; exact h1⟩
      · obtain ⟨-, h1⟩ := mem_filter.1 hb'
        obtain ⟨-, t, ht, hft⟩ := TriangleSurface.mem_edges.1 h.mem_edges
        rcases hf with rfl | rfl
        · exact ⟨.inr ⟨a, mem_corners.2 ⟨t, ht, hft (by simp), hft (by simp), hft (by simp)⟩,
            rfl⟩, h.degree_end ▸ h1⟩
        · refine ⟨.inr ⟨b, mem_corners.2 ⟨t, ht, hft (by simp), hft (by simp), hft (by simp)⟩,
            rfl⟩, ?_⟩
          rw [← splitEdge_comm, h.symm.degree_end, pair_comm]; exact h1
  ext f
  rw [key]
  split_ifs with hb
  · simp only [hb, true_and, mem_union, mem_erase, mem_insert, mem_singleton]
  · simp only [hb, false_and, or_false, and_iff_right_iff_imp]
    exact fun hf e => hb (e ▸ hf)

/-- The split surface is connected when the surface is. -/
theorem isConnected (hT : IsConnected T) : IsConnected (splitEdge T a b w) := by
  set T' := splitEdge T a b w with hT'
  have symm : ∀ {x y}, Relation.ReflTransGen (Adj T' fun _ => True) x y →
      Relation.ReflTransGen (Adj T' fun _ => True) y x := fun hxy => by
    induction hxy with
    | refl => rfl
    | tail _ hxy ih =>
      obtain ⟨hx, hy, f, hf, -, hfx, hfy⟩ := hxy
      exact .head ⟨hy, hx, f, hf, trivial, hfy, hfx⟩ ih
  have child : ∀ t ∈ T, ∃ s ∈ T', (s = t ∧ ¬(a ∈ t ∧ b ∈ t)) ∨
      (a ∈ t ∧ b ∈ t ∧ s = insert w (t.erase a)) := fun t ht => by
    by_cases hab : a ∈ t ∧ b ∈ t
    · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩,
        .inr ⟨hab.1, hab.2, rfl⟩⟩
    · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inl ⟨hab, rfl⟩⟩, .inl ⟨rfl, hab⟩⟩
  choose! c hc hcs using child
  have adj : ∀ {s u f : Finset α}, s ∈ T' → u ∈ T' → f.card = 2 → f ⊆ s → f ⊆ u →
      Relation.ReflTransGen (Adj T' fun _ => True) s u := fun hs hu hf hfs hfu =>
    .single ⟨hs, hu, _, TriangleSurface.mem_edges.2 ⟨hf, _, hs, hfs⟩, trivial, hfs, hfu⟩
  have up : ∀ s ∈ T', ∀ t ∈ T, (s = t ∧ ¬(a ∈ t ∧ b ∈ t)) ∨
      (a ∈ t ∧ b ∈ t ∧ (s = insert w (t.erase a) ∨ s = insert w (t.erase b))) →
      Relation.ReflTransGen (Adj T' fun _ => True) s (c t) := by
    intro s hs t ht h'
    rcases h' with ⟨e₀, hn⟩ | ⟨ha, hb, h'⟩ <;> rcases hcs t ht with ⟨e, hn'⟩ | ⟨ha', hb', e⟩
    · rw [e, e₀]
    · exact absurd ⟨ha', hb'⟩ hn
    · exact absurd ⟨ha, hb⟩ hn'
    · rcases h' with rfl | rfl
      · rw [e]
      obtain ⟨z, hza, hzb, hzw, -, e1, e2⟩ := h.exists_eq ht ha hb
      exact adj hs (hc t ht) (card_pair hzw.symm) (by simp [e2, insert_subset_iff])
        (by simp [e, e1, insert_subset_iff])
  obtain ⟨t₀, ht₀⟩ := hT.1
  refine ⟨⟨c t₀, hc t₀ ht₀⟩, ?_⟩
  suffices key : ∀ s ∈ T', Relation.ReflTransGen (Adj T' fun _ => True) s (c t₀) by
    exact fun s hs u hu => (key s hs).trans (symm (key u hu))
  intro s hs
  obtain ⟨t, ht, h'⟩ := mem_splitEdge.1 hs
  refine (up s hs t ht ?_).trans ?_
  · exact h'.imp (fun h => ⟨h.2, h.1⟩) id
  refine (hT.2 t ht t₀ ht₀).lift' c fun t u ⟨ht, hu, f, hf, _, hft, hfu⟩ => ?_
  obtain ⟨hf2, -⟩ := TriangleSurface.mem_edges.1 hf
  by_cases he : f = {a, b}
  · subst he
    have hat : a ∈ t := hft (by simp)
    have hbt : b ∈ t := hft (by simp)
    have hau : a ∈ u := hfu (by simp)
    have hbu : b ∈ u := hfu (by simp)
    rcases hcs t ht with ⟨-, hn⟩ | ⟨-, -, e⟩
    · exact absurd ⟨hat, hbt⟩ hn
    rcases hcs u hu with ⟨-, hn⟩ | ⟨-, -, e'⟩
    · exact absurd ⟨hau, hbu⟩ hn
    exact adj (hc t ht) (hc u hu) (card_pair h.ne_ends.2)
      (by simp [e, insert_subset_iff, hbt, h.ne.symm])
      (by simp [e', insert_subset_iff, hbu, h.ne.symm])
  · have pos : ∀ v ∈ T, f ⊆ v → ∃ s ∈ T', f ⊆ s ∧
        ((s = v ∧ ¬(a ∈ v ∧ b ∈ v)) ∨
          (a ∈ v ∧ b ∈ v ∧ (s = insert w (v.erase a) ∨ s = insert w (v.erase b)))) := by
      intro v hv hfv
      by_cases hab : a ∈ v ∧ b ∈ v
      · by_cases haf : a ∈ f
        · refine ⟨_, mem_splitEdge.2 ⟨v, hv, .inr ⟨hab.1, hab.2, .inr rfl⟩⟩, fun x hx => ?_,
            .inr ⟨hab.1, hab.2, .inr rfl⟩⟩
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e => he ((eq_of_subset_of_card_le
            (by simp [insert_subset_iff, haf, ← e, hx]) (by rw [hf2, card_pair h.ne])).symm),
            hfv hx⟩)
        · exact ⟨_, mem_splitEdge.2 ⟨v, hv, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩, fun x hx =>
            mem_insert_of_mem (mem_erase.2 ⟨fun e => haf (e ▸ hx), hfv hx⟩),
            .inr ⟨hab.1, hab.2, .inl rfl⟩⟩
      · exact ⟨v, mem_splitEdge.2 ⟨v, hv, .inl ⟨hab, rfl⟩⟩, hfv, .inl ⟨rfl, hab⟩⟩
    obtain ⟨s₁, hs₁, hfs₁, h₁⟩ := pos t ht hft
    obtain ⟨s₂, hs₂, hfs₂, h₂⟩ := pos u hu hfu
    exact (symm (up s₁ hs₁ t ht h₁)).trans ((adj hs₁ hs₂ hf2 hfs₁ hfs₂).trans
      (up s₂ hs₂ u hu h₂))

/-- The vertices after splitting. -/
theorem vertices_splitEdge : vertices (splitEdge T a b w) = insert w (vertices T) := by
  ext v
  simp only [TriangleSurface.mem_vertices, mem_insert]
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨-, -, rfl | rfl⟩⟩ := mem_splitEdge.1 hs
    · exact .inr ⟨_, ht, hv⟩
    all_goals exact (mem_insert.1 hv).imp id fun hv => ⟨t, ht, mem_of_mem_erase hv⟩
  · obtain ⟨-, t₀, ht₀, hft⟩ := TriangleSurface.mem_edges.1 h.mem_edges
    rintro (rfl | ⟨t, ht, hv⟩)
    · exact ⟨_, mem_splitEdge.2 ⟨t₀, ht₀, .inr ⟨hft (by simp), hft (by simp), .inl rfl⟩⟩,
        mem_insert_self _ _⟩
    by_cases hab : a ∈ t ∧ b ∈ t
    · by_cases hva : v = a
      · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inr rfl⟩⟩, mem_insert_of_mem
          (mem_erase.2 ⟨hva ▸ h.ne, hv⟩)⟩
      · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩, mem_insert_of_mem
          (mem_erase.2 ⟨hva, hv⟩)⟩
    · exact ⟨t, mem_splitEdge.2 ⟨t, ht, .inl ⟨hab, rfl⟩⟩, hv⟩

/-- The Euler characteristic does not change. -/
theorem eulerChar_splitEdge : eulerChar (splitEdge T a b w) = eulerChar T := by
  set S := T.filter ({a, b} ⊆ ·) with hS
  have hV : (vertices (splitEdge T a b w)).card = (vertices T).card + 1 := by
    rw [h.vertices_splitEdge, card_insert_of_notMem h.notMem]
  have hne : ∀ v ∈ vertices S, w ≠ v := fun v hv => by
    obtain ⟨t, ht, -, -, hvt⟩ := mem_corners.1 hv
    exact fun e => h.notMem_of_mem ht (e ▸ hvt)
  have hE : (edges (splitEdge T a b w)).card + 1 = (edges T).card + (vertices S).card := by
    have hp : 0 < (edges T).card := card_pos.2 ⟨_, h.mem_edges⟩
    rw [h.edges_splitEdge, card_union_of_disjoint ?_, card_erase_of_mem h.mem_edges,
      card_image_of_injOn fun v hv v' hv' e => ?_]
    · rw [← hS]
      omega
    · have : v ∈ ({w, v'} : Finset α) := e ▸ by simp
      simpa [(hne v hv).symm] using this
    · refine disjoint_left.2 fun f hf hf' => ?_
      obtain ⟨v, -, rfl⟩ := mem_image.1 hf'
      obtain ⟨-, t, ht, hft⟩ := TriangleSurface.mem_edges.1 (mem_of_mem_erase hf)
      exact h.notMem_of_mem ht (hft (mem_insert_self w _))
  have hcorn : (vertices S).card = S.card + 2 := by
    have hdis : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → Disjoint (t \ {a, b}) (u \ {a, b}) := by
      intro t ht u hu htu
      refine disjoint_left.2 fun v hv hv' => htu ?_
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv hv'
      obtain ⟨ht, het⟩ := mem_filter.1 ht
      obtain ⟨hu, heu⟩ := mem_filter.1 hu
      have h3 : ({v, a, b} : Finset α).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv.2.1, hv.2.2]), card_pair h.ne]
      rw [← eq_of_subset_of_card_le (insert_subset hv.1 het) (by rw [h3, h.card_eq t ht]),
        ← eq_of_subset_of_card_le (insert_subset hv'.1 heu) (by rw [h3, h.card_eq u hu])]
    have hun : vertices S = {a, b} ∪ S.biUnion (· \ {a, b}) := by
      obtain ⟨-, t₀, ht₀, hft⟩ := TriangleSurface.mem_edges.1 h.mem_edges
      ext v
      rw [hS, mem_union, mem_corners]
      simp only [mem_insert, mem_singleton, mem_biUnion, mem_sdiff, mem_filter, insert_subset_iff,
        singleton_subset_iff]
      constructor
      · rintro ⟨t, ht, ha, hb, hv⟩
        by_cases hva : v = a ∨ v = b
        exacts [.inl hva, .inr ⟨t, ⟨ht, ha, hb⟩, hv, hva⟩]
      · rintro ((rfl | rfl) | ⟨t, ⟨ht, ha, hb⟩, hv, -⟩)
        · exact ⟨t₀, ht₀, hft (by simp), hft (by simp), hft (by simp)⟩
        · exact ⟨t₀, ht₀, hft (by simp), hft (by simp), hft (by simp)⟩
        · exact ⟨t, ht, ha, hb, hv⟩
    rw [hun, card_union_of_disjoint (disjoint_left.2 fun v hv hv' => by
        obtain ⟨t, -, hv'⟩ := mem_biUnion.1 hv'
        exact (mem_sdiff.1 hv').2 hv), card_biUnion hdis, card_pair h.ne, add_comm]
    congr 1
    refine (sum_congr rfl fun t ht => ?_).trans (card_eq_sum_ones S).symm
    rw [card_sdiff_of_subset (mem_filter.1 ht).2, h.card_eq t (mem_filter.1 ht).1, card_pair h.ne]
  have hF : (splitEdge T a b w).card = T.card + S.card := by
    rw [splitEdge, card_biUnion, ← sum_filter_add_sum_filter_not T ({a, b} ⊆ ·)]
    · rw [sum_const_nat (m := 2) fun t ht => ?_, sum_const_nat (m := 1) fun t ht => ?_]
      · have := card_filter_add_card_filter_not (s := T) ({a, b} ⊆ ·)
        rw [← hS] at this ⊢
        omega
      · rw [if_neg fun hab : a ∈ t ∧ b ∈ t => (mem_filter.1 ht).2
          (by simp [insert_subset_iff, hab.1, hab.2]), card_singleton]
      · obtain ⟨ht, he⟩ := mem_filter.1 ht
        have ha : a ∈ t := he (by simp)
        rw [if_pos ⟨ha, he (by simp)⟩, card_pair fun e => ?_]
        have : a ∈ insert w (t.erase a) := e ▸ by simp [ha, h.ne]
        simp [h.ne_ends.1.symm] at this
    · -- pieces of different triangles differ
      intro t ht u hu htu
      refine disjoint_left.2 fun s hst hsu => htu ?_
      have back : ∀ {v : Finset α}, v ∈ T →
          s ∈ (if a ∈ v ∧ b ∈ v then {insert w (v.erase a), insert w (v.erase b)}
            else ({v} : Finset (Finset α))) →
          v = if w ∈ s then insert a (insert b (s.erase w)) else s := by
        intro v hv hs
        have hwv := h.notMem_of_mem hv
        split_ifs at hs with hab
        · rcases mem_insert.1 hs with rfl | hs'
          · simp [hwv, insert_erase hab.1, insert_comm a b, hab.2,
              erase_insert (fun hw => hwv (mem_of_mem_erase hw))]
          · obtain rfl := mem_singleton.1 hs'
            simp [hwv, insert_erase hab.2, hab.1,
              erase_insert (fun hw => hwv (mem_of_mem_erase hw))]
        · obtain rfl := mem_singleton.1 hs
          simp [hwv]
      exact (back ht hst).trans (back hu hsu).symm
  simp only [eulerChar]
  omega

end IsSplittable

end Canon.TriangleSurface

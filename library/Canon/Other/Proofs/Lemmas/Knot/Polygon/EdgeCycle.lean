import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler
import Canon.Other.Proofs.Lemmas.Knot.Polygon.TriangleMove
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Basic

/-!
# Polygons made of edges of embedded triangles

A cycle of edges in an embedded set of triangles is an embedded polygon, and a triangle of the
set on one of these edges, with its apex off the cycle, is free.
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {m : ℕ}

/-- The vertices of a triangle differ. -/
theorem ne_of_card_triple {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have key : ∀ p q : α, ({a, b, c} : Finset α) ⊆ {p, q} → False := fun p q hs => by
    have := (card_le_card hs).trans card_le_two
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  exacts [key a c (by simp), key a b (by simp [insert_subset_iff]), key a b (by simp)]

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {x : α → E}

/-- In one triangle the hulls of two sets of vertices meet in the hull of the common ones. -/
private theorem IsEmbedded.hull_inter_hull (h : IsEmbedded T x) {s e f : Finset α} (hs : s ∈ T)
    (he : e ⊆ s) (hf : f ⊆ s) :
    convexHull ℝ (x '' (e : Set α)) ∩ convexHull ℝ (x '' (f : Set α)) ⊆
      convexHull ℝ (x '' ((e ∩ f : Finset α) : Set α)) := by
  classical
  have hi : Set.InjOn x (s : Set α) := h.injOn.mono fun v hv => mem_vertices.2 ⟨s, hs, hv⟩
  have hind : AffineIndependent ℝ ((↑) : s.image x → E) := by
    let g : s.image x ↪ Set.range fun v : s => x v :=
      ⟨fun y => ⟨y, by obtain ⟨v, hv, e⟩ := mem_image.1 y.2; exact ⟨⟨v, hv⟩, e⟩⟩,
        fun y z e => Subtype.ext (congrArg (fun u => u.1) e :)⟩
    exact (h.affineIndependent s hs).range.comp_embedding g
  have := hind.convexHull_inter (image_subset_image he) (image_subset_image hf)
  rw [coe_image, coe_image] at this
  rw [coe_inter, hi.image_inter (coe_subset.2 he) (coe_subset.2 hf), this]

/-- Hulls of vertices of two triangles meet in the hull of the common vertices. -/
theorem IsEmbedded.convexHull_inter_subset (h : IsEmbedded T x) {s t e f : Finset α}
    (hs : s ∈ T) (ht : t ∈ T) (he : e ⊆ s) (hf : f ⊆ t) :
    convexHull ℝ (x '' (e : Set α)) ∩ convexHull ℝ (x '' (f : Set α)) ⊆
      convexHull ℝ (x '' ((e ∩ f : Finset α) : Set α)) := by
  rintro y ⟨hye, hyf⟩
  have hst := h.convexHull_inter s hs t ht
    ⟨convexHull_mono (Set.image_mono (coe_subset.2 he)) hye,
      convexHull_mono (Set.image_mono (coe_subset.2 hf)) hyf⟩
  have he' := h.hull_inter_hull hs he inter_subset_left ⟨hye, hst⟩
  have := h.hull_inter_hull ht (inter_subset_right.trans inter_subset_right) hf ⟨he', hyf⟩
  refine convexHull_mono (Set.image_mono (coe_subset.2 ?_)) this
  exact fun v hv => mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hv).1).1, (mem_inter.1 hv).2⟩

/-- The vertices of a triangle of an embedded disc are not collinear. -/
theorem IsEmbedded.linearIndependent_sub (h : IsEmbedded T x) {a b c : α}
    (ht : ({a, b, c} : Finset α) ∈ T) :
    LinearIndependent ℝ ![x b - x a, x c - x a] := by
  obtain ⟨hab, hac, hbc⟩ := ne_of_card_triple (h.card_eq _ ht)
  let g : Fin 3 ↪ ({a, b, c} : Finset α) :=
    ⟨![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩], fun i j e => by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have hi := affineIndependent_iff.1 ((h.affineIndependent _ ht).comp_embedding g) univ
  refine LinearIndependent.pair_iff.2 fun s r e => ?_
  have := hi ![-s - r, s, r] (by simp [Fin.sum_univ_three]; ring)
    (by
      rw [Fin.sum_univ_three]
      show (-s - r) • x a + s • x b + r • x c = 0
      linear_combination (norm := module) e)
  exact ⟨this 1 (mem_univ _), this 2 (mem_univ _)⟩

end Module

/-- Vertices `v 0, …, v m = v 0` joined in turn by edges of a set of triangles, no two alike. -/
structure IsEdgeCycle (T : Finset (Finset α)) (m : ℕ) (v : ℕ → α) : Prop where
  three_le : 3 ≤ m
  closed : v m = v 0
  injOn : Set.InjOn v (Set.Iio m)
  edge_mem : ∀ i < m, ({v i, v (i + 1)} : Finset α) ∈ edges T

namespace IsEdgeCycle

variable {v : ℕ → α}

/-- Only the first vertex has two numbers up to the last. -/
theorem eq_or (h : IsEdgeCycle T m v) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (e : v i = v j) :
    i = j ∨ i = 0 ∧ j = m ∨ i = m ∧ j = 0 := by
  have h0 : (0 : ℕ) < m := by have := h.three_le; omega
  rcases hi.lt_or_eq with hi | rfl <;> rcases hj.lt_or_eq with hj | rfl
  · exact .inl (h.injOn hi hj e)
  · exact .inr (.inl ⟨h.injOn hi h0 (e.trans h.closed), rfl⟩)
  · exact .inr (.inr ⟨rfl, (h.injOn h0 hj (h.closed.symm.trans e)).symm⟩)
  · exact .inl rfl

/-- The sides of a cycle differ. -/
theorem side_inj (h : IsEdgeCycle T m v) {i j : ℕ} (hi : i < m) (hj : j < m)
    (e : ({v i, v (i + 1)} : Finset α) = {v j, v (j + 1)}) : i = j := by
  have := h.three_le
  have h₁ : v i ∈ ({v j, v (j + 1)} : Finset α) := e ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at h₁
  rcases h₁ with h₁ | h₁
  · exact h.injOn hi hj h₁
  have h₂ : v j ∈ ({v i, v (i + 1)} : Finset α) := e.symm ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at h₂
  rcases h₂ with h₂ | h₂
  · exact (h.injOn hj hi h₂).symm
  · rcases h.eq_or hi.le (show j + 1 ≤ m by omega) h₁ with a | a | a <;>
      rcases h.eq_or hj.le (show i + 1 ≤ m by omega) h₂ with b | b | b <;> omega

/-- The edges of an embedded set of triangles along a cycle make an embedded polygon. -/
theorem isEmbedded {E : Type*} [AddCommGroup E] [Module ℝ E] {x : α → E}
    (h : IsEdgeCycle T m v) (hx : IsEmbedded T x) :
    Polygon.IsEmbedded m fun k => x (v k) := by
  have := h.three_le
  have hedge := h.edge_mem
  have hinj : ∀ i < m, ∀ j < m, x (v i) = x (v j) → i = j := fun i hi j hj e =>
    h.injOn hi hj (hx.injOn (vertices_edges_subset (mem_vertices.2 ⟨_, hedge i hi, by simp⟩))
      (vertices_edges_subset (mem_vertices.2 ⟨_, hedge j hj, by simp⟩)) e)
  have hne : ∀ i < m, x (v (i + 1)) - x (v i) ≠ 0 := fun i hi => sub_ne_zero.2 fun e => by
    rcases (show i + 1 < m ∨ i + 1 = m by omega) with h' | h'
    · exact absurd (hinj _ h' _ hi e) (by omega)
    · rw [h', h.closed] at e
      exact absurd (hinj 0 (by omega) _ hi e) (by omega)
  have mem : ∀ i, ∀ a ∈ Set.Ico (0 : ℝ) 1, x (v i) + a • (x (v (i + 1)) - x (v i)) ∈
      convexHull ℝ (x '' (({v i, v (i + 1)} : Finset α) : Set α)) := fun i a ha => by
    rw [coe_pair, Set.image_pair, convexHull_pair, segment_eq_image']
    exact ⟨a, Set.Ico_subset_Icc_self ha, rfl⟩
  refine ⟨by omega, by simp only [h.closed], fun i hi j hj a ha b hb e => ?_⟩
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right (hne i hi))⟩
    linear_combination (norm := module) e
  obtain ⟨hi2, s, hs, his⟩ := mem_edges.1 (hedge i hi)
  obtain ⟨hj2, t, ht, hjt⟩ := mem_edges.1 (hedge j hj)
  have hmem := hx.convexHull_inter_subset hs ht his hjt ⟨mem i a ha, e ▸ mem j b hb⟩
  have hc : (({v i, v (i + 1)} : Finset α) ∩ {v j, v (j + 1)}).card ≤ 1 := by
    by_contra hc
    push Not at hc
    refine hij (h.side_inj hi hj ((eq_of_subset_of_card_le inter_subset_left
      (hi2.trans_le hc)).symm.trans (eq_of_subset_of_card_le inter_subset_right (hj2.trans_le hc))))
  obtain ⟨z, hz⟩ : (({v i, v (i + 1)} : Finset α) ∩ {v j, v (j + 1)}).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.1 hn] at hmem
    simp at hmem
  rw [eq_singleton_iff_unique_mem.2 ⟨hz, fun y hy => card_le_one.1 hc y hy z hz⟩, coe_singleton,
    Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem
  simp only [mem_inter, mem_insert, mem_singleton] at hz
  -- a common point is a vertex, which is the start of only one half-open edge
  have start : ∀ k < m, ∀ c ∈ Set.Ico (0 : ℝ) 1, (z = v k ∨ z = v (k + 1)) →
      x (v k) + c • (x (v (k + 1)) - x (v k)) = x z → z = v k ∧ c = 0 := by
    intro k hk c hc hzk e
    rcases hzk with rfl | rfl
    · refine ⟨rfl, (smul_eq_zero.1 ?_).resolve_right (hne k hk)⟩
      linear_combination (norm := module) e
    · have : (c - 1) • (x (v (k + 1)) - x (v k)) = 0 := by linear_combination (norm := module) e
      exact absurd hc.2 (by linarith [(smul_eq_zero.1 this).resolve_right (hne k hk)])
  obtain ⟨rfl, -⟩ := start i hi a ha hz.1 hmem
  exact absurd (h.injOn hi hj (start j hj b hb hz.2 (e ▸ hmem)).1) hij

end IsEdgeCycle

variable {x : α → EuclideanSpace ℝ (Fin 3)}

/-- A triangle of the disc on the last edge of a polygon made of edges of the disc is free if its
apex is on none of the other edges. -/
theorem IsEmbedded.isFreeTriangle (hx : IsEmbedded T x) {v : ℕ → α} {c : α}
    (ht : ({v (m - 1), v m, c} : Finset α) ∈ T)
    (hv : ∀ i < m - 1, ({v i, v (i + 1)} : Finset α) ∈ edges T ∧ c ≠ v i ∧ c ≠ v (i + 1)) :
    Polygon.IsFreeTriangle m (fun k => x (v k)) (x c) := by
  have hind := LinearIndependent.pair_iff.1 (hx.linearIndependent_sub ht)
  refine ⟨hind, fun i hi r hr s t hs0 ht0 hst e => ?_⟩
  obtain ⟨he, hc₁, hc₂⟩ := hv i hi
  obtain ⟨-, u, hu, hiu⟩ := mem_edges.1 he
  have h₁ : x (v i) + r • (x (v (i + 1)) - x (v i)) ∈
      convexHull ℝ (x '' (({v i, v (i + 1)} : Finset α) : Set α)) := by
    rw [coe_pair, Set.image_pair, convexHull_pair, segment_eq_image']
    exact ⟨r, hr, rfl⟩
  have h₂ : x (v i) + r • (x (v (i + 1)) - x (v i)) ∈
      convexHull ℝ (x '' (({v (m - 1), v m, c} : Finset α) : Set α)) := by
    rw [show x (v i) + r • (x (v (i + 1)) - x (v i)) =
      (1 - s - t) • x (v (m - 1)) + s • x (v m) + t • x c by
        linear_combination (norm := module) e]
    have := (convex_convexHull ℝ (x '' (({v (m - 1), v m, c} : Finset α) : Set α))).sum_mem
      (t := (univ : Finset (Fin 3))) (w := ![1 - s - t, s, t])
      (z := ![x (v (m - 1)), x (v m), x c])
      (fun k _ => by fin_cases k <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      (fun k _ => subset_convexHull ℝ _ (by fin_cases k <;> simp))
    simpa [Fin.sum_univ_three] using this
  have h₃ : x (v i) + r • (x (v (i + 1)) - x (v i)) ∈
      convexHull ℝ (x '' (({v (m - 1), v m} : Finset α) : Set α)) := by
    refine convexHull_mono (Set.image_mono (coe_subset.2 fun z hz => ?_))
      (hx.convexHull_inter_subset hu ht hiu Subset.rfl ⟨h₁, h₂⟩)
    obtain ⟨hz₁, hz₂⟩ := mem_inter.1 hz
    simp only [mem_insert, mem_singleton] at hz₁ hz₂ ⊢
    rcases hz₂ with h | h | rfl
    exacts [.inl h, .inr h, (hz₁.elim hc₁ hc₂).elim]
  rw [coe_pair, Set.image_pair, convexHull_pair, segment_eq_image'] at h₃
  obtain ⟨θ, -, hθ⟩ := h₃
  exact ht0.ne' (hind (s - θ) t (by
    linear_combination (norm := module) -hθ - e)).2

end Canon.PLDisc

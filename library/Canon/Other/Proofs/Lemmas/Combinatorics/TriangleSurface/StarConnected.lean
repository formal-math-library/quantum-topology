import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions

/-!
# Discs have connected stars

A connected set of triangles with a boundary, no edge in more than two, and Euler characteristic
one has connected stars: tearing the star of a vertex apart would give one more vertex.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- An edge of a triangle is an edge of the set. -/
theorem mem_edges_of_subset {e t : Finset α} (ht : t ∈ T) (he : e.card = 2) (het : e ⊆ t) :
    e ∈ edges T :=
  mem_edges.2 ⟨he, t, ht, het⟩

/-- A connected set of triangles in one of which all edges lie in no other is that triangle. -/
theorem IsConnected.eq_singleton (hT : IsConnected T) {t : Finset α} (ht : t ∈ T)
    (h : ∀ e ⊆ t, e.card = 2 → degree T e = 1) : T = {t} :=
  eq_singleton_iff_unique_mem.2 ⟨ht, fun s hs => by
    induction hT.2 t ht s hs with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, e, he, -, hex, hey⟩ := hxy
      obtain rfl := ih hx
      exact card_le_one.1 (h e hex (mem_edges.1 he).1).le _ (mem_filter.2 ⟨hy, hey⟩) _
        (mem_filter.2 ⟨ht, hex⟩)⟩

/-- With Euler characteristic one and a boundary, connected sets of triangles are discs. -/
theorem isDisc_of_eulerChar_eq_one (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T) (hb : (boundary T).Nonempty)
    (hχ : eulerChar T = 1) : IsDisc T := by
  classical
  refine ⟨⟨h3, hd, fun v s hs hvs t₀ ht₀ hvt₀ => ?_⟩, hT, hb, hχ⟩
  by_contra hnot
  let A := T.filter fun u => v ∈ u ∧ Relation.ReflTransGen (Adj T (v ∈ ·)) s u
  have hAclosed : ∀ u ∈ A, ∀ w ∈ T, ∀ e ∈ edges T, v ∈ e → e ⊆ u → e ⊆ w → w ∈ A := by
    intro u hu w hw e he hve heu hew
    obtain ⟨huT, -, hsu⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨hw, hew hve, hsu.tail ⟨huT, hw, e, he, hve, heu, hew⟩⟩
  -- the copy `none` of `v` serves the triangles in `A`
  let r : Finset α → α → Option α := fun u x => if u ∈ A ∧ x = v then none else some x
  let f : Finset α → Finset (Option α) := fun u => u.image (r u)
  let g : Option α → α := fun o => o.getD v
  have hgr : ∀ u x, g (r u x) = x := fun u x => by
    simp only [r, g]; split_ifs with h <;> simp [h]
  have hgf : ∀ u (e : Finset α), Finset.image g (e.image (r u)) = e := fun u e => by
    rw [image_image, show g ∘ r u = id from funext (hgr u), image_id]
  have hcard : ∀ u (e : Finset α), (e.image (r u)).card = e.card := fun u e =>
    card_image_of_injective _ fun x y h => by simpa [hgr] using congrArg g h
  have hsame : ∀ u ∈ T, ∀ w ∈ T, ∀ e : Finset α, e.card = 2 → e ⊆ u → e ⊆ w →
      e.image (r u) = e.image (r w) := by
    intro u hu w hw e he heu hew
    refine image_congr fun x hx => ?_
    have hiff : x = v → (u ∈ A ↔ w ∈ A) := fun h => by
      have hve : v ∈ e := h ▸ hx
      have hee := mem_edges_of_subset hu he heu
      exact ⟨fun h => hAclosed u h w hw e hee hve heu hew,
        fun h => hAclosed w h u hu e hee hve hew heu⟩
    rcases eq_or_ne x v with h | h <;> simp [r, h, hiff]
  let T' := T.image f
  have hsub : ∀ u ∈ T, ∀ e : Finset α, e.card = 2 → e ⊆ u → ∀ w ∈ T,
      (e.image (r u) ⊆ f w ↔ e ⊆ w) := fun u hu e he heu w hw =>
    ⟨fun h => by simpa [f, hgf] using image_subset_image (f := g) h,
      fun h => (hsame u hu w hw e he heu h).le.trans (image_subset_image h)⟩
  have hedge : ∀ e', e' ∈ edges T' ↔
      ∃ u ∈ T, ∃ e ⊆ u, e.card = 2 ∧ e.image (r u) = e' := by
    intro e'
    simp only [T', mem_edges, mem_image]
    constructor
    · rintro ⟨hc, _, ⟨u, hu, rfl⟩, hs'⟩
      refine ⟨u, hu, e'.image g, ?_, ?_⟩
      · simpa [f, hgf] using image_subset_image (f := g) hs'
      · obtain ⟨e, he, rfl⟩ := subset_image_iff.1 hs'
        rw [hgf]
        exact ⟨(hcard u e) ▸ hc, rfl⟩
    · rintro ⟨u, hu, e, heu, he, rfl⟩
      exact ⟨(hcard u e).trans he, _, ⟨u, hu, rfl⟩, image_subset_image heu⟩
  have hfinj : Set.InjOn f T := fun u _ w _ h => by
    simpa [f, hgf] using congrArg (Finset.image g) h
  have hdeg : ∀ u ∈ T, ∀ e ⊆ u, e.card = 2 → degree T' (e.image (r u)) = degree T e := by
    intro u hu e heu he
    rw [degree, filter_image, card_image_of_injOn (hfinj.mono fun w hw => (mem_filter.1 hw).1)]
    exact congrArg card (filter_congr fun w hw => hsub u hu e he heu w hw)
  have hedges : (edges T').card = (edges T).card := by
    refine card_bij (fun e' _ => e'.image g) (fun e' he' => ?_) (fun e₁ h₁ e₂ h₂ h => ?_)
      fun e he => ?_
    · obtain ⟨u, hu, e, heu, he, rfl⟩ := (hedge e').1 he'
      rw [hgf]; exact mem_edges_of_subset hu he heu
    · obtain ⟨u, hu, e, heu, he, rfl⟩ := (hedge e₁).1 h₁
      obtain ⟨w, hw, e', hew, he', rfl⟩ := (hedge e₂).1 h₂
      rw [hgf, hgf] at h
      subst h
      exact hsame u hu w hw e he heu hew
    · obtain ⟨he2, u, hu, heu⟩ := mem_edges.1 he
      exact ⟨_, (hedge _).2 ⟨u, hu, e, heu, he2, rfl⟩, hgf u e⟩
  have hvertices : vertices T' = insert none ((vertices T).image some) := by
    ext o
    simp only [mem_vertices, T', mem_image, mem_insert]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, ho⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
      simp only [r]
      split_ifs
      exacts [.inl rfl, .inr ⟨x, ⟨u, hu, hx⟩, rfl⟩]
    · rintro (rfl | ⟨x, ⟨u, hu, hx⟩, rfl⟩)
      · have hsA : s ∈ A := mem_filter.2 ⟨hs, hvs, .refl⟩
        exact ⟨_, ⟨s, hs, rfl⟩, mem_image.2 ⟨v, hvs, by simp [r, hsA]⟩⟩
      · by_cases hxu : u ∈ A ∧ x = v
        · have htA : t₀ ∉ A := fun h => hnot (mem_filter.1 h).2.2
          exact ⟨_, ⟨t₀, ht₀, rfl⟩, mem_image.2 ⟨v, hvt₀, by simp [r, htA, hxu.2]⟩⟩
        · exact ⟨_, ⟨u, hu, rfl⟩, mem_image.2 ⟨x, hx, by simp [r, hxu]⟩⟩
  have hconn : IsConnected T' := by
    refine ⟨hT.1.image f, fun a ha b hb => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    induction hT.2 u hu w hw with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      obtain ⟨hy, hz, e, he, -, hey, hez⟩ := hyz
      have he2 := (mem_edges.1 he).1
      exact (ih hy (mem_image_of_mem f hy)).tail ⟨mem_image_of_mem f hy, mem_image_of_mem f hz,
        _, (hedge _).2 ⟨y, hy, e, hey, he2, rfl⟩, trivial, image_subset_image hey,
        (hsub y hy e he2 hey z hz).2 hez⟩
  have hb' : (boundary T').Nonempty := by
    obtain ⟨e, he⟩ := hb
    obtain ⟨he', hd1⟩ := mem_boundary.1 he
    obtain ⟨he2, u, hu, heu⟩ := mem_edges.1 he'
    exact ⟨_, mem_boundary.2 ⟨(hedge _).2 ⟨u, hu, e, heu, he2, rfl⟩,
      (hdeg u hu e heu he2).trans hd1⟩⟩
  have hle := eulerChar_le (T := T')
    (fun a ha => by obtain ⟨u, hu, rfl⟩ := mem_image.1 ha; exact (hcard u u).trans (h3 u hu))
    (fun e' he' => by
      obtain ⟨u, hu, e, heu, he, rfl⟩ := (hedge e').1 he'
      exact (hdeg u hu e heu he).le.trans (hd e (mem_edges_of_subset hu he heu)))
    hconn
  rw [if_pos hb', eulerChar, hedges, hvertices, card_insert_of_notMem (by simp),
    card_image_of_injective _ (Option.some_injective α), card_image_of_injOn hfinj] at hle
  rw [eulerChar] at hχ
  omega

end Canon.TriangleSurface

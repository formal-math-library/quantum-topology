/-
The rings of glued discs in one complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.LiftWeights
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RingDisc

/-!
# Rings in one complex

The disc with a ring of a node goes into a common complex: its inner vertices stay apart from
those of the other nodes, the boundary goes along a map of the vertices.  If that map keeps the
two ends of every side of the boundary apart, weights off the boundary are known from their images.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.ringEmb`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.eq_of_push_ringEmb`, `exists_closedEdges_of_inner_eq_zero`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {W G N : Type*} [DecidableEq W] {M : List W} {σ : Finset (Option W ⊕ W)}

/-- The ring of a node in the common complex. -/
def ringEmb (π : W → G) (t : N) : Option W ⊕ W → (N × Option W) ⊕ G :=
  Sum.map (Prod.mk t) π

/-- A vertex of the boundary lies in triangles with its ring vertex and the ring vertex before. -/
theorem ring_neighbour (hσ : σ ∈ ringTriangles M) {u b : W} (hu : .inl (some u) ∈ σ)
    (hb : .inr b ∈ σ) : b = u ∨ (u, b) ∈ sidesFrom (M ++ M.take 1) := by
  obtain ⟨e, he, rfl | rfl | rfl⟩ := mem_ringTriangles.1 hσ <;> simp at hu hb
  · subst hu
    rcases hb with rfl | rfl
    exacts [.inl rfl, .inr he]
  · rcases hu with rfl | rfl <;> subst hb
    exacts [.inr he, .inl rfl]

/-- The centre sees no vertex of the boundary. -/
theorem inr_notMem_of_centre (hσ : σ ∈ ringTriangles M) (hc : .inl none ∈ σ) (b : W) :
    Sum.inr b ∉ σ := by
  obtain ⟨e, -, rfl | rfl | rfl⟩ := mem_ringTriangles.1 hσ <;> simp at hc ⊢

/-- The vertices of the boundary in a triangle lie on one side. -/
theorem exists_side_of_inr (hσ : σ ∈ ringTriangles M) :
    ∃ e ∈ sidesFrom (M ++ M.take 1), ∀ b, Sum.inr b ∈ σ → b = e.1 ∨ b = e.2 := by
  obtain ⟨e, he, rfl | rfl | rfl⟩ := mem_ringTriangles.1 hσ <;>
    exact ⟨e, he, fun b hb => by simp at hb; all_goals tauto⟩

/-- Distinct images of neighbours make the map into the complex injective on a triangle. -/
theorem injOn_ringEmb {π : W → G} (hne : ∀ e ∈ sidesFrom (M ++ M.take 1), π e.1 ≠ π e.2)
    (t : N) (hσ : σ ∈ ringTriangles M) : InjOn (ringEmb π t) σ := by
  rintro (a | a) ha (b | b) hb h <;> simp [ringEmb] at h
  · rw [h]
  · obtain ⟨e, he, h2⟩ := exists_side_of_inr hσ
    rcases h2 a ha with rfl | rfl <;> rcases h2 b hb with rfl | rfl
    exacts [rfl, absurd h (hne e he), absurd h.symm (hne e he), rfl]

/-- A triangle has three vertices. -/
theorem card_ringTriangle (hnd : M.Nodup) (hlen : 3 ≤ M.length) (hσ : σ ∈ ringTriangles M) :
    σ.card = 3 := by
  obtain ⟨e, he, hσ⟩ := mem_ringTriangles.1 hσ
  have hab := ne_of_mem_closedSides hnd hlen he
  rcases hσ with rfl | rfl | rfl <;>
    simp [hab, Finset.card_insert_of_notMem]

variable [Fintype W] [Fintype G] [Fintype N] [DecidableEq G] [DecidableEq N] {π : W → G}
  {z z' : Option W ⊕ W → ℝ}

omit [Fintype G] [Fintype N] in
/-- The weights at the inner vertices are read in the complex. -/
theorem push_ringEmb_inl (t : N) (z : Option W ⊕ W → ℝ) (o : Option W) :
    pushWeights (ringEmb π t) z (.inl (t, o)) = z (.inl o) := by
  rw [pushWeights_eval, Finset.sum_eq_single (Sum.inl o)]
  · simp [ringEmb]
  · intro v _ hv
    rcases v with v | v
    · simp [ringEmb, show v ≠ o from fun h => hv (h ▸ rfl)]
    · simp [ringEmb]
  · simp

omit [Fintype G] [Fintype N] in
/-- A node's weights vanish at the inner vertices of the others. -/
theorem push_ringEmb_inl_ne {t t' : N} (h : t' ≠ t) (z : Option W ⊕ W → ℝ) (o : Option W) :
    pushWeights (ringEmb π t) z (.inl (t', o)) = 0 := by
  rw [pushWeights_eval]
  refine Finset.sum_eq_zero fun v _ => ?_
  rcases v with v | v <;> simp [ringEmb, h.symm]

omit [Fintype G] [Fintype N] in
/-- **Weights off the boundary are known in the complex.** -/
theorem eq_of_push_ringEmb (hnd : M.Nodup)
    (hne : ∀ e ∈ sidesFrom (M ++ M.take 1), π e.1 ≠ π e.2) {t : N}
    (hz : z ∈ trianglesSpace ↑(ringTriangles M)) (hz' : z' ∈ trianglesSpace ↑(ringTriangles M))
    (hin : ∃ o, z (.inl o) ≠ 0) (h : pushWeights (ringEmb π t) z = pushWeights (ringEmb π t) z') :
    z = z' := by
  have hinl : ∀ o, z (.inl o) = z' (.inl o) := fun o => by
    rw [← push_ringEmb_inl (π := π) t z o, h, push_ringEmb_inl]
  obtain ⟨o, ho⟩ := hin
  obtain ⟨σ, hσ, hzσ⟩ := mem_iUnion₂.1 hz
  obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hz'
  have hoσ : Sum.inl o ∈ σ := by by_contra g; exact ho (hzσ.2.2 _ g)
  have hoτ : Sum.inl o ∈ τ := by by_contra g; exact ho ((hinl o).trans (hzτ.2.2 _ g))
  -- the boundary vertices of both triangles have distinct images
  have hsep : ∀ b c, (Sum.inr b ∈ σ ∨ Sum.inr b ∈ τ) → (Sum.inr c ∈ σ ∨ Sum.inr c ∈ τ) →
      π b = π c → b = c := by
    rcases o with _ | u
    · intro b c hb
      rcases hb with hb | hb
      exacts [absurd hb (inr_notMem_of_centre hσ hoσ b), absurd hb (inr_notMem_of_centre hτ hoτ b)]
    intro b c hb hc e
    have hb' : b = u ∨ (u, b) ∈ sidesFrom (M ++ M.take 1) :=
      hb.elim (ring_neighbour hσ hoσ) (ring_neighbour hτ hoτ)
    have hc' : c = u ∨ (u, c) ∈ sidesFrom (M ++ M.take 1) :=
      hc.elim (ring_neighbour hσ hoσ) (ring_neighbour hτ hoτ)
    rcases hb' with rfl | hb' <;> rcases hc' with rfl | hc'
    · rfl
    · exact absurd e (hne _ hc')
    · exact absurd e.symm (hne _ hb')
    · obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hb'
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hc'
      have hfst : ((sidesFrom (M ++ M.take 1)).map Prod.fst).Nodup := by
        rcases M with _ | ⟨w, r⟩
        · simp [sidesFrom]
        · rw [show (sidesFrom ((w :: r) ++ (w :: r).take 1)).map Prod.fst = w :: r by
            refine List.ext_getElem (by simp [sidesFrom]) fun i h1 h2 => ?_
            simp only [sidesFrom, List.getElem_map, List.getElem_zip]
            exact List.getElem_append_left h2]
          exact hnd
      exact (Prod.ext_iff.1 (List.inj_on_of_nodup_map hfst hb' hc' rfl)).2
  funext v
  rcases v with o' | b
  · exact hinl o'
  · have read : ∀ {y : Option W ⊕ W → ℝ}, (∀ c, y (.inr c) ≠ 0 → Sum.inr c ∈ σ ∨ Sum.inr c ∈ τ) →
        (Sum.inr b ∈ σ ∨ Sum.inr b ∈ τ) →
          pushWeights (ringEmb π t) y (.inr (π b)) = y (.inr b) := fun {y} hy hb => by
      rw [pushWeights_eval, Finset.sum_eq_single (Sum.inr b)]
      · simp [ringEmb]
      · intro v _ hv
        rcases v with v | c
        · simp [ringEmb]
        · by_cases hc : y (.inr c) = 0
          · simp [hc]
          · have : π c ≠ π b := fun e => hv (by rw [hsep c b (hy c hc) hb e])
            simp [ringEmb, this]
      · simp
    have hy : ∀ c, z (.inr c) ≠ 0 → Sum.inr c ∈ σ ∨ Sum.inr c ∈ τ := fun c hc =>
      .inl (by by_contra g; exact hc (hzσ.2.2 _ g))
    have hy' : ∀ c, z' (.inr c) ≠ 0 → Sum.inr c ∈ σ ∨ Sum.inr c ∈ τ := fun c hc =>
      .inr (by by_contra g; exact hc (hzτ.2.2 _ g))
    by_cases hb : Sum.inr b ∈ σ ∨ Sum.inr b ∈ τ
    · rw [← read hy hb, ← read hy' hb, h]
    · push Not at hb
      rw [hzσ.2.2 _ hb.1, hzτ.2.2 _ hb.2]

/-- **Weights without inner vertices lie on the boundary.** -/
theorem exists_closedEdges_of_inner_eq_zero (hz : z ∈ trianglesSpace ↑(ringTriangles M))
    (hin : ∀ o, z (.inl o) = 0) :
    ∃ y ∈ trianglesSpace (closedEdges M), z = Sum.elim (0 : Option W → ℝ) y := by
  obtain ⟨σ, hσ, hzσ⟩ := mem_iUnion₂.1 hz
  obtain ⟨e, he, hside⟩ := exists_side_of_inr hσ
  refine ⟨fun w => z (.inr w), mem_trianglesSpace_closedEdges.2 ⟨e, he, fun w => hzσ.1 _, ?_,
    fun w hw => hzσ.2.2 _ fun g => hw (by simpa using hside w g)⟩, ?_⟩
  · have := hzσ.2.1
    simpa [Fintype.sum_sum_type, hin] using this
  · funext v
    rcases v with o | w
    exacts [hin o, rfl]

end LowDimensionalTopology.Tower.Bundle

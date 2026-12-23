/-
The signed count of a side labelling depends only on the cyclically ordered corners and labels.
-/
import Canon.Lemmas.Surface.SignedAdjacency.Flip

/-!
# Invariance of the signed count

A bijection of the sides of two families of triangles which commutes with the passage to the next
side of a triangle and preserves the labels changes neither the labels that stand for a label nor
the signed count `Surface.signedCount`.  A renaming of the labels renames the count.

* `Surface.signedCount_eq_of_sideEquiv`, `Surface.existsUnique_iff_of_sideEquiv`.
* `Surface.signedCount_comp`: renaming.
-/

namespace Surface

variable {F F' E E' : Type*} {side : F → Fin 3 → E} {side' : F' → Fin 3 → E}
  (ε : F × Fin 3 ≃ F' × Fin 3)
  (hrot : ∀ c, ε (c.1, c.2 + 1) = ((ε c).1, (ε c).2 + 1))
  (hside : ∀ c, side' (ε c).1 (ε c).2 = side c.1 c.2)

include hside in
/-- Matching sides carry the same labels equally often. -/
theorem existsUnique_iff_of_sideEquiv (i : E) :
    (∃! c : F × Fin 3, side c.1 c.2 = i) ↔ ∃! c : F' × Fin 3, side' c.1 c.2 = i := by
  rw [← ε.existsUnique_congr_right (q := fun c => side' c.1 c.2 = i)]
  simp only [hside]

include hrot hside in
/-- Matching sides have matching next sides and next but one sides. -/
theorem side_next_of_sideEquiv (c : F × Fin 3) :
    side' (ε c).1 ((ε c).2 + 1) = side c.1 (c.2 + 1) ∧
      side' (ε c).1 ((ε c).2 + 2) = side c.1 (c.2 + 2) := by
  have h1 := hside (c.1, c.2 + 1)
  have h2 := hside (c.1, c.2 + 1 + 1)
  rw [hrot] at h1
  rw [hrot (c.1, c.2 + 1), hrot] at h2
  simp only [fin_three_add_one_add_one] at h2
  exact ⟨h1, h2⟩

variable [Fintype F] [Fintype F'] [DecidableEq E]

include hrot hside in
/-- Matching labellings have the same corners. -/
theorem skewAdjacency_eq_of_sideEquiv : skewAdjacency side' = skewAdjacency side := by
  ext i j
  simp only [skewAdjacency, Matrix.of_apply, ← Fintype.sum_prod_type']
  rw [← ε.sum_comp]
  simp only [hside, (side_next_of_sideEquiv ε hrot hside _).1]

include hrot hside in
/-- Matching labellings have the same representing labels. -/
theorem enclosingEdges_eq_of_sideEquiv (i : E) :
    enclosingEdges side' i = enclosingEdges side i := by
  ext e
  have h := side_next_of_sideEquiv ε hrot hside
  simp only [mem_enclosingEdges]
  refine or_congr ⟨fun ⟨f', k', a, b, c⟩ => ?_, fun ⟨f, k, a, b, c⟩ => ?_⟩
    (and_congr_left' ⟨fun H f k a => ?_, fun H f' k' a => ?_⟩)
  · refine ⟨(ε.symm (f', k')).1, (ε.symm (f', k')).2, ?_⟩
    rw [← hside, ← (h (ε.symm (f', k'))).1, ← (h (ε.symm (f', k'))).2, ε.apply_symm_apply]
    exact ⟨a, b, c⟩
  · exact ⟨(ε (f, k)).1, (ε (f, k)).2, (hside (f, k)).trans a, ((h (f, k)).1).trans b,
      ((h (f, k)).2).trans c⟩
  · rw [← (h (f, k)).1]
    exact H _ _ ((hside (f, k)).trans a)
  · intro b
    obtain ⟨c, hc⟩ := ε.surjective (f', k')
    refine H c.1 c.2 ?_ ?_
    · rw [← hside, hc]
      exact a
    · rw [← (h c).1, hc]
      exact b

include hrot hside in
/-- Matching labellings have the same signed count. -/
theorem signedCount_eq_of_sideEquiv : signedCount side' = signedCount side := by
  ext i j
  simp only [signedCount, Matrix.of_apply, enclosingEdges_eq_of_sideEquiv ε hrot hside,
    skewAdjacency_eq_of_sideEquiv ε hrot hside]

/-- A renaming of the labels renames the signed count. -/
theorem signedCount_comp [DecidableEq E'] (σ : E ≃ E') (i j : E) :
    signedCount (fun f k => σ (side f k)) (σ i) (σ j) = signedCount side i j := by
  have hQ : ∀ a b, skewAdjacency (fun f k => σ (side f k)) (σ a) (σ b) = skewAdjacency side a b :=
    fun a b => by simp [skewAdjacency]
  have hen : ∀ a, enclosingEdges (fun f k => σ (side f k)) (σ a)
      = (enclosingEdges side a).map σ.toEmbedding := by
    intro a
    ext e
    obtain ⟨e, rfl⟩ := σ.surjective e
    simp [mem_enclosingEdges]
  simp only [signedCount, Matrix.of_apply, hen, Finset.sum_map, Equiv.coe_toEmbedding, hQ]

end Surface

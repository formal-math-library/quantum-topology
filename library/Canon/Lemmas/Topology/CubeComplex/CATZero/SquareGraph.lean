/-
The square graph of a nonpositively curved cube complex.
-/
import Canon.Lemmas.CubeComplex.SquareGraph.Basic
import Canon.Lemmas.Topology.CubeComplex.Development

/-!
# The square graph of a nonpositively curved cube complex

The vertices are the `0`-cubes and the oriented edges the ends. In a nonpositively curved complex
two adjacent ends lie at one corner of exactly one square, so the side after an end is well
defined, and the flag condition is the cube condition.

## Main definition

* `CubeComplex.squareGraph`
-/

noncomputable section

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- Different `0`-cubes give different points. -/
theorem vertexPoint_injective : Function.Injective K.vertexPoint := fun v w h => by
  simpa using K.eq_of_interior_eq (x := fun i => i.elim0) (y := fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) h

/-- The vertex at which an end starts. -/
def originVertex (a : K.End) : K.cell 0 :=
  (K.exists_vertexPoint_eq a.1 fun _ => a.2).choose

/-- The point of the vertex at which an end starts. -/
theorem vertexPoint_originVertex (a : K.End) : K.vertexPoint (K.originVertex a) = a.origin :=
  (K.exists_vertexPoint_eq a.1 fun _ => a.2).choose_spec

/-- Ends start at one vertex exactly when they start at one point. -/
theorem originVertex_eq_iff {a b : K.End} :
    K.originVertex a = K.originVertex b ↔ a.origin = b.origin := by
  rw [← K.vertexPoint_injective.eq_iff, vertexPoint_originVertex, vertexPoint_originVertex]

/-- Adjacent ends are two sides at a corner of a square. -/
theorem Adjacent.exists_sides {K : CubeComplex X} {a b : K.End} (h : K.Adjacent a b) :
    ∃ (e : K.cell 2) (c : Fin 2 → Bool) (i j : Fin 2), i ≠ j ∧ K.side e c i = a ∧
      K.side e c j = b := by
  obtain ⟨hne, e, c, hc⟩ := h
  rw [endsAt_eq_range] at hc
  obtain ⟨i, hi⟩ : a ∈ Set.range (K.side e c) := hc ▸ Set.mem_insert a {b}
  obtain ⟨j, hj⟩ : b ∈ Set.range (K.side e c) := hc ▸ Set.mem_insert_of_mem a rfl
  exact ⟨e, c, i, j, fun hij => hne (by rw [← hi, ← hj, hij]), hi, hj⟩

/-- The side after `a` in the square of two adjacent ends `a`, `b`; `b` for other ends. -/
def slide (a b : K.End) : K.End :=
  open scoped Classical in
  if h : ∃ (e : K.cell 2) (c : Fin 2 → Bool) (i j : Fin 2), i ≠ j ∧ K.side e c i = a ∧
      K.side e c j = b then
    K.side h.choose
      (Function.update h.choose_spec.choose h.choose_spec.choose_spec.choose
        (!h.choose_spec.choose h.choose_spec.choose_spec.choose))
      h.choose_spec.choose_spec.choose_spec.choose
  else b

variable {K}

/-- The side after `a` read in a square. -/
theorem slide_square (hK : K.IsNonpositivelyCurved) (e : K.cell 2) (c : Fin 2 → Bool)
    {i j : Fin 2} (hij : i ≠ j) :
    K.slide (K.side e c i) (K.side e c j) = K.side e (Function.update c i (!c i)) j := by
  have hex : ∃ (e' : K.cell 2) (c' : Fin 2 → Bool) (i' j' : Fin 2), i' ≠ j' ∧
      K.side e' c' i' = K.side e c i ∧ K.side e' c' j' = K.side e c j :=
    ⟨e, c, i, j, hij, rfl, rfl⟩
  rw [slide, dif_pos hex]
  obtain ⟨hij', hi, hj⟩ := hex.choose_spec.choose_spec.choose_spec.choose_spec
  generalize hex.choose_spec.choose_spec.choose_spec.choose = j' at hij' hj ⊢
  generalize hex.choose_spec.choose_spec.choose = i' at hij' hi ⊢
  generalize hex.choose_spec.choose = c' at hi hj ⊢
  generalize hex.choose = e' at hi hj ⊢
  obtain ⟨rfl, rfl⟩ : e' = e ∧ c' = c := by
    refine hK.2.1 1 e' e c' c ?_
    rw [endsAt_eq_range, endsAt_eq_range]
    ext x
    constructor <;> rintro ⟨k, rfl⟩
    · obtain rfl | rfl : k = i' ∨ k = j' := by omega
      · exact ⟨i, hi.symm⟩
      · exact ⟨j, hj.symm⟩
    · obtain rfl | rfl : k = i ∨ k = j := by omega
      · exact ⟨i', hi⟩
      · exact ⟨j', hj⟩
  rw [Labelling.side_injective hK e' c' hi, Labelling.side_injective hK e' c' hj]

/-- The side after `a` read in any cube. -/
theorem slide_side (hK : K.IsNonpositivelyCurved) {n : ℕ} (e : K.cell n) (c : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) :
    K.slide (K.side e c i) (K.side e c j) = K.side e (Function.update c i (!c i)) j := by
  obtain ⟨e', c', k, l, hkl, hj, hi, h⟩ := K.exists_square e c hij.symm
  rw [hi, hj, h, slide_square hK e' c' hkl.symm]

/-- The square graph of a nonpositively curved cube complex. -/
def squareGraph (hK : K.IsNonpositivelyCurved) : SquareGraph (K.cell 0) K.End where
  origin := K.originVertex
  rev := End.reverse
  rev_rev a := by simp [End.reverse]
  Adj := K.Adjacent
  slide := K.slide
  adj_symm h := ⟨h.1.symm, h.2.choose, h.2.choose_spec.choose,
    h.2.choose_spec.choose_spec.trans (Set.pair_comm _ _)⟩
  adj_ne h := h.1
  adj_origin h := by
    obtain ⟨e, c, i, j, -, rfl, rfl⟩ := Adjacent.exists_sides h
    rw [originVertex_eq_iff, origin_side, origin_side]
  slide_origin h := by
    obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := Adjacent.exists_sides h
    rw [originVertex_eq_iff, slide_side hK e c hij, origin_side, origin_reverse_side]
  slide_target h := by
    obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := Adjacent.exists_sides h
    rw [originVertex_eq_iff, slide_side hK e c hij, slide_side hK e c hij.symm,
      origin_reverse_side, origin_reverse_side, Function.update_of_ne hij.symm,
      Function.update_of_ne hij, Function.update_comm hij]
  adj_rev_slide h := by
    obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := Adjacent.exists_sides h
    rw [slide_side hK e c hij, ← side_update]
    exact Labelling.adjacent_side hK e _ hij
  slide_rev_slide h := by
    obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := Adjacent.exists_sides h
    rw [slide_side hK e c hij, ← side_update, slide_side hK e _ hij]
    simp
  slide_slide_rev h := by
    obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := Adjacent.exists_sides h
    rw [slide_side hK e c hij.symm, ← side_update, slide_side hK e c hij, ← side_update,
      slide_side hK e _ hij.symm, Function.update_of_ne hij.symm, Function.update_of_ne hij,
      Function.update_comm hij]
  cube {a b c} hab hac hbc := by
    classical
    obtain ⟨n, e, d, hd⟩ := hK.2.2 {a, b, c} (Finset.insert_nonempty _ _) (by
      have hba := hab.1.symm
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | assumption
          | exact ⟨hne, hab.2.choose, hab.2.choose_spec.choose,
              hab.2.choose_spec.choose_spec.trans (Set.pair_comm _ _)⟩
          | exact ⟨hne, hac.2.choose, hac.2.choose_spec.choose,
              hac.2.choose_spec.choose_spec.trans (Set.pair_comm _ _)⟩
          | exact ⟨hne, hbc.2.choose, hbc.2.choose_spec.choose,
              hbc.2.choose_spec.choose_spec.trans (Set.pair_comm _ _)⟩)
    rw [endsAt_eq_range] at hd
    obtain ⟨i, rfl⟩ : a ∈ Set.range (K.side e d) := by simp [hd]
    obtain ⟨j, rfl⟩ : b ∈ Set.range (K.side e d) := by simp [hd]
    obtain ⟨k, rfl⟩ : c ∈ Set.range (K.side e d) := by simp [hd]
    have hij : i ≠ j := fun h => hab.1 (congrArg _ h)
    have hik : i ≠ k := fun h => hac.1 (congrArg _ h)
    have hjk : j ≠ k := fun h => hbc.1 (congrArg _ h)
    rw [slide_side hK e d hij, slide_side hK e d hik, slide_side hK e d hij.symm,
      slide_side hK e d hjk, slide_side hK e _ hjk, slide_side hK e _ hik,
      Function.update_of_ne hij, Function.update_of_ne hij.symm]
    exact ⟨Labelling.adjacent_side hK e _ hjk, by rw [Function.update_comm hij]⟩

end CubeComplex

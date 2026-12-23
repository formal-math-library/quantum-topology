/-
The boundary of an abstract simplicial complex under a bijection of the vertex sets.
-/
import Canon.Lemmas.SimplicialComplex.ChainReorder
import Canon.Lemmas.SimplicialComplex.RelativeChains

/-!
# The boundary under a bijection of the vertex sets

A bijection `e : V ≃ W` between the vertex sets of two abstract simplicial complexes `A` and
`B` which carries the simplices of `A` exactly to those of `B` carries the boundary of `A` in
dimension `n` (`AbstractSimplicialComplex.boundary`) exactly to the boundary of `B`, and the
`q`-simplices of `A` bijectively to those of `B`.

## Main results

* `AbstractSimplicialComplex.mem_boundary_iff_map_mem`: the boundaries correspond.
* `AbstractSimplicialComplex.boundary_eq_bot_of_equiv`: if `A` has no boundary, neither has
  `B`.
* `AbstractSimplicialComplex.Simplex.mapEquiv`: the bijection between the `q`-simplices.
-/

universe u w

open Finset

namespace AbstractSimplicialComplex

variable {V : Type u} {W : Type w} {A : AbstractSimplicialComplex V}
  {B : AbstractSimplicialComplex W} (e : V ≃ W)
  (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ B)

include h in
/-- The image of a simplex of the boundary of `A` is a simplex of the boundary of `B`. -/
theorem map_mem_boundary {n : ℕ} {s : Finset V} (hs : s ∈ A.boundary n) :
    s.map e.toEmbedding ∈ B.boundary n := by
  obtain ⟨hsA, t, ht, hst, htc, u, ⟨hu, htu, huc⟩, huniq⟩ := hs
  refine ⟨(h s).1 hsA, t.map e.toEmbedding, (h t).1 ht, map_subset_map.2 hst,
    by rw [card_map, htc], u.map e.toEmbedding,
    ⟨(h u).1 hu, map_subset_map.2 htu, by rw [card_map, huc]⟩, fun u' hu' => ?_⟩
  have hid : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl W :=
    Function.Embedding.ext fun x => e.apply_symm_apply x
  have hu'' : (u'.map e.symm.toEmbedding).map e.toEmbedding = u' := by
    rw [map_map, hid, map_refl]
  have key := huniq (u'.map e.symm.toEmbedding)
    ⟨(h _).2 (hu''.symm ▸ hu'.1), map_subset_map.1 (hu''.symm ▸ hu'.2.1),
      by rw [card_map, hu'.2.2]⟩
  rw [← hu'', key]

include h in
/-- A simplex lies in the boundary of `A` exactly when its image lies in the boundary of
`B`. -/
theorem mem_boundary_iff_map_mem (n : ℕ) (s : Finset V) :
    s ∈ A.boundary n ↔ s.map e.toEmbedding ∈ B.boundary n := by
  refine ⟨map_mem_boundary e h, fun hs => ?_⟩
  have hid : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl V :=
    Function.Embedding.ext fun x => e.symm_apply_apply x
  have key := map_mem_boundary e.symm (fun t => by
    have hid' : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl W :=
      Function.Embedding.ext fun x => e.apply_symm_apply x
    rw [h, map_map, hid', map_refl]) hs
  rwa [map_map, hid, map_refl] at key

include h in
/-- If `A` has no boundary in dimension `n`, neither has `B`. -/
theorem boundary_eq_bot_of_equiv {n : ℕ} (hA : A.boundary n = ⊥) : B.boundary n = ⊥ := by
  refine le_bot_iff.1 fun t ht => ?_
  have hid : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl W :=
    Function.Embedding.ext fun x => e.apply_symm_apply x
  have ht' : (t.map e.symm.toEmbedding).map e.toEmbedding ∈ B.boundary n := by
    rwa [map_map, hid, map_refl]
  have := (mem_boundary_iff_map_mem e h n _).2 ht'
  rw [hA] at this
  exact absurd this (by exact fun h0 => h0)

/-- The bijection between the `q`-simplices of `A` and of `B` induced by a bijection of the
vertex sets which carries the simplices of `A` exactly to the simplices of `B`. -/
def Simplex.mapEquiv (q : ℕ) : A.Simplex q ≃ B.Simplex q where
  toFun s := s.map e h
  invFun t := t.map e.symm (mem_iff_map_symm_mem e h)
  left_inv s := s.map_symm_map e h
  right_inv t := by
    refine Simplex.ext ?_
    change (t.vertices.map e.symm.toEmbedding).map e.toEmbedding = t.vertices
    have hid : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl W :=
      Function.Embedding.ext fun x => e.apply_symm_apply x
    rw [map_map, hid, map_refl]

end AbstractSimplicialComplex

/-
The degree of a trivalent graph in the two settings.
-/
import Canon.Jacobi.Truncation
import Canon.Topology.Knot.FiniteType.JacobiDegree

/-!
# The degree of trivalent graphs

A graph without legs of `Jacobi.Diagram` is a uni-trivalent graph in the sense of
`UniTrivalentGraph`.  Its degree there, half the number of its vertices, is the degree by which
`Jacobi.Space.degreePart` grades the space of trivalent graphs.

## Main definitions

* `SharedLemmasB.TrivalentDegrees.toGraph`: the uni-trivalent graph.

## Main results

* `SharedLemmasB.TrivalentDegrees.degreePart_eq`
-/

open Jacobi

namespace SharedLemmasB.TrivalentDegrees

variable {n : ℕ} (α : Type*) (D : Diagram (Fin n) Empty)

/-- A graph without legs as a uni-trivalent graph on `α` which has no vertex on `α`. -/
def toGraph : UniTrivalentGraph α where
  HalfEdge := HalfEdge (Fin n) Empty
  pair := D.pair
  pair_pair := D.pair_pair
  pair_ne := D.pair_ne
  rot := Sum.map (fun p => (p.1, p.2 + 1)) id
  rot_rot_rot := by
    rintro (⟨v, i⟩ | l)
    · exact congrArg (fun i => Sum.inl (v, i)) ((by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) i)
    · exact l.elim
  foot _ := none
  rot_eq_of_foot _ _ h := nomatch h
  foot_injective _ _ _ h := nomatch h

/-- The graph has the vertices of the diagram. -/
theorem card_vertexFinset : (toGraph α D).vertexFinset.card = n := by
  let f (h : HalfEdge (Fin n) Empty) : Finset (HalfEdge (Fin n) Empty) :=
    {h, Sum.map (fun p => (p.1, p.2 + 1)) id h,
      Sum.map (fun p => (p.1, p.2 + 1)) id (Sum.map (fun p => (p.1, p.2 + 1)) id h)}
  have hf : ∀ (v : Fin n) (i : Fin 3), f (Sum.inl (v, i)) = f (Sum.inl (v, 0)) := fun v i => by
    ext x
    fin_cases i <;> simp [f] <;> tauto
  have h := Finset.card_bij (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image f)
    (fun v _ => f (Sum.inl (v, 0))) (fun v _ => Finset.mem_image_of_mem f (Finset.mem_univ _))
    (fun v _ w _ h => by
      have hv : (Sum.inl (v, 0) : HalfEdge (Fin n) Empty) ∈ f (Sum.inl (w, 0)) :=
        h ▸ Finset.mem_insert_self _ _
      simpa [f] using hv)
    fun s hs => by
      obtain ⟨⟨v, i⟩ | l, -, rfl⟩ := Finset.mem_image.1 hs
      · exact ⟨v, Finset.mem_univ v, (hf v i).symm⟩
      · exact l.elim
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

include D in
/-- A graph without legs has an even number of vertices. -/
theorem even_card : Even n := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.pair) (Equiv.ext fun x => D.pair_pair x)
  rw [Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (D.pair_ne x), Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_empty] at h
  rw [Nat.even_iff]
  omega

/-- **The part of degree `d` is spanned by the graphs of degree `d`.** -/
theorem degreePart_eq (R : Type*) [CommRing R] (d : ℕ) :
    Space.degreePart R d = Submodule.span R
      {x | ∃ (n : ℕ) (D : Diagram (Fin n) Empty), (toGraph α D).diagramDegree = d ∧
        Space.of R n D = x} := by
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨D, rfl⟩
    exact ⟨2 * d, D, by rw [UniTrivalentGraph.diagramDegree, card_vertexFinset]; omega, rfl⟩
  · rintro ⟨n, D, h, rfl⟩
    rw [UniTrivalentGraph.diagramDegree, card_vertexFinset] at h
    obtain ⟨m, hm⟩ := even_card D
    obtain rfl : n = 2 * d := by omega
    exact ⟨D, rfl⟩

end SharedLemmasB.TrivalentDegrees

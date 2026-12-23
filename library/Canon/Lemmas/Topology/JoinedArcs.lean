/-
Arcs continued at both ends join the new ends.
-/
import Canon.Lemmas.Topology.FiniteClosedPieces
import Canon.Lemmas.Topology.JoinedEnds

/-!
# Arcs continued at their ends

Disjoint arcs which are continued at both ends by disjoint pieces join the ends of these pieces as
the arcs join theirs.

## Main results

* `Topology.joinsEnds_of_isPreconnected`: one arc.
* `Topology.joinsEnds_iUnion`: arcs continued at both ends.
-/

open Set Function

namespace Topology

/-- A connected set joins the two points which it contains. -/
theorem joinsEnds_of_isPreconnected {Y ι : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) {e : ι → Y} {f : ι → ι} {a : ι} (he : range e = {e a, e (f a)})
    (ha : e a ∈ S) (hfa : e (f a) ∈ S) : JoinsEnds S e f := fun x hx => ⟨a, by
  rw [hS.connectedComponentIn hx, he]
  exact inter_eq_right.2 (insert_subset ha (singleton_subset_iff.2 hfa))⟩

/-- **Arcs with whiskers.**  Finitely many disjoint arcs `A z`, each counted once for each of its
ends `z` and `f z`, are continued at these ends by disjoint pieces `W z` up to the points `e z`.
Then the union joins the point `e z` to `e (f z)`. -/
theorem joinsEnds_iUnion {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι] {f : ι → ι}
    (hf : Involutive f) {A W : ι → Set Y} {e : ι → Y}
    (hA : ∀ z, IsCompact (A z) ∧ IsPreconnected (A z))
    (hW : ∀ z, IsCompact (W z) ∧ IsPreconnected (W z)) (hAf : ∀ z, A (f z) = A z)
    (hAW : ∀ z, (A z ∩ W z).Nonempty) (he : ∀ z, e z ∈ W z)
    (hd : ∀ z z', z' ≠ z → z' ≠ f z → Disjoint (A z) (A z') ∧ Disjoint (A z) (W z'))
    (hWd : Pairwise (Disjoint on W)) : JoinsEnds (⋃ z, (A z ∪ W z)) e f := by
  let B : ι → Set Y := fun z => A z ∪ W z ∪ W (f z)
  have hB : ⋃₀ range B = ⋃ z, (A z ∪ W z) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨_, ⟨z, rfl⟩, h | h⟩
      · exact mem_iUnion.2 ⟨z, h⟩
      · exact mem_iUnion.2 ⟨f z, Or.inr h⟩
    · intro x hx
      obtain ⟨z, h⟩ := mem_iUnion.1 hx
      exact ⟨B z, ⟨z, rfl⟩, Or.inl h⟩
  have hBf : ∀ z, B (f z) = B z := fun z => by
    simp only [B, hf z, hAf, union_right_comm]
  have hBd : ∀ z z', z' ≠ z → z' ≠ f z → Disjoint (B z) (B z') := fun z z' h1 h2 => by
    have h3 : f z' ≠ z := fun h => h2 (by rw [← h, hf])
    have h4 : f z' ≠ f z := hf.injective.ne h1
    have h5 : Disjoint (A z') (W (f z)) := (hd z' _ h2.symm h4.symm).2
    simp only [B, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨⟨⟨(hd z z' h1 h2).1, (hd z' z h1.symm h3.symm).2.symm⟩, h5.symm⟩,
      ⟨(hd z z' h1 h2).2, hWd h1.symm⟩, hWd h2.symm⟩, ⟨(hd z _ h3 h4).2, hWd h3.symm⟩,
      hWd h4.symm⟩
  intro x hx
  rw [← hB] at hx ⊢
  obtain ⟨_, ⟨z, rfl⟩, hxz⟩ := hx
  refine ⟨z, ?_⟩
  rw [(finite_range B).connectedComponentIn_sUnion (A := B z) ?_ ?_ ?_ ⟨z, rfl⟩ hxz]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hz', z', rfl⟩
      by_contra h
      have h1 : z' ≠ z := fun h' => h (Or.inl (by rw [h']))
      have h2 : z' ≠ f z := fun h' => h (Or.inr (by rw [h']; rfl))
      exact disjoint_left.1 (hBd z z' h1 h2) hz' (Or.inl (Or.inr (he z')))
    · rintro _ (rfl | rfl)
      · exact ⟨Or.inl (Or.inr (he z)), z, rfl⟩
      · exact ⟨Or.inr (he _), f z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact (((hA z).1.union (hW z).1).union (hW _).1).isClosed
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, hp, hp'⟩ := hAW z
    obtain ⟨q, hq, hq'⟩ := hAW (f z)
    exact ((hA z).2.union p hp hp' (hW z).2).union q (Or.inl (hAf z ▸ hq)) hq' (hW _).2
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    exact hBd z z' (fun h' => h (by rw [h'])) fun h' => h (by rw [h', hBf])

end Topology

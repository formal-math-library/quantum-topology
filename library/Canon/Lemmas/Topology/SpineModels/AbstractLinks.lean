/-
Realised complexes given by lists of simplices.
-/
import Canon.Lemmas.SimplicialComplex.ExchangeTest
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# Combinatorial manifolds from lists of simplices

A complex whose faces are the nonempty sets of labels in one of finitely many lists is a
combinatorial manifold with boundary when exchanges reduce the links of its vertices to simplices
and boundaries of simplices. A computer can check all conditions.

## Main results

* `SpineModels.isCombinatorialManifoldWithBoundary_realise`
-/

open Geometry PreAbstractSimplicialComplex

namespace SpineModels

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : PreAbstractSimplicialComplex ι} {n N : ℕ}

/-- **Manifolds from lists of simplices.** -/
theorem isCombinatorialManifoldWithBoundary_realise (e : ι ≃ Fin N) {Q : List (List ℕ)}
    (hP : ∀ a, a ∈ P.faces ↔ a.Nonempty ∧ ∃ q ∈ Q, ∀ i ∈ a, (e i : ℕ) ∈ q)
    (hQ : ∀ q ∈ Q, ∀ m ∈ q, m < N)
    (h : ∀ v < N, linkAt v (Q.map fun q => join (q.map (2 ^ ·))) = [] ∨
      isStandard n (reduce (linkAt v (Q.map fun q => join (q.map (2 ^ ·)))))) :
    (realise P).IsCombinatorialManifoldWithBoundary (n + 1) := by
  let φ : ℕ → ι → ℝ := fun m => if hm : m < N then corner (e.symm ⟨m, hm⟩) else 0
  have hφ : ∀ i, φ (e i) = corner i := fun i => by simp [φ]
  have hlt : ∀ t ∈ Q.map fun q => join (q.map (2 ^ ·)), ∀ x ∈ places t, x < N := fun t ht x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    rw [places_join_two_pow, List.mem_toFinset] at hx
    exact hQ q hq x hx
  have himg : ∀ a : Finset ι, (a.image fun i => (e i : ℕ)).image φ = a.image corner := fun a => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => hφ i
  refine isCombinatorialManifoldWithBoundary_of_reduce (φ := φ) (fun x hx y hy hxy => ?_) hlt
    (Set.ext fun s => ⟨fun hs => ?_, ?_⟩) h
  · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
    obtain rfl : (e i : ℕ) = x := congrArg Fin.val hi
    obtain rfl : (e j : ℕ) = y := congrArg Fin.val hj
    rw [hφ, hφ] at hxy
    rw [corner_injective hxy]
  · obtain ⟨a, ha, rfl⟩ := mem_faces_realise_iff.1 hs
    obtain ⟨hne, q, hq, haq⟩ := (hP a).1 ha
    refine ⟨_, ⟨hne.image _, _, List.mem_map_of_mem hq, ?_⟩, himg a⟩
    rw [places_join_two_pow]
    exact Finset.image_subset_iff.2 fun i hi => List.mem_toFinset.2 (haq i hi)
  · rintro ⟨u, ⟨hne, t, ht, hu⟩, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a : Finset ι, (a.image fun i => (e i : ℕ)) = u := by
      refine ⟨Finset.univ.filter fun i => (e i : ℕ) ∈ u, Finset.ext fun x => ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ?_⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hlt t ht x (hu hx)⟩
      obtain rfl : (e i : ℕ) = x := congrArg Fin.val hi
      exact ⟨i, hx, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    rw [places_join_two_pow] at hu
    show (a.image fun i => (e i : ℕ)).image φ ∈ (realise P).faces
    rw [himg, image_corner_mem_faces_iff, hP]
    exact ⟨Finset.image_nonempty.1 hne, q, hq, fun i hi =>
      List.mem_toFinset.1 (hu (Finset.mem_image_of_mem _ hi))⟩

end SpineModels

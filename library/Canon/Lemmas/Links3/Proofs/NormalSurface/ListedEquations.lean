import Canon.Lemmas.Links3.Proofs.NormalSurface.ListedCone
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Admissible

/-!
# The listed matching equations and the normal cone

The test `Canon.Complexity.NormalDisc.check` lists the matching equations of a list of tetrahedra,
each by two tetrahedra with a common face and a corner of that face, and gives the coefficient of a
disc type in an equation. These equations, for the tetrahedra of a complex, cut out the official
cone `NormalSurface.hakenCone` from the vectors without negative entries.

## Main results

* `mem_hakenCone_iff_equations`: the official cone by the listed equations.
-/

namespace Published3.Links.ListedEquations

open Canon.Complexity.NormalDisc NormalSurface ListedCone

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}

/-- Tetrahedra with the same list of vertices are equal. -/
theorem tet_injective : Function.Injective (tet (K := K)) := fun s s' h => Subtype.ext <| by
  rw [← toFinset_vertices_tet s, h, toFinset_vertices_tet]

variable [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]

/-- The official number of arcs, as a sum over all disc types. -/
theorem arcCount_eq_sum (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) {F : List (Fin n)} {a : Fin n} (ha : a ∈ F) :
    arcCount K x s F.toFinset a =
      ∑ i, if (discType i).1 = tet s ∧ leavesArc (discType i).2 F a then x i else 0 := by
  have hs : ∀ k, (discType (s, k)).1 = tet s := fun _ => rfl
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [arcCount, ListedCone.leavesArc_iff ha, toFinset_discType, hs]
  · intro t _ ht
    exact Finset.sum_eq_zero fun k _ => if_neg fun h => ht (tet_injective h.1)
  · simp

/-- The value of an equation is the difference of the numbers of arcs. -/
theorem sum_rowEntry (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ)
    (s s' : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) {F : List (Fin n)} {a : Fin n}
    (ha : a ∈ F) :
    ∑ i, (rowEntry ((tet s, tet s'), F, a) (discType i) : ℝ) * x i =
      arcCount K x s F.toFinset a - arcCount K x s' F.toFinset a := by
  rw [arcCount_eq_sum x s ha, arcCount_eq_sum x s' ha, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rowEntry, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
  push_cast
  rw [sub_mul, ite_mul, ite_mul, one_mul, zero_mul]

/-- **The normal cone by the listed equations.** Let `l` list the tetrahedra of a complex. A vector
of numbers of discs is in the official cone exactly when it has no negative entry and solves the
listed equations, where `rowEntry r t` is the coefficient of the disc type `t` in the equation
`r`. -/
theorem mem_hakenCone_iff_equations {l : List (Tet (Fin n))}
    (hl : ∀ q, q ∈ l ↔ ∃ s, tet (K := K) s = q)
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ) :
    x ∈ hakenCone K ↔ (∀ i, 0 ≤ x i) ∧ ∀ r : Equation (Fin n), r ∈ equations l →
      ∑ i, (rowEntry r (discType i) : ℝ) * x i = 0 := by
  refine and_congr_right fun _ => ⟨fun h r hr => ?_, fun h s s' F hF hs hs' a ha => ?_⟩
  · obtain ⟨⟨q, q'⟩, F, a⟩ := r
    obtain ⟨hq, hq', hF, hF', ha⟩ := mem_equations.1 hr
    obtain ⟨s, rfl⟩ := (hl q).1 hq
    obtain ⟨s', rfl⟩ := (hl q').1 hq'
    obtain ⟨h3, hs⟩ := exists_mem_faces_iff.1 ⟨F, hF, rfl⟩
    rw [sum_rowEntry x s s' ha, sub_eq_zero]
    exact h s s' _ h3 hs (hF'.trans_eq (toFinset_vertices_tet s')) a (List.mem_toFinset.2 ha)
  · obtain ⟨F, hFs, rfl⟩ := exists_mem_faces_iff.2 ⟨hF, hs⟩
    rw [List.mem_toFinset] at ha
    rw [← sub_eq_zero, ← sum_rowEntry x s s' ha]
    exact h _ (mem_equations.2 ⟨(hl _).2 ⟨s, rfl⟩, (hl _).2 ⟨s', rfl⟩, hFs,
      hs'.trans_eq (toFinset_vertices_tet s').symm, ha⟩)

end Published3.Links.ListedEquations

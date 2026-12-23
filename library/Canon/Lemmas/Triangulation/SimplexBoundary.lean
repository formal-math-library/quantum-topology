/-
The boundary of a simplex as a triangulated sphere.
-/
import Canon.Triangulation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The boundary of a simplex

The boundary of the `(n + 1)`-simplex is the simplicial complex on `n + 2` vertices whose faces
are the nonempty proper sets of vertices.  Its realisation is a sphere of dimension `n`, which it
triangulates by the identity map: two points for `n = 0`, the boundary of a triangle for `n = 1`,
the boundary of a tetrahedron for `n = 2`.  This is the smallest triangulated closed manifold of
each dimension, and serves as an example.

* `AbstractSimplicialComplex.simplexBoundaryB n`: the complex.
* `TriangulationB.simplexBoundaryB n`: the triangulation of its realisation.
* Its simplices of dimension `n` are the sets `univ.erase a`, one for each vertex `a`
  (`AbstractSimplicialComplex.exists_eq_erase_of_card`), and the vertices of `univ.erase a` in
  increasing order are `a.succAbove 0 < a.succAbove 1 < ⋯`
  (`AbstractSimplicialComplex.orderEmbOfFin_erase_univ`).
* `AbstractSimplicialComplex.sum_sum_erase_erase_eq_zero`: the chain `∑ₐ (-1) ^ a • univ.erase a`
  is a cycle, so the signs `(-1) ^ a` orient the sphere.
-/

/-- The boundary of the `(n + 1)`-simplex: the complex on the vertices `0, …, n + 1` whose faces
are the nonempty proper subsets of the vertices. -/
def AbstractSimplicialComplex.simplexBoundaryB (n : ℕ) :
    AbstractSimplicialComplex (Fin (n + 2)) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 ?_⟩⟩
    rw [h] at hts
    exact Finset.univ_subset_iff.1 hts
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun h => by
    have := congrArg Finset.card h
    simp at this⟩

/-- The faces of the boundary of a simplex are the nonempty proper sets of vertices. -/
theorem AbstractSimplicialComplex.mem_faces_simplexBoundary {n : ℕ} {s : Finset (Fin (n + 2))} :
    s ∈ (AbstractSimplicialComplex.simplexBoundaryB n).faces ↔ s.Nonempty ∧ s ≠ Finset.univ :=
  Iff.rfl

/-- The boundary of the `(n + 1)`-simplex triangulates its own realisation, a sphere of dimension
`n`, by the identity map; its vertices are numbered `0, …, n + 1`. -/
def TriangulationB.simplexBoundaryB (n : ℕ) :
    TriangulationB (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization :=
  TriangulationB.ofHomeomorph (AbstractSimplicialComplex.simplexBoundaryB n) (Homeomorph.refl _)

namespace AbstractSimplicialComplex

variable {n : ℕ}

/-- The number of vertices other than `a`. -/
theorem card_erase_univ (a : Fin (n + 2)) : (Finset.univ.erase a).card = n + 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  rfl

/-- The set of all vertices but one is a face of the boundary of the simplex. -/
theorem erase_univ_mem_faces_simplexBoundary (a : Fin (n + 2)) :
    Finset.univ.erase a ∈ (simplexBoundaryB n).faces :=
  ⟨Finset.card_pos.mp (by rw [card_erase_univ]; exact Nat.succ_pos n),
    fun h => Finset.notMem_erase a Finset.univ (by rw [h]; exact Finset.mem_univ a)⟩

/-- A set of `n + 1` of the `n + 2` vertices consists of all vertices but one. -/
theorem exists_eq_erase_of_card {s : Finset (Fin (n + 2))} (hs : s.card = n + 1) :
    ∃ a, s = Finset.univ.erase a := by
  have hc : sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  refine ⟨a, ?_⟩
  rw [← compl_compl s, ha]
  ext x
  simp

/-- The vertices other than `a`, in increasing order, are `a.succAbove 0 < a.succAbove 1 < ⋯`. -/
theorem orderEmbOfFin_erase_univ (a : Fin (n + 2)) (h : (Finset.univ.erase a).card = n + 1)
    (i : Fin (n + 1)) : (Finset.univ.erase a).orderEmbOfFin h i = a.succAbove i :=
  (congrFun (Finset.orderEmbOfFin_unique h (f := a.succAbove)
    (fun x => Finset.mem_erase.mpr ⟨Fin.succAbove_ne a x, Finset.mem_univ _⟩)
    (Fin.strictMono_succAbove a)) i).symm

/-- The signed sum of the top-dimensional simplices of the boundary of a simplex, the simplex
without the vertex `a` taken with the sign `(-1) ^ a`, is a cycle: every set `t` of vertices
occurs in the boundary with total coefficient zero. -/
theorem sum_sum_erase_erase_eq_zero (n : ℕ) (t : Finset (Fin (n + 2))) :
    ∑ a : Fin (n + 2), ∑ i : Fin (n + 1),
      (if (Finset.univ.erase a).erase (a.succAbove i) = t then
        (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (a : ℕ) else 0) = 0 := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun (a : Fin (n + 2)) (i : Fin (n + 1)) =>
      if (Finset.univ.erase a).erase (a.succAbove i) = t then
        (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (a : ℕ) else 0)]
  refine Finset.sum_ninvolution (fun x => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, i⟩
    have hset : (Finset.univ.erase (a.succAbove i)).erase
        ((a.succAbove i).succAbove (i.predAbove a)) =
          (Finset.univ.erase a).erase (a.succAbove i) := by
      rw [Fin.succAbove_succAbove_predAbove, Finset.erase_right_comm]
    have hsign : (-1 : ℤ) ^ ((i.predAbove a : Fin (n + 1)) : ℕ) *
        (-1) ^ ((a.succAbove i : Fin (n + 2)) : ℕ) = -((-1 : ℤ) ^ (i : ℕ) * (-1) ^ (a : ℕ)) := by
      rcases Fin.lt_or_ge (Fin.castSucc i) a with h | h
      · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h,
          Fin.val_castSucc, Fin.val_pred]
        obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne (Fin.ne_zero_of_lt h))
        rw [hk, Nat.add_sub_cancel, pow_succ]
        ring
      · rw [Fin.predAbove_of_le_castSucc _ _ h, Fin.succAbove_of_le_castSucc _ _ h,
          Fin.coe_castPred, Fin.val_succ, pow_succ]
        ring
    simp only [hset, hsign]
    split_ifs <;> simp
  · rintro ⟨a, i⟩ _ h
    exact Fin.succAbove_ne a i (congrArg Prod.fst h)
  · intro x
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · rintro ⟨a, i⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove a i) (Fin.predAbove_predAbove_succAbove a i)

end AbstractSimplicialComplex

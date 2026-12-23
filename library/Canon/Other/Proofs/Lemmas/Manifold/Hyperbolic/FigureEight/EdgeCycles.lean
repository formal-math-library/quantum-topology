import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Pairings

/-!
# The two cycles of edges of the figure-eight tetrahedra

The faces of the first tetrahedron are carried to those of the second by four elements of Riley's
group. Going round an edge, six tetrahedra follow one another, and the products of the crossed
elements list them. There are two such cycles, and every edge of a tetrahedron lies in one.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The tetrahedron at a place of a cycle. -/
def cycleTile : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]

/-- The cusps at the ends of the edge at a place of a cycle. -/
def cycleEdge : Fin 2 → Fin 6 → Fin 4 × Fin 4 :=
  ![![(0, 1), (0, 1), (0, 2), (2, 1), (3, 1), (2, 3)],
    ![(0, 3), (0, 3), (2, 1), (1, 3), (2, 3), (0, 2)]]

/-- The face pairing crossed between a place of a cycle and the next. -/
def crossing : Fin 2 → Fin 6 → Fin 4 := ![![2, 1, 3, 2, 0, 3], ![1, 0, 3, 1, 0, 2]]

/-- The products of the crossed elements along a cycle, for given images of the face pairings. -/
def cycleElt {H : Type*} [Group H] (P : Fin 4 → H) (c : Fin 2) : Fin 6 → H :=
  let a := fun n => P (crossing c n)
  ![1, (a 0)⁻¹, (a 0)⁻¹ * a 1, (a 0)⁻¹ * a 1 * (a 2)⁻¹, (a 0)⁻¹ * a 1 * (a 2)⁻¹ * a 3,
    (a 0)⁻¹ * a 1 * (a 2)⁻¹ * a 3 * (a 4)⁻¹]

/-- The product round a cycle, for given images of the face pairings. -/
def cycleRelator {H : Type*} [Group H] (P : Fin 4 → H) (c : Fin 2) : H :=
  cycleElt P c 5 * P (crossing c 5)

/-- A homomorphism takes the products along a cycle to those of the images. -/
theorem map_cycleElt {H K : Type*} [Group H] [Group K] (φ : H →* K) (P : Fin 4 → H) (c : Fin 2)
    (n : Fin 6) : φ (cycleElt P c n) = cycleElt (φ ∘ P) c n := by
  fin_cases n <;> simp [cycleElt]

/-- The elements along a cycle lie in Riley's group. -/
theorem cycleElt_mem (c : Fin 2) (n : Fin 6) : cycleElt pairingMatrix c n ∈ riley := by
  have h := fun k => pairingMatrix_mem (crossing c k)
  fin_cases n <;> simp only [cycleElt] <;>
    repeat' first | apply mul_mem | apply inv_mem | apply one_mem | apply h

/-- Across a crossing, the even place and the odd one differ by the inverse of the pairing, when
the product round the cycle is one. -/
theorem cycleElt_step {H : Type*} [Group H] {P : Fin 4 → H} {c : Fin 2}
    (hP : cycleRelator P c = 1) {e o : Fin 6} {f : Fin 4} (he : cycleTile e = 0)
    (h : o = e + 1 ∧ f = crossing c e ∨ e = o + 1 ∧ f = crossing c o) :
    cycleElt P c o = cycleElt P c e * (P f)⁻¹ := by
  rw [cycleRelator] at hP
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases e <;> simp_all [cycleTile, cycleElt]
  · fin_cases o <;> simp_all [cycleTile, cycleElt]
    exact eq_inv_of_mul_eq_one_left hP

/-- The products round the cycles are one. -/
theorem cycleRelator_pairingMatrix : ∀ c, cycleRelator pairingMatrix c = 1 := by
  decide +kernel

/-- The elements of a cycle carry the cusps of its edge to those of the first edge. -/
theorem cycleElt_spec : ∀ c n,
    (∃ ε ∈ units, ((cycleElt pairingMatrix c n)⁻¹).1 *ᵥ vertex 0 (cycleEdge c 0).1 =
        ε • vertex (cycleTile n) (cycleEdge c n).1) ∧
      ∃ ε ∈ units, ((cycleElt pairingMatrix c n)⁻¹).1 *ᵥ vertex 0 (cycleEdge c 0).2 =
        ε • vertex (cycleTile n) (cycleEdge c n).2 := by
  decide +kernel

/-- The two cusps of an edge in a cycle are distinct. -/
theorem cycleEdge_ne : ∀ c n, (cycleEdge c n).1 ≠ (cycleEdge c n).2 := by
  decide +kernel

/-- Every edge of a tetrahedron has a place in a cycle. -/
theorem exists_cycleEdge : ∀ i k l, k ≠ l →
    ∃ c n, cycleTile n = i ∧ (cycleEdge c n = (k, l) ∨ cycleEdge c n = (l, k)) := by
  decide +kernel

/-- The factors whose candidate lies in Riley's group. -/
def edgeFactors (i : Fin 2) (k l : Fin 4) (j : Fin 2) (k' l' : Fin 4) : List EisensteinInt :=
  units.filter fun ε => decide (code ((edgeMatrix i k l j k' l' ε).map residue) ∈ table)

/-- The tetrahedra round the first edge of a cycle are those of the cycle. -/
theorem exists_cycleEdge_of_edgeFactors : ∀ c j k l, k ≠ l →
    edgeFactors 0 (cycleEdge c 0).1 (cycleEdge c 0).2 j k l ≠ [] →
      ∃ n, cycleTile n = j ∧ cycleEdge c n = (k, l) := by
  decide +kernel

/-- Tetrahedra that are not neighbours in a cycle share only the cusps of its edge. -/
theorem colDet_cycle_ne_zero : ∀ c n n', n' ≠ n → n' ≠ n + 1 → n ≠ n' + 1 → ∀ a,
    a ≠ (cycleEdge c n).1 → a ≠ (cycleEdge c n).2 → ∀ l,
      colDet (((cycleElt pairingMatrix c n')⁻¹ * cycleElt pairingMatrix c n).1 *ᵥ
        vertex (cycleTile n) a) (vertex (cycleTile n') l) ≠ 0 := by
  decide +kernel

/-- A pairing takes no cusp opposite to its face to a cusp of the second tetrahedron. -/
theorem colDet_pairingMatrix_ne_zero : ∀ f l,
    colDet ((pairingMatrix f).1 *ᵥ vertex 0 f) (vertex 1 l) ≠ 0 := by
  decide +kernel

/-- Only consecutive places of a cycle are joined by face pairings. -/
theorem exists_step_of_cycleElt : ∀ c e o f, cycleTile e = 0 → cycleTile o = 1 →
    (cycleElt pairingMatrix c o = cycleElt pairingMatrix c e * (pairingMatrix f)⁻¹ ∨
      cycleElt pairingMatrix c o = -(cycleElt pairingMatrix c e * (pairingMatrix f)⁻¹)) →
      o = e + 1 ∧ f = crossing c e ∨ e = o + 1 ∧ f = crossing c o := by
  decide +kernel

end Canon.UpperHalfSpace3.FigureEight

end

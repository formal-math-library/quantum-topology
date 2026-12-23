/-
The three pairs of opposite edges of a new tetrahedron of a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.ThreeDIndex.Moves

/-!
# The types of the pairs of opposite edges in the pillow

An ordering of the vertices of a tetrahedron names a pair of opposite edges, the first edge and
the last.  The turning number and the edge row at the type of that pair are sums over the two
edges.  In a new tetrahedron of a 0–2 move the pair of the common edge has the name `0`.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The four corners with the type of the first edge of an ordering. -/
theorem image_parameterIndex : ∀ ρ : Perm (Fin 4),
    ({π | Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = (leadingEdge ρ).parameterIndex} :
        Finset (Perm (Fin 4))).image (fun π => (π 0, π 1)) =
      {(ρ 0, ρ 1), (ρ 1, ρ 0), (ρ 2, ρ 3), (ρ 3, ρ 2)} := by
  decide +kernel

/-- The turning number at the type of the first edge of an ordering. -/
theorem NormalMulticurve.turningNumber_leadingEdge (γ : T.NormalMulticurve) (t : T.Tet)
    (ρ : Perm (Fin 4)) : γ.turningNumber t (leadingEdge ρ).parameterIndex =
      γ.cornerTurning t (ρ 0) (ρ 1) + γ.cornerTurning t (ρ 1) (ρ 0) +
        γ.cornerTurning t (ρ 2) (ρ 3) + γ.cornerTurning t (ρ 3) (ρ 2) := by
  rw [turningNumber, ← sum_image (f := fun x : Fin 4 × Fin 4 => γ.cornerTurning t x.1 x.2)
    (g := fun π : Perm (Fin 4) => (π 0, π 1)), image_parameterIndex]
  · have hne : ∀ i j, i ≠ j → ρ i ≠ ρ j := fun i j => ρ.injective.ne
    rw [sum_insert, sum_insert, sum_insert, sum_singleton]
    · ring
    all_goals simp [hne]
  · intro π hπ σ hσ e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ hσ
    simp only [Prod.mk.injEq] at e
    exact eq_of_sign_eq_one π σ hπ.1 hσ.1 e.1 e.2

/-- The two edges with the type of the first edge of an ordering. -/
theorem filter_parameterIndex_leadingEdge : ∀ ρ : Perm (Fin 4),
    ({s | s.parameterIndex = (leadingEdge ρ).parameterIndex} : Finset TetEdge) =
        {TetEdge.join (ρ 0) (ρ 1), TetEdge.join (ρ 2) (ρ 3)} ∧
      TetEdge.join (ρ 0) (ρ 1) ≠ TetEdge.join (ρ 2) (ρ 3) := by
  decide +kernel

/-- The row of edge weights at the type of the first edge of an ordering. -/
theorem sum_mul_edgeCount_leadingEdge {R : Type*} [CommRing R] (k : T.Edge → R) (t : T.Tet)
    (ρ : Perm (Fin 4)) :
    ∑ e, k e * (T.edgeCount e t (leadingEdge ρ).parameterIndex : R) =
      k (T.joinEdge t (ρ 0) (ρ 1)) + k (T.joinEdge t (ρ 2) (ρ 3)) := by
  classical
  obtain ⟨hρ, hne⟩ := filter_parameterIndex_leadingEdge ρ
  have : ∀ e, k e * (T.edgeCount e t (leadingEdge ρ).parameterIndex : R) =
      ∑ s ∈ univ.filter (fun s : TetEdge => s.parameterIndex = (leadingEdge ρ).parameterIndex),
        if T.edge t s = e then k (T.edge t s) else 0 := fun e => by
    rw [edgeCount, Finset.natCast_card_filter, mul_sum, Finset.sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h1 : s.parameterIndex = (leadingEdge ρ).parameterIndex <;>
      by_cases h2 : T.edge t s = e <;> simp [h1, h2]
  simp only [this]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [hρ, sum_pair hne]
  rfl

namespace ZeroTwoMove

variable {M' : Type*} [TopologicalSpace M'] {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The order of the named vertices that begins with the edge from `0` of the pair `k`. -/
def namedOrder (k : Fin 3) : Perm (Fin 4) :=
  swap 1 (![1, 2, 3] k)

/-- The type in the new tetrahedron `p` of the named pair `k`. -/
def pillowType (p : Fin 2) (k : Fin 3) : Fin 3 :=
  (leadingEdge (m.label p * namedOrder k)).parameterIndex

/-- The three named pairs have the three types. -/
theorem pillowType_bijective (p : Fin 2) : Function.Bijective (m.pillowType p) := by
  refine Finite.injective_iff_bijective.1 ?_
  have key : ∀ (π : Perm (Fin 4)) (k l : Fin 3),
      (leadingEdge (π * namedOrder k)).parameterIndex =
        (leadingEdge (π * namedOrder l)).parameterIndex → k = l := by
    decide +kernel
  exact fun k l h => key _ k l h

end ZeroTwoMove

end TuraevViro.GluedTetrahedra

end

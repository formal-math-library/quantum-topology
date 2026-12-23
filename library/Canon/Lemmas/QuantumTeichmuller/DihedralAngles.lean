import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# Dihedral angles at the six edges of a tetrahedron

A shape structure on a triangulation gives a positive dihedral angle to each of the six edges of
every tetrahedron, such that the angles at the three edges of a vertex sum to `π`. Opposite edges
then have equal angles, so that three angles with sum `π` determine the others.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.bijOn_shape_dihedralAngles`: the shape structures, with
  an angle for each pair of opposite edges, are the angles at the six edges.
-/

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

/-- **Shape structures as angles at the edges.** A shape structure gives an angle to each edge of
each tetrahedron, that of its pair of opposite edges. This is a bijection onto the assignments of a
positive number to each edge of each tetrahedron whose values at the three edges that meet in a
vertex always add up to `π`. -/
theorem bijOn_shape_dihedralAngles (X : OrderedTriangulation) :
    Set.BijOn (fun (α : X.Shape) t (s : TetEdge) => α.angle t s.parameterIndex) Set.univ
      {g | ∀ t, (∀ s, 0 < g t s) ∧ ∀ i, ∑ s : TetEdge with i ∈ s.1, g t s = Real.pi} := by
  have hsum (g : TetEdge → ℝ) (i : Fin 4) : ∑ s : TetEdge with i ∈ s.1, g s =
      ∑ j, g ⟨{i, i.succAbove j}, Finset.card_pair (i.succAbove_ne j).symm⟩ := by
    symm
    refine Finset.sum_bij (fun j _ => ⟨{i, i.succAbove j}, _⟩) ?_ ?_ ?_ fun _ _ => rfl
    all_goals revert i; decide
  refine ⟨fun α _ t => ⟨fun s => α.angle_pos _ _, fun i => ?_⟩, fun α _ β _ h => ?_, fun g h => ?_⟩
  · rw [hsum, ← α.sum_angle t]
    refine Function.Bijective.sum_comp (e := fun j =>
      TetEdge.parameterIndex ⟨{i, i.succAbove j}, Finset.card_pair (i.succAbove_ne j).symm⟩) ?_ _
    revert i; decide
  · obtain ⟨a, _, _⟩ := α
    obtain ⟨b, _, _⟩ := β
    congr
    funext t j
    obtain ⟨s, rfl⟩ : ∃ s : TetEdge, s.parameterIndex = j := by revert j; decide
    exact congrFun (congrFun h t) s
  · refine ⟨⟨fun t j => g t ⟨{0, j.succ}, Finset.card_pair j.succ_ne_zero.symm⟩,
      fun t j => (h t).1 _, fun t => (hsum (g t) 0).symm.trans ((h t).2 0)⟩, trivial, ?_⟩
    funext t s
    have h3 (i : Fin 4) (a b c : TetEdge) (hab : a ∉ ({b, c} : Finset TetEdge)) (hbc : b ≠ c)
        (hi : ({s | i ∈ s.1} : Finset TetEdge) = {a, b, c}) :
        g t a + g t b + g t c = Real.pi := by
      rw [← (h t).2 i, hi, Finset.sum_insert hab, Finset.sum_pair hbc, add_assoc]
    have h0 := h3 0 ⟨{0, 1}, rfl⟩ ⟨{0, 2}, rfl⟩ ⟨{0, 3}, rfl⟩ (by decide) (by decide) (by decide)
    have h1 := h3 1 ⟨{0, 1}, rfl⟩ ⟨{1, 2}, rfl⟩ ⟨{1, 3}, rfl⟩ (by decide) (by decide) (by decide)
    have h2 := h3 2 ⟨{0, 2}, rfl⟩ ⟨{1, 2}, rfl⟩ ⟨{2, 3}, rfl⟩ (by decide) (by decide) (by decide)
    have h4 := h3 3 ⟨{0, 3}, rfl⟩ ⟨{1, 3}, rfl⟩ ⟨{2, 3}, rfl⟩ (by decide) (by decide) (by decide)
    have six : s = ⟨{0, 1}, rfl⟩ ∨ s = ⟨{0, 2}, rfl⟩ ∨ s = ⟨{0, 3}, rfl⟩ ∨ s = ⟨{1, 2}, rfl⟩ ∨
        s = ⟨{1, 3}, rfl⟩ ∨ s = ⟨{2, 3}, rfl⟩ := by
      revert s; decide
    have e01 : g t ⟨{0, 1}, rfl⟩ = g t ⟨{2, 3}, rfl⟩ := by linarith
    have e02 : g t ⟨{0, 2}, rfl⟩ = g t ⟨{1, 3}, rfl⟩ := by linarith
    have e03 : g t ⟨{0, 3}, rfl⟩ = g t ⟨{1, 2}, rfl⟩ := by linarith
    rcases six with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, rfl, rfl, e03, e02, e01]

end QuantumTeichmuller.OrderedTriangulation

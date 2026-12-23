/-
The vertices of a blown up graph.
-/
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# Vertices of blown up graphs

* `Surface.FatGraph.tailDart`: the dart of the graph at the vertex of a dart of the blown up
  graph.
* `Surface.FatGraph.sameVertex_tailDart`, `Surface.FatGraph.tailDart_eq_of_mem`: it knows the
  vertices, and at the marked vertices their darts.
* `Surface.FatGraph.blowUp_next_inl_of_mem`, `Surface.FatGraph.blowUp_next_inl_of_notMem`: the
  boundary successor of a dart of the graph.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The dart of the graph at the vertex of a dart of the blown up graph. -/
def tailDart (G : FatGraph) : G.blowUp.Dart → G.Dart
  | .inl d => d
  | .inr (d, true) => d.1
  | .inr (d, false) => G.σ d.1

/-- Darts of one vertex of the blown up graph come from one vertex. -/
theorem sameVertex_tailDart {x y : G.blowUp.Dart} (h : G.blowUp.SameVertex x y) :
    G.SameVertex (tailDart G x) (tailDart G y) := by
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => exact SameVertex.refl G _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ih.trans ?_
    have key : ∀ z, G.SameVertex (tailDart G z) (tailDart G (G.blowUp.σ z)) := by
      rintro (d | ⟨d, _ | _⟩)
      · by_cases hd : d ∈ G.marked
        · rw [G.blowUp_σ_inl hd]
          exact SameVertex.refl G d
        · rw [show G.blowUp.σ (.inl d) = .inl (G.σ d) from dif_neg hd]
          exact sameVertex_σ d
      · exact SameVertex.refl G _
      · show G.SameVertex d.1 (G.σ (G.σ⁻¹ d.1))
        simp [SameVertex.refl]
    exact key _

/-- Unmarked darts of one vertex are at one vertex of the blown up graph. -/
theorem blowUp_sameVertex_inl {c d : G.Dart} (h : G.SameVertex c d) (hc : c ∉ G.marked) :
    G.blowUp.SameVertex (.inl c) (.inl d) := by
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  exact blowUp_sameVertex_inl_pow hc n

/-- At a marked vertex every dart has its own vertex in the blown up graph. -/
theorem tailDart_eq_of_mem {x y : G.blowUp.Dart} (h : G.blowUp.SameVertex x y)
    (hx : tailDart G x ∈ G.marked) : tailDart G y = tailDart G x := by
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have key : ∀ z, tailDart G z ∈ G.marked → tailDart G (G.blowUp.σ z) = tailDart G z := by
      rintro (d | ⟨d, _ | _⟩) hz
      · rw [G.blowUp_σ_inl (h := d) hz]
        rfl
      · rfl
      · show G.σ (G.σ⁻¹ d.1) = d.1
        simp
    rw [key _ (ih.symm ▸ hx), ih]

/-- Off a marked head the boundary goes onto the circle. -/
theorem blowUp_next_inl_of_mem {d : G.Dart} (hm : G.τ d ∈ G.marked) :
    G.blowUp.next (.inl d) = .inr (⟨G.τ d, hm⟩, true) :=
  G.blowUp_σ_inl hm

/-- Off an unmarked head the boundary is that of the graph. -/
theorem blowUp_next_inl_of_notMem {d : G.Dart} (hm : G.τ d ∉ G.marked) :
    G.blowUp.next (.inl d) = .inl (G.next d) :=
  dif_neg hm

end FatGraph

end Surface

end

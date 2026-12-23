/-
The glued vertices as the exponential of the connected series.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Exponential
import Canon.Lemmas.TopologicalVertex.Gluing.ConnectedExponential
import Canon.Lemmas.TopologicalVertex.Gluing.GraphTranslation

/-!
# The exponential identity of the glued vertices

All graphs in a class are the glued vertices, and by the exponential formula they are also the
exponential of the connected graphs, whose sums are the connected series.

## Main results

* `GromovWitten.ToricTriangulation.decompositionSum_eq_couplingExpansion`: the identity.
-/

noncomputable section

open Finset GraphSum SymmetricFunction TopologicalVertex

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The curve degree bounds the numbers on the chosen sides. -/
theorem sum_le_curveDegree {S : X.SourceChoice} [Fintype S.sides] {β : ℤ × ℤ →₀ ℤ}
    {n : S.sides → ℕ} (hn : n ∈ classTypes S β) : ((∑ e, n e : ℕ) : ℤ) ≤ X.curveDegree β := by
  rw [← (mem_classTypes S).1 hn, classSum, map_sum, Nat.cast_sum]
  refine sum_le_sum fun e _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact le_mul_of_one_le_right (by positivity) (X.curveDegree_pos _)

/-- **The exponential of the connected series is the glued vertices** at `q = e ^ x`. -/
theorem decompositionSum_eq_couplingExpansion
    (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ) :
    decompositionSum (X := X) β = couplingExpansion (invertVariable (X.gluingCoeff S β)) := by
  classical
  let : Fintype S.sides := Fintype.ofFinite _
  set E : ℕ := (X.curveDegree β).toNat with hEdef
  have hsum : ∀ n ∈ classTypes S β, ∑ e, n e ≤ E := fun n hn => by
    have := sum_le_curveDegree hn
    omega
  rw [← sum_coeff_allEdges_eq_couplingExpansion S
    β (N := E) (fun n hn e => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)).trans
      (hsum n hn)) hsum]
  simp only [allEdges_eq_completeOfPowerSum
    (φ := fun M => AddMonoidAlgebra.single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M)) _ _
    (by simp [triangleVertex_zero])]
  refine (sum_coeff_completeOfPowerSum rfl (fun k γ hγ => ⟨?_, ?_⟩) β (Int.self_le_toNat _)
    fun γ _ hγ0 hγ => sum_coeff_connectedEdges_eq_connectedSeries S hγ0 (by omega) (by omega)).symm
  · exact not_not.1 fun h => hγ (coeff_connectedEdges_eq_zero (S := S) (Or.inl h))
  · exact not_lt.1 fun h => hγ (coeff_connectedEdges_eq_zero (S := S) (Or.inr h))

end GromovWitten.ToricTriangulation

/-
The 3D index of a triangulation with one cusp, by the Neumann-Zagier matrix.
-/
import Canon.Lemmas.ThreeDIndex.BasicEdges

/-!
# The 3D index by the Neumann–Zagier matrix

On a triangulation with one cusp, choose a pair of opposite edges in each tetrahedron and omit one
edge.  The 3D index at the turning numbers `ω` is the sum over the integer weights `k` of the other
edges of `(-q^(1/2)) ^ (k ⬝ ν + ν_ω) ∏ I_Δ(-b_ω - k ⬝ b, a_ω + k ⬝ a)`, where `a` and `b` are the
columns of the Neumann–Zagier matrix of the choice.

## Main results

* `TuraevViro.GluedTetrahedra.isThreeDIndex_iff_quadSummand`: the index is this sum, for every
  choice and every omitted edge.
-/

noncomputable section

open HahnSeries

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The 3D index of a triangulation with one cusp is the sum of the summands of the
Neumann–Zagier matrix of any quad choice, over the weights that vanish at any one edge. -/
theorem isThreeDIndex_iff_quadSummand (hT : T.IsOneCusped) (Q : T.Tet → Fin 3) (e₀ : T.Edge)
    (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) :
    T.IsThreeDIndex ω I ↔ ∃ s : SummableFamily ℤ ℤ {k : T.Edge → ℤ // k e₀ = 0},
      (∀ k, s k = T.quadSummand Q ω k.1) ∧ s.hsum = I := by
  simp only [quadSummand_eq_indexSummand]
  exact T.isThreeDIndex_iff hT e₀ ω I

end TuraevViro.GluedTetrahedra

end

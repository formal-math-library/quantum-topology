/-
The six labels of the modified 6j-symbol of a tetrahedron.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.FaceBases

/-!
# The six labels of the symbol of a tetrahedron

In the state sum a tetrahedron with vertices `v₁, v₂, v₃, v₄` has the 6j-symbol of the labels
`i, j, k, l, m, n` of its directed edges `v₂v₁`, `v₃v₂`, `v₃v₁`, `v₄v₃`, `v₄v₁`, `v₄v₂`. The
labelled graph of the tetrahedron is the graph of this symbol.
-/

namespace TuraevViro.HTriangulation

open CategoryTheory PivotalCategoryB
open TetrahedralLabelling (frame turn)

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L} {C : Type*}
  [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The symbol of a tetrahedron.** Let `v₁, v₂, v₃, v₄` be the vertices `π 3, π 2, π 1, π 0`, an
even renumbering, and `i, j, k, l, m, n` the labels of the directed edges `v₂v₁`, `v₃v₂`, `v₃v₁`,
`v₄v₃`, `v₄v₁`, `v₄v₂`. The ends of the labelled graph `HTriangulation.labelling` are `i, j, k*` at
the face opposite to `v₄`, then `k, l, m*`, `n, l*, j*` and `m, n*, i*` at those opposite to `v₂`,
`v₁` and `v₃`: it is the graph of the 6j-symbol of these six labels. -/
theorem labelling_ends_eq_six (c : H.tri.Edge → C) (ε : H.EdgeDirection) (t : H.tri.Tet)
    (π : Equiv.Perm (Fin 4)) :
    let φ (a b : Fin 4) (h : a ≠ b) := endBetween c ε t (π a) (π b) (π.injective.ne h)
    let i := φ 2 3 (by decide)
    let j := φ 1 2 (by decide)
    let k := φ 1 3 (by decide)
    let l := φ 0 1 (by decide)
    let m := φ 0 3 (by decide)
    let n := φ 0 2 (by decide)
    (H.labelling c ε t π).ends (frame 0) = [i, j, flipEnd k] ∧
      (H.labelling c ε t π).ends (frame 2) = [k, l, flipEnd m] ∧
      (H.labelling c ε t π).ends (frame 3 * turn) = [n, flipEnd l, flipEnd j] ∧
      (H.labelling c ε t π).ends (frame 1) = [m, flipEnd n, flipEnd i] := by
  simp only [flipEnd_endBetween]
  exact ⟨labelling_ends _, labelling_ends _, labelling_ends _, labelling_ends _⟩

end TuraevViro.HTriangulation

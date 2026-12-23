/-
The weight and the compatibility of piece coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.NormalSurfaces.Counting

/-!
# Piece coordinates of octagonal almost normal surfaces

The proofs compute with the ten coordinates of a surface in a tetrahedron: four triangles, three
squares and three octagons. `TetrahedralGluing.coordinateWeight` counts the points on the edges from
these numbers; it is the official weight of every surface with these coordinates.
`TetrahedralGluing.IsCompatible` allows one type of square or octagon in each tetrahedron; without
octagons this is the official condition `NormalSurfaces.HasOneSquareType`.

## Main results

* `Published3.Links.PieceCoordinates.coordinateWeight_eq_surfaceWeight`
* `Published3.Links.PieceCoordinates.isCompatible_iff_hasOneSquareType`
-/

namespace Published3.Links.PieceCoordinates

open TetrahedralGluing NormalSurface

/-- **The weight of piece coordinates** is the official weight of every surface that has them, in a
gluing in which no edge is glued to itself with its ends exchanged. -/
theorem coordinateWeight_eq_surfaceWeight {τ : Type} [Fintype τ] {g : TetrahedralGluing τ}
    (hrev : g.HasNoReversedEdge) {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) : (g.coordinateWeight x : ℕ∞) = g.surfaceWeight S := by
  classical
  let := Fintype.ofFinite g.EdgeClass
  have hm := h.two_mul_surfaceWeight (fun C => edgeCount x (g.exists_edgeClass C).choose) fun o =>
    g.edgeCount_eq_of_edgeClass_eq (g.arcSum_eq_of_hasPieceCoordinates h)
      (g.exists_edgeClass (g.edgeClass o)).choose_spec
  have htop : g.surfaceWeight S ≠ ⊤ := fun e => by
    rw [e, ENat.mul_top two_ne_zero] at hm
    exact ENat.natCast_ne_top _ hm.symm
  obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hw, h.surfaceWeight_eq_coordinateWeight hrev hw]

/-- **Compatible piece coordinates**: for a vector without octagons the condition that at most one
type of square or octagon occurs in each tetrahedron is the official condition on the seven
coordinates of the triangles and squares. -/
theorem isCompatible_iff_hasOneSquareType {n : ℕ} {x : Fin n × Fin 10 → ℕ}
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) :
    IsCompatible x ↔ NormalSurfaces.HasOneSquareType fun p => x (p.1, p.2.castLE (by norm_num)) := by
  constructor
  · intro h t k l hk hl hxk hxl
    by_contra hne
    exact (h t (k.castLE (by norm_num)) (l.castLE (by norm_num)) hk hl
      fun e => hne (Fin.castLE_injective _ e)).elim hxk hxl
  · intro h t k l hk hl hne
    by_contra hx
    rw [not_or] at hx
    have h7 : ∀ k, x (t, k) ≠ 0 → k.val < 7 := fun k hk => not_le.1 fun h => hk (hoct t k h)
    exact hne (congrArg (Fin.castLE (by norm_num : 7 ≤ 10))
      (h t ⟨k, h7 k hx.1⟩ ⟨l, h7 l hx.2⟩ hk hl hx.1 hx.2))

end Published3.Links.PieceCoordinates

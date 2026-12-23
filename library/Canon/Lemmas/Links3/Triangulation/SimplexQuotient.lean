/-
The boundary of the 4-simplex modulo a rotation of order five, glued from one tetrahedron.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Data.ZMod.Basic

/-!
# The quotient of the boundary of the 4-simplex by a rotation

The rotation `x ↦ x + 1` of the vertices `ZMod 5` of the 4-simplex permutes its five facets in a
cycle and has no fixed point on its boundary, a 3-sphere. The quotient is a lens space, glued from
one tetrahedron.

* `SimplexQuotient.facets`: the facets, as sets of vertices.
* `SimplexQuotient.gluing`: the pairing of the faces of the facet `{0, 1, 2, 3}`.
-/

namespace Published3.SimplexQuotient

/-- The facets of the 4-simplex with the vertices `ZMod 5`. -/
def facets : Set (Set (ZMod 5)) :=
  {t | ∃ x, t = {x}ᶜ}

/-- The numbered vertices of the facet opposite to the vertex `4`. -/
def vertex : Fin 4 ↪ ZMod 5 :=
  ⟨![0, 1, 2, 3], by decide⟩

/-- The maps of the vertices for the four faces. -/
def vertexMap (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![3, 0, 1, 2], ![3, 2, 0, 1], ![2, 3, 1, 0], ![1, 2, 3, 0]] a
  invFun := ![![1, 2, 3, 0], ![2, 3, 1, 0], ![3, 2, 0, 1], ![3, 0, 1, 2]] a
  left_inv := by revert a; decide
  right_inv := by revert a; decide

/-- The pairing of the faces. -/
def gluing : TetrahedralGluing Unit where
  partner f := ((), f.2.rev)
  vertexMap f := vertexMap f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The rotation that carries the facet opposite to `4` to its neighbour at the face opposite to
`a`. -/
def element (a : Fin 4) : Multiplicative (ZMod 5) :=
  Multiplicative.ofAdd (vertex a + 1)

/-- The vertices of a rotated facet. -/
theorem range_smul_vertex (γ : Multiplicative (ZMod 5)) :
    Set.range (fun a => γ • vertex a) = {γ • (4 : ZMod 5)}ᶜ := by
  have h : ∀ (γ : Multiplicative (ZMod 5)) (x : ZMod 5),
      (∃ a, γ • vertex a = x) ↔ ¬x = γ • (4 : ZMod 5) := by
    decide
  ext x
  exact h γ x

/-- Every facet is a translate of the facet opposite to `4` by one rotation. -/
theorem existsUnique_range_eq : ∀ t ∈ facets, ∃! p : Multiplicative (ZMod 5) × Unit,
    Set.range (fun a => p.1 • vertex a) = t := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(Multiplicative.ofAdd (x - 4), ()), ?_, fun p hp => ?_⟩
  · change Set.range (fun a => Multiplicative.ofAdd (x - 4) • vertex a) = _
    rw [range_smul_vertex, show Multiplicative.ofAdd (x - 4) • (4 : ZMod 5) = x from
      sub_add_cancel x 4]
  · change Set.range (fun a => p.1 • vertex a) = _ at hp
    rw [range_smul_vertex, compl_inj_iff, Set.singleton_eq_singleton_iff] at hp
    exact Prod.ext (Multiplicative.toAdd.injective (eq_sub_of_add_eq hp)) rfl

end Published3.SimplexQuotient

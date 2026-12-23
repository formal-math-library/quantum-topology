/-
The string-net space of the closed surface does not depend on the auxiliary choices.
-/
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.SpaceIndependent

/-!
# The string-net space of the closed surface and the auxiliary choices

The string-net space `StringNet.closedSpace` of the closed surface is written, like the
string-net space `StringNet.space` of the surface without the vertices, with an orientation of
the edges and a first side of every face. The isomorphisms `StringNet.reorient` and
`StringNet.rebase` between the spaces `StringNet.space` for two choices carry the relations
that fill the vertices in again onto these relations. This file concludes that the spaces of
the closed surface for two choices are isomorphic, by an isomorphism that commutes with the
maps `StringNet.toClosed`.

## Main results

* `StringNet.exists_linearEquiv_rebase`: two choices of first sides of the faces.
* `StringNet.exists_linearEquiv_reorient`: two orientations of the edges.
* `StringNet.exists_linearEquiv_reorientRebase`: both choices at once.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D} (h : ∀ f, M.face (base f) = M.face (base' f))

/-- **The string-net space of the closed surface does not depend on the first sides of the
faces.** For two choices `base`, `base'` of first sides, the spaces of the closed surface are
isomorphic, by an isomorphism that carries the class of an element `x` of the string-net space
of the surface without the vertices to the class of `x` with the colour of every vertex turned
around the vertex. -/
theorem exists_linearEquiv_rebase :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M o base',
      ∀ x, T (toClosed k C M o base x) = toClosed k C M o base' (rebase k o h x) :=
  ⟨Submodule.Quotient.equiv _ _ (rebase k o h) (map_rebase_crossRelations k o h), fun _ => rfl⟩

/-- **The string-net space of the closed surface does not depend on the orientation of the
edges.** For two orientations `o`, `o'` of the edges, the spaces of the closed surface are
isomorphic, by an isomorphism that carries the class of an element `x` of the string-net space
of the surface without the vertices to the class of `x` read for the other orientation. -/
theorem exists_linearEquiv_reorient (base : F → D) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M o' base,
      ∀ x, T (toClosed k C M o base x) = toClosed k C M o' base (reorient k M o o' base x) :=
  ⟨Submodule.Quotient.equiv _ _ (reorient k M o o' base) (map_reorient_crossRelations o o' base),
    fun _ => rfl⟩

/-- **The string-net space of the closed surface does not depend on the orientation of the
edges and the first sides of the faces.** For two orientations of the edges and two choices of
first sides, the spaces of the closed surface are isomorphic, by an isomorphism that commutes
with the maps from the string-net spaces of the surface without the vertices and the
isomorphism `StringNet.reorientRebase` between these. -/
theorem exists_linearEquiv_reorientRebase :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M o' base',
      ∀ x, T (toClosed k C M o base x) =
        toClosed k C M o' base' (reorientRebase k o o' h x) := by
  obtain ⟨T₁, hT₁⟩ := exists_linearEquiv_reorient k (C := C) o o' base
  obtain ⟨T₂, hT₂⟩ := exists_linearEquiv_rebase k (C := C) o' h
  exact ⟨T₁.trans T₂, fun x => by
    rw [LinearEquiv.trans_apply, hT₁, hT₂, reorientRebase, LinearEquiv.trans_apply]⟩

end StringNet

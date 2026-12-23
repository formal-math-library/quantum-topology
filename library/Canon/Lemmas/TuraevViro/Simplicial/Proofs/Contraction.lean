/-
The contraction of a labelled triangulation is the vector of a combinatorial 3-manifold.
-/
import Canon.Lemmas.FurtherNotions.TuraevViro.Proofs.RelativeTriangulation
import Canon.Lemmas.TuraevViro.Simplicial.BoundaryHom
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.Manifold

/-!
# The contraction of a labelled triangulation

The triangulation of a cobordism is a combinatorial 3-manifold whose 3-cells are the tetrahedra.
For labels on the edges the contraction of the tetrahedra is the vector of this manifold, read as a
linear map between the state spaces of the two surfaces.

## Main definitions

* `TuraevViro.RelativeTriangulation.toRelativeComplex`: the complex as a cobordism.

## Main results

* `TuraevViro.RelativeTriangulation.contraction_eq_boundaryHom`: the contraction is the vector.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat BordismB PreAbstractSimplicialComplex

namespace TuraevViro

/-- The same cobordism with other names for the maps of the vertices. -/
private def RelativeComplex.copy {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
    {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
    {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 4 → Fin m)} (R : RelativeComplex S S' L Q) {s t} (hs : R.source = s)
    (ht : R.target = t) : RelativeComplex S S' L Q where
  source := s
  target := t
  source_strictMono := hs ▸ R.source_strictMono
  target_strictMono := ht ▸ R.target_strictMono
  singleton_mem := R.singleton_mem
  isManifold := R.isManifold
  isOrientation := R.isOrientation
  boundary_faces := hs ▸ ht ▸ R.boundary_faces
  common_faces := hs ▸ ht ▸ R.common_faces
  source_orientation := hs ▸ R.source_orientation
  target_orientation := ht ▸ R.target_orientation
  disc_sides := hs ▸ ht ▸ R.disc_sides

namespace RelativeTriangulation

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (K : RelativeTriangulation W T T' L Q)

/-- The complex of a triangulation is a combinatorial manifold with the two surfaces as boundary. -/
theorem exists_relativeComplex :
    ∃ R : RelativeComplex T.closure T'.closure L.toPreAbstractSimplicialComplex Q,
      R.source = K.source ∧ R.target = K.target := by
  induction K using FurtherNotions.TuraevViro.RelativeTriangulation.induction_on with
  | relative K => exact ⟨K.relative, rfl, rfl⟩

/-- The triangulation, as a cobordism between the two triangulated surfaces. -/
def toRelativeComplex : RelativeComplex T.closure T'.closure L.toPreAbstractSimplicialComplex Q :=
  K.exists_relativeComplex.choose.copy K.exists_relativeComplex.choose_spec.1
    K.exists_relativeComplex.choose_spec.2

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The contraction of a labelled triangulation** is the vector of the combinatorial 3-manifold
with the tetrahedra as 3-cells, read as a linear map. -/
theorem contraction_eq_boundaryHom (ℓ : L.OrdEdge → SimpleClass C) :
    K.contraction k ℓ = K.toRelativeComplex.boundaryHom
      (twiceLinkEulerChar_cellGluing _ K.toRelativeComplex.isManifold) k ℓ
      ((cellManifold _).labelledInvariant k (cellOrientation _)
        (cellFirstSides _ K.toRelativeComplex.corner_mem) (cellColours _ ℓ)) := by
  let : Fintype T.triangulation.complex.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  exact K.toRelativeComplex.sum_states_eq_boundaryHom _ k ℓ fun t =>
    (hasConnectedLink K.toRelativeComplex.isOrientation.2.2.2.1 K.toRelativeComplex.isManifold
      t.verts_mem).1

end RelativeTriangulation

end TuraevViro

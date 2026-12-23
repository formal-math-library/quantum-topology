import Canon.Lemmas.Topology.MappingTorus.Basic
import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# The quotient map of the mapping torus is a presentation

The lemmas on presentations of a mapping torus are stated for an arbitrary quotient map
`X × ℝ → M` whose fibres are the orbits of the integer shifts.  This file records that the
quotient map `MappingTorusB.mk φ` is one, which makes all of them available for
`MappingTorusB φ`, and that every presentation is `MappingTorusB.mk φ` followed by a
homeomorphism.  It also installs the topological properties that the mapping torus inherits from
`X` as instances.
-/

namespace MappingTorusB

variable {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X)

/-- The quotient map `X × ℝ → MappingTorusB φ` presents the mapping torus of `φ`. -/
theorem isPresentation_mk : IsPresentation φ (mk φ) :=
  ⟨isQuotientMap_mk φ, fun a b => (mk_eq_mk_iff φ).trans (sameOrbit_iff φ a b).symm⟩

variable {φ} {M : Type*} [TopologicalSpace M] {q : X × ℝ → M}

/-- Every presentation of the mapping torus of `φ` is the quotient map `MappingTorusB.mk φ`
followed by a homeomorphism. -/
theorem exists_homeomorph_comp_mk (hq : IsPresentation φ q) :
    ∃ e : MappingTorusB φ ≃ₜ M, q = e ∘ mk φ :=
  ⟨(isPresentation_mk φ).homeomorph hq,
    funext fun a => ((isPresentation_mk φ).homeomorph_apply hq a).symm⟩

/-- A map out of `X × ℝ` presents the mapping torus of `φ` exactly when it is the quotient map
`MappingTorusB.mk φ` followed by a homeomorphism. -/
theorem isPresentation_iff_exists_homeomorph :
    IsPresentation φ q ↔ ∃ e : MappingTorusB φ ≃ₜ M, q = e ∘ mk φ :=
  ⟨exists_homeomorph_comp_mk, by
    rintro ⟨e, rfl⟩
    exact (isPresentation_mk φ).homeomorph_comp e⟩

variable (φ)

instance instCompactSpace [CompactSpace X] : CompactSpace (MappingTorusB φ) :=
  (isPresentation_mk φ).compactSpace

instance instT2Space [T2Space X] : T2Space (MappingTorusB φ) :=
  (isPresentation_mk φ).t2Space

instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (MappingTorusB φ) :=
  (isPresentation_mk φ).secondCountableTopology

instance instConnectedSpace [ConnectedSpace X] : ConnectedSpace (MappingTorusB φ) :=
  (isPresentation_mk φ).connectedSpace

instance instPathConnectedSpace [PathConnectedSpace X] : PathConnectedSpace (MappingTorusB φ) :=
  (isPresentation_mk φ).pathConnectedSpace

end MappingTorusB

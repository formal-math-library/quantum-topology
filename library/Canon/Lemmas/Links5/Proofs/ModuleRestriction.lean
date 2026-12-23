/-
The restriction of topologically free modules in the proofs is the official one.
-/
import Canon.Lemmas.Hadic.ModuleRestrict
import Canon.Published5.ModuleRestriction

/-!
# Restriction of topologically free modules

The restriction functor along an algebra map and the isomorphisms of its monoidal structure are
defined twice: officially in `Published5`, and in `Hadic.TopologicallyFreeModule` for the proofs on
quasitriangular algebras.  They agree.

## Main results

* `Links5.restrict_eq_restriction`: the restriction functors are equal.
* `Links5.restrictTensorIso_eq`, `Links5.restrictUnitIso_eq`: the isomorphisms of their monoidal
  structures are equal.
-/

universe u v w

open CategoryTheory PowerSeries

namespace Links5

open Hadic Hadic.TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {A' : Type w} [Ring A']
  [Algebra k⟦X⟧ A'] (ψ : A' →ₐ[k⟦X⟧] A)

/-- The restriction functor of the proofs is the official one. -/
theorem restrict_eq_restriction : restrict ψ = Published5.restriction ψ :=
  rfl

/-- The tensor isomorphism of the restriction functor in the proofs is the official one. -/
theorem restrictTensorIso_eq {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {Δ' : A' →ₐ[k⟦X⟧] completedTensor k A' A'}
    (h : ∀ x, completedTensorMap k ψ ψ (Δ' x) = Δ (ψ x)) (M N : TopologicallyFreeModule k A) :
    restrictTensorIso ψ h M N = Published5.restrictionTensorIso (fun x => (h x).symm) M N :=
  Iso.ext (Subtype.ext rfl)

/-- The unit isomorphism of the restriction functor in the proofs is the official one. -/
theorem restrictUnitIso_eq {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {ε' : A' →ₐ[k⟦X⟧] k⟦X⟧}
    (h : ∀ x, ε (ψ x) = ε' x) : restrictUnitIso ψ h = Published5.restrictionUnitIso h :=
  Iso.ext (Subtype.ext rfl)

end Links5

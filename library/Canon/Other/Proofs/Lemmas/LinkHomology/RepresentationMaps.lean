import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHomology

/-!
# The maps of a representation

Every representation of a cobordism has chain maps of bidegree `(0, χ)` and induces exactly one
map on the homology of diagrams of the ends.

## Main results

* `Canon.LinkCobordism.Representation.exists_maps`.
-/

noncomputable section

namespace Canon.LinkCobordism.Representation

open LinkHomology

variable {R : Type*} [CommRing R] {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁}
  {D₀ D₁ : LinkDiagram} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}

/-- Every chain map of the movie of a representation has bidegree `(0, χ)`. -/
theorem isKhovanovChainMap_of_isMovieMap (J : S.Representation) {φ : _}
    (hφ : J.movie.IsMovieMap R φ) :
    IsKhovanovChainMap R J.first J.last (eulerCharacteristic S.carrier) φ :=
  J.degree_eq_eulerCharacteristic ▸ hφ.isKhovanovChainMap

/-- A representation has degrees summing to the Euler characteristic and chain maps of that
degree, and induces a map on homology. -/
theorem exists_maps (J : S.Representation) :
    J.movie.degree = eulerCharacteristic S.carrier ∧
      (∃ φ, J.movie.IsMovieMap R φ) ∧
      (∀ φ, J.movie.IsMovieMap R φ →
        IsKhovanovChainMap R J.first J.last (eulerCharacteristic S.carrier) φ) ∧
      ∃ θ, J.IsHomologyMap R V₀ V₁ θ :=
  ⟨J.degree_eq_eulerCharacteristic, J.movie.exists_isMovieMap R,
    fun _ hφ ↦ J.isKhovanovChainMap_of_isMovieMap hφ,
    J.exists_isHomologyMap J.degree_eq_eulerCharacteristic⟩

/-- A representation induces only one map on homology. -/
theorem IsHomologyMap.eq {J : S.Representation} {θ θ' : _} (h : J.IsHomologyMap R V₀ V₁ θ)
    (h' : J.IsHomologyMap R V₀ V₁ θ') : θ = θ' :=
  h.unique J.degree_eq_eulerCharacteristic h'

end Canon.LinkCobordism.Representation

end

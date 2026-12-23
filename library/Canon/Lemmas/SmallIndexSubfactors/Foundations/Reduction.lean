/-
The standard lattice of an irreducible inclusion, as the classification uses it.
-/
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial

/-!
# The reduction to standard λ-lattices

A classification of the standard invariants of irreducible, or of extremal, inclusions of given
index is a classification of standard tracial λ-lattices: isomorphisms and dualities pass in
both directions between the inclusions and their lattices. That each such inclusion has a lattice
is in `Canon/Subfactor/SmallIndex/Proofs/StandardInvariant.lean`.

## Main results

* `SmallIndexSubfactors.haveIsomorphic_iff`, `SmallIndexSubfactors.haveDual_iff`: the relations
  read on the lattices.
* `SmallIndexSubfactors.isTemperleyLiebJones_iff`: the Temperley–Lieb–Jones property read on
  any standard invariant.
-/

open VonNeumannAlgebra (jonesIndex)

namespace SmallIndexSubfactors

open Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
  {𝔄 𝔅 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- Inclusions have isomorphic standard invariants exactly when their tracial lattices are
isomorphic. -/
theorem haveIsomorphic_iff {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    (hL' : IsStandardInvariant P Q L'.toCommutingSquareLattice) :
    HaveIsomorphicStandardInvariants N M P Q ↔ L.Isomorphic L' := by
  rw [← LambdaLattice.isomorphic_toCommutingSquareLattice_iff]
  refine ⟨?_, fun e => ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, _, _, hL, hL', e⟩⟩
  rintro ⟨ℭ, 𝔇, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', e⟩
  exact ((standardInvariant_isomorphic hL hG).trans e).trans
    (standardInvariant_isomorphic hG' hL')

/-- Two inclusions have dual standard invariants exactly when one tracial lattice is dual to the
other. -/
theorem haveDual_iff {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    (hL' : IsStandardInvariant P Q L'.toCommutingSquareLattice) :
    HaveDualStandardInvariants N M P Q ↔
      L.toCommutingSquareLattice.IsDual L'.toCommutingSquareLattice := by
  refine ⟨?_, fun d => ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, _, _, hL, hL', d⟩⟩
  rintro ⟨ℭ, 𝔇, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', d⟩
  exact d.congr (standardInvariant_isomorphic hG hL) (standardInvariant_isomorphic hG' hL')

/-- An inclusion is Temperley–Lieb–Jones exactly when one given standard invariant of it is. -/
theorem isTemperleyLiebJones_iff {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) :
    Subfactor.IsTemperleyLiebJones N M ↔ G.IsTemperleyLiebJones := by
  refine ⟨?_, fun h => ⟨𝔄, _, _, _, _, G, hG, h⟩⟩
  rintro ⟨ℭ, k₁, k₂, k₃, k₄, G₀, hG₀, hT⟩
  exact isTemperleyLiebJones_of_isomorphic (standardInvariant_isomorphic hG₀ hG) hT

end SmallIndexSubfactors

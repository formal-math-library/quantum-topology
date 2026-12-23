/-
Twisted homology depends on the coefficient representation only up to isomorphism.
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Change of the coefficient representation

For a chain complex `P` of representations of a group `G` over `k`, the complex of the
coinvariants `(A ⊗ P_n)_G` is functorial in the representation `A`.  An isomorphism `A ≅ B` of
representations therefore gives an isomorphism on the homology of these complexes
(`Rep.coinvariantsTensorHomologyMapIso`), and an equivalence of representations a linear
equivalence (`Representation.Equiv.coinvariantsTensorHomologyEquiv`).
-/

universe u

open CategoryTheory

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- An isomorphism `A ≅ B` of representations of `G` induces an isomorphism between the homology
of the complexes `(A ⊗ P_n)_G` and `(B ⊗ P_n)_G`, for every chain complex `P` of
representations. -/
noncomputable def coinvariantsTensorHomologyMapIso (P : ChainComplex (Rep k G) ℕ) {A B : Rep k G}
    (f : A ≅ B) (n : ℕ) :
    (P.coinvariantsTensorObj A).homology n ≅ (P.coinvariantsTensorObj B).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((NatIso.mapHomologicalComplex ((Rep.coinvariantsTensor k G).mapIso f) _).app P)

end Rep

namespace Representation.Equiv

variable {k G : Type u} [CommRing k] [Group G] {V W : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivalence of representations `ρ ≃ σ` of `G` induces a linear equivalence between the
homology of the complexes `(ρ ⊗ P_n)_G` and `(σ ⊗ P_n)_G`, for every chain complex `P` of
representations. -/
noncomputable def coinvariantsTensorHomologyEquiv (e : ρ.Equiv σ)
    (P : ChainComplex (Rep k G) ℕ) (n : ℕ) :
    (P.coinvariantsTensorObj (Rep.of ρ)).homology n ≃ₗ[k]
      (P.coinvariantsTensorObj (Rep.of σ)).homology n :=
  (Rep.coinvariantsTensorHomologyMapIso P (Rep.mkIso e) n).toLinearEquiv

end Representation.Equiv

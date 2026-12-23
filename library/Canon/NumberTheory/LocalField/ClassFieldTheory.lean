import Canon.NumberTheory.ClassFieldTheory.Reciprocity.MaximalAbelianExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Norm.Defs

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  (Ks : Type*) [Field Ks] [Algebra K Ks]

/-- A homomorphism `r : K^× → Gal(K^ab/K)` is a *reciprocity homomorphism* for the
nonarchimedean local field `K`, whose maximal abelian extension `K^ab` is taken inside the
separable closure `Ks`, if for every finite abelian extension `L ⊆ K^ab` of `K` the homomorphism
`a ↦ r(a)|_L` induces an isomorphism `K^×/N_{L/K}L^× ≅ Gal(L/K)`. That is, `a ↦ r(a)|_L` is
onto `Gal(L/K)` and its kernel is the norm group `N_{L/K}L^×`. No Frobenius normalisation is
imposed, as in the source.
See more: hazewinkel-formal-groups, §32.2, (32.2.1).
Catalogue: ht-def-local-reciprocity-law. -/
def IsLocalReciprocityLaw [IsNonarchimedeanLocalField K] [IsSepClosure K Ks]
    (r : Kˣ →* Gal(↥(maximalAbelianExtension K Ks)/K)) : Prop :=
  ∀ (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsAbelianGalois K L],
    Function.Surjective ((AlgEquiv.restrictNormalHom L).comp r) ∧
      ((AlgEquiv.restrictNormalHom L).comp r).ker = (Units.map (Algebra.norm K : L →* K)).range

end IsNonarchimedeanLocalField

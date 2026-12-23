import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.StackMaps
import Canon.Lemmas.MainEquivalence.Isogeny.TwistEquivalences
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.MainEquivalence.IsogenyHom

/-!
# Bundles of isomorphic groups

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_bunStackMap`: isomorphic groups have equivalent
  stacks of bundles.
-/

universe u

open CategoryTheory AlgebraicGeometry LanglandsTheory.BunPicard ClassicalLanglands

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- **Isomorphic groups have equivalent stacks of bundles.** -/
theorem isPointEquivalence_bunStackMap {k H₁ H₂ : Type u} [Field k] [CommRing H₁]
    [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
    [Algebra.FiniteType k H₂] (X : Over (Spec (CommRingCat.of k))) {φ : H₂ →ₐc[k] H₁}
    (hφ : Function.Bijective φ) : IsPointEquivalence (bunStackMap X (isogenyHom φ)) := by
  let e := BialgEquiv.ofBijective φ hφ
  let ψ : H₁ →ₐc[k] H₂ := e.symm
  have h₁ : (φ : H₂ →ₐ[k] H₁).comp (ψ : H₁ →ₐ[k] H₂) = .id k H₁ := AlgHom.ext e.apply_symm_apply
  have h₂ : (ψ : H₁ →ₐ[k] H₂).comp (φ : H₂ →ₐ[k] H₁) = .id k H₂ := AlgHom.ext e.symm_apply_apply
  obtain ⟨α⟩ := _root_.MainEquivalence.nonempty_bunStackMap_retract_iso X
    ((algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec h₁).trans algHomEquivSpec_id))
  obtain ⟨β⟩ := _root_.MainEquivalence.nonempty_bunStackMap_retract_iso X
    ((algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec h₂).trans algHomEquivSpec_id))
  exact .of_inverse α.hom β.hom

end SatakeTheory.MainEquivalence

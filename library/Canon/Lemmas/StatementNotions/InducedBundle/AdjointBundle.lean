import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction

/-!
# Adjoint bundles and isomorphisms of structure groups

Extension of the structure group along an isomorphism keeps the adjoint bundle.

## Main results

* `StatementNotions.nonempty_adjointBundle_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral
open ClassicalLanglands hiding associatedBundle

namespace StatementNotions

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- The differential of an isomorphism is an isomorphism. -/
def pointDerivationEquiv (π : H ≃ₐc[k] H') : PointDerivation k H ≃ₗ[k] PointDerivation k H' where
  __ := (PointDerivation.map (π.symm : H' →ₐc[k] H)).toLinearMap
  invFun := PointDerivation.map (π : H →ₐc[k] H')
  left_inv ξ := PointDerivation.ext fun a => congrArg (PointDerivation.toForm k H ξ) (π.left_inv a)
  right_inv ξ :=
    PointDerivation.ext fun a => congrArg (PointDerivation.toForm k H' ξ) (π.right_inv a)

variable {Y : Over (Spec (CommRingCat.of k))} {π : H ≃ₐc[k] H'}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- Torsors with a map along an isomorphism of groups have isomorphic adjoint bundles. -/
theorem nonempty_adjointBundle_iso (w : TorsorMapAlong (π : H →ₐc[k] H') P' P) :
    Nonempty (P.adjointBundle ≅ P'.adjointBundle) := by
  let e := pointDerivationEquiv π
  have he (v : PointDerivation k H) :
      (AlgHom.id k H').toLinearMap.lTensor _ (adjointCoact k H' (e v)) =
        e.toLinearMap.rTensor H'
          (((π : H →ₐc[k] H') : H →ₐ[k] H').toLinearMap.lTensor _ (adjointCoact k H v)) := by
    have h := rTensor_map_adjointCoact (π : H →ₐc[k] H') (e v)
    rw [show PointDerivation.map (π : H →ₐc[k] H') (e v) = v from e.left_inv v] at h
    rw [← h, ← LinearMap.rTensor_comp_apply, AlgHom.toLinearMap_id, LinearMap.lTensor_id,
      show e.toLinearMap ∘ₗ (PointDerivation.map (π : H →ₐc[k] H')).toLinearMap = LinearMap.id from
        LinearMap.ext e.right_inv, LinearMap.rTensor_id]
  exact ⟨@asIso _ _ _ _ _ (isIso_inducedHom (V := adjointComodule k H)
    (V' := adjointComodule k H') Y.hom P.proj.left P'.proj.left P.schemeAct P.schemeAct_proj
    P'.schemeAct P'.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H')
    ((π : H →ₐc[k] H') : H →ₐ[k] H') w.changeFactor_comp e he Function.injective_id
    P.isTorsorAction P'.isTorsorAction)⟩

end StatementNotions

end

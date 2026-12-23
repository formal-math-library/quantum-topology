import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.MainEquivalence.FreeAtlas

/-!
# Degrees of bundles of a given type

A bundle for a Borel subgroup whose bundle for the torus has given degrees is a reduction of the
bundle that it induces, so this has the given Borel degree.

## Main result

* `MainEquivalence.hasBorelDegree_of_type`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsTheory.BunPicard
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- **The Borel degree of a bundle of a given type.** -/
theorem MainEquivalence.hasBorelDegree_of_type {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Algebra.FiniteType k (AddMonoidAlgebra k Λ)]
    {X : Over (Spec (CommRingCat.of k))} (hH : IsReductive k H) {P : BorelTorus k H Λ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {V : BunPoint X P.torusGroup} {d : Λ →+ ℤ}
    (hd : ∀ χ, HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) (d χ))
    (E : BundlesOfType X (groupMap r) V) :
    HasBorelDegree P ((inducedFunctor X P.borelInclusion).obj E.right) d := by
  classical
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  refine ⟨E.right.torsor, inducedAlong (groupMap r) E.right.torsor,
    toInducedAlong P.borelInclusion E.right.torsor, toInducedAlong (groupMap r) E.right.torsor,
    ⟨(toInducedAlong_proj _ _).trans (Category.comp_id _).symm, act_toInducedAlong _ _⟩,
    (inducesTorusTorsor_iff hinj hr).2 ⟨(toInducedAlong_proj _ _).trans (Category.comp_id _).symm,
      act_toInducedAlong _ _⟩, fun χ => hasFibreDegree_of_mapOver E.hom.torsor (hd χ)⟩

end

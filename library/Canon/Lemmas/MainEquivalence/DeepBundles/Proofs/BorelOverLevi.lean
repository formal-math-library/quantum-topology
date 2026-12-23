import Canon.Lemmas.MainEquivalence.DeepBundles.NegativeLines
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.BorelCohomologyFrames
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalTypes

/-!
# The universal bundle for a Borel subgroup over one for that of a Levi subgroup

## Main results

* `MainEquivalence.exists_isInitial_borelToLevi`: if the lines of the roots outside the Levi
  subgroup have negative degree, then the bundles for the Borel subgroup over a given bundle for
  that of the Levi subgroup have an initial object, and its algebra is a polynomial ring.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry BunUnipotent ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open LanglandsTheory.BunPicard LanglandsSpectral SatakeTheory.Parabolic TensorProduct
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver finiteType_addMonoidAlgebra

/-- **The universal bundle for a Borel subgroup over one for that of a Levi subgroup**, if the lines
of the roots outside the Levi subgroup have negative degree. -/
theorem exists_isInitial_borelToLevi {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {P : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P l).borel}
    (hr' : ∀ f, (leviBorelTorus hH P l).productHom (r' f) = f ⊗ₜ[k] 1)
    {a : H ⧸ attractorIdeal (innerAction P.torus) l →ₐc[k] H ⧸ P.borel}
    {q : (H ⧸ fixedIdeal (innerAction P.torus) l) ⧸ (leviBorelTorus hH P l).borel →ₐc[k]
      H ⧸ P.borel}
    (hq : IsPullback (groupMap a) (groupMap q) (parabolicToLevi (innerAction P.torus) l)
      (leviBorelTorus hH P l).borelInclusion)
    {V : BunPoint X P.torusGroup} (hk : Function.Bijective (algebraMap k V.algebra)) {d : Λ →+ ℤ}
    (hd : ∀ χ, HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) (d χ))
    (hα : ∀ α ∈ P.positiveRoots, 0 < l α → d α < 0) (e : BundlesOfType X (groupMap r') V) :
    ∃ (E : BundlesOfType X (groupMap q) e.right) (n : ℕ) (x : Fin n → E.right.algebra),
      IsFreeExtension E.hom.map x ∧ Nonempty (Limits.IsInitial E) := by
  classical
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) := .of_finiteType.1 inferInstance
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_finiteType.1 inferInstance
  have : Algebra.FiniteType k (H ⧸ attractorIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ attractorIdeal (innerAction P.torus) l) :=
    .of_finiteType.1 inferInstance
  have hL : IsReductive k (H ⧸ fixedIdeal (innerAction P.torus) l) := by
    obtain ⟨ι, _, D, b, R, -, -, -, _, -⟩ := P.exists_cellDatum hH
    exact isReductive_fixed R l
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨𝒞⟩ := nonempty_twistedCoordinates P.torus l
  have h (d) := exists_isCohomologyFrame_of_type hL hr' (𝒞.isComatrix d) hk (restriction C V)
    (sections_matrix_eq_bot C hH hl hk hd hα 𝒞 d) e (restriction C _)
  exact exists_isInitial_of_isPullback_of_isCohomologyFrame (inclusionHom_leviHom _ l)
    (exists_homAlong_comp_eq_id _) 𝒞 hq _ h

end MainEquivalence

end

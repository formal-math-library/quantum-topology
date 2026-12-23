import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SplitCoefficients
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.BorelOverLevi
import Canon.Lemmas.MainEquivalence.Push.LeviContraction

/-!
# Coefficients at the edge of a deep stratum

Let `M` be a Levi subgroup of a reductive group. At the edge of a deep stratum the bundles for the
Borel subgroup of a given type come from that of `M`. So the coefficient of a half-twisted crystal
that vanishes below the stratum is one of its restriction to the stack of bundles for `M`.

## Main result

* `MainEquivalence.exists_coefficient_iso_levi`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard DerivedGeometry
open SatakeTheory.Parabolic SatakeTheory.MainEquivalence LanglandsStatement

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Coefficients at the edge of a deep stratum** are those of the restriction to the Levi bundles,
if the lines of the roots outside the Levi subgroup have negative degree. -/
theorem exists_coefficient_iso_levi (hH : IsReductive k H) {P : BorelTorus k H Λ} {l : Λ →+ ℤ}
    (hl : P.IsDominant l) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P l).borel}
    (hr' : ∀ f, (leviBorelTorus hH P l).productHom (r' f) = f ⊗ₜ[k] 1)
    {s : H ⧸ P.borel →ₐc[k] _ ⧸ (leviBorelTorus hH P l).borel}
    (hs : ∀ x : H, s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x))
    (h' : groupMap s ≫ groupMap r = groupMap r') {L : StackLine (bunStack X P.ambientGroup)}
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion) :
    ∃ (rt' : BunPoint X (leviBorelTorus hH P l).borelGroup ⥤ (squareRootGerbe (L.pullback
        (bunStackMap X (leviInclusion (innerAction P.torus) l)))).obj)
      (i' : rt' ⋙ (squareRootGerbeProj _).toFunctor ≅
        inducedFunctor X (leviBorelTorus hH P l).borelInclusion),
      ∀ {V : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra],
        Function.Bijective (algebraMap k V.algebra) → ∀ {d : Λ →+ ℤ},
        (∀ χ, HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) (d χ)) →
        (∀ α ∈ P.positiveRoots, 0 < l α → d α < 0) →
      ∀ {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
        (hψ : ∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
        {ψ' : ∀ E : BundlesOfType X (groupMap r') V, E.right.algebra}
        (hψ' : ∀ {E E' : BundlesOfType X (groupMap r') V} (m : E ⟶ E'),
          m.right.map (ψ' E) = ψ' E'),
        (∀ (E : BundlesOfType X (groupMap r) V) (E' : BundlesOfType X (groupMap s) E.right),
          ψ' ((E.tower h').obj E') = E'.hom.map (ψ E)) →
      ∀ {b : BundlesOfType X (groupMap r) V} [Algebra.Smooth k ((squareRootGerbe L).p.obj
          ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))],
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b →
      ∀ {e : BundlesOfType X (groupMap r') V} [Algebra.Smooth k ((squareRootGerbe _).p.obj
          ((CoefficientDatum.ofRoots i' V ψ' hψ').point.obj e))],
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r') V) e →
      ∀ {U : ObjectProperty (bunStack X P.ambientGroup).obj}, (bunStack X _).IsOpenPart U →
        (∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X P.borelInclusion).obj E.right) →
            ∃ W : BunPoint X (leviBorelTorus hH P l).borelGroup,
              Nonempty (E.right ≅ (inducedFunctor X (groupMap s)).obj W)) →
        ∃ m : ℤ, Nonempty ((vanishingHalfTwisted L U).ι ⋙
          (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅ (vanishingHalfTwisted L U).ι ⋙
            pullHalfTwisted (bunStackMap X (leviInclusion (innerAction P.torus) l)) (.refl _) ⋙
              (CoefficientDatum.ofRoots i' V ψ' hψ').coefficient e ⋙ shiftFunctor _ m) := by
  have key := exists_borelToLevi hH P hl
  obtain ⟨a, q, s₁, -, -, hq, hsq, hs₁, -, hrr⟩ := key
  have hs' : s₁ = s := BialgHom.coe_toAlgHom_injective <|
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x => (hs₁ x).trans (hs x).symm)
  subst hs'
  have h := (hrr hr hr').1
  have hj : groupMap s₁ ≫ P.borelInclusion = (leviBorelTorus hH P l).borelInclusion ≫
      leviInclusion (innerAction P.torus) l :=
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext hs₁)).trans
      (algHomEquivSpec_comp _ _))
  have key := exists_coefficient_iso_inverseImage i h h' hsq hj
  obtain ⟨rt', i', K⟩ := key
  refine ⟨rt', i', fun {V} _ hk d hd hα ψ hψ ψ' hψ' H b _ hb e _ he U hU hE => ?_⟩
  have key := exists_isInitial_borelToLevi hH hl hr' hq hk hd hα e
  obtain ⟨E₀, n, x, hx, hE₀⟩ := key
  exact K hψ hψ' H hb he hx hE₀ hU hE

end MainEquivalence

end

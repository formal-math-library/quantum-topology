import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantTerm
import Canon.Lemmas.MainEquivalence.Push.LeviContraction
import Canon.Lemmas.MainEquivalence.Push.ZeroSection

/-!
# Coefficients at the section zero

Let `μ` be a dominant cocharacter, `P` its parabolic subgroup and `M` its Levi subgroup. When the
section of the push that `μ` gives is zero, the function on the bundles for the Borel subgroup of
`G` comes from the bundles for the Borel subgroup of `M`. So the coefficient of a crystal on the
bundles for `G` is a coefficient for `M` of its constant term along `P`.

## Main results

* `MainEquivalence.TypePush.exists_coefficient_iso_of_zero`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra
open SatakeTheory.Parabolic TensorProduct DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor
open SatakeTheory.MainEquivalence HopfAlgebra.BorelTorus PositiveGradedBialgebra
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The coefficient at the section zero** is a coefficient for the Levi subgroup of the constant
term. -/
theorem TypePush.exists_coefficient_iso_of_zero {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {P : BorelTorus k H Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P μ).borel}
    (hr' : ∀ f, (leviBorelTorus hH P μ).productHom (r' f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hcμ : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp P.torusRestriction))
    {L : StackLine (bunStack X P.ambientGroup)}
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {V V₀ : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra] {t : TypePush c' V V₀}
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) V₀, E.right.algebra}
    {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (h : t.IsPullbackFunction c ψ ψ₀) {b : BundlesOfType X (groupMap r) V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b) {s : H ⧸ P.borel →ₐc[k] _}
    (hs : ∀ x : H, s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x))
    (h' : groupMap s ≫ groupMap r = groupMap r')
    {c₀ : Contraction (leviBorelTorus hH P μ).borelGroup} (hc₀ : c₀.IsCompatible c' (groupMap r'))
    (hcs : c₀.IsCompatible c (groupMap s))
    (ht : (t.sec.smul (v := ⟨V.algebra, t.line⟩) 0).toFun = t.sec.toFun)
    {ψ₀' : ∀ E : BundlesOfType X (groupMap r') V₀, E.right.algebra}
    (hψ₀ : ∀ (E : BundlesOfType X (groupMap r) V₀) (E' : BundlesOfType X (groupMap s) E.right),
      ψ₀' ((E.tower h').obj E') = E'.hom.map (ψ₀ E))
    {ψ' : ∀ E : BundlesOfType X (groupMap r') V, E.right.algebra}
    (hψ' : t.IsPullbackFunction c₀ ψ' ψ₀')
    {e : BundlesOfType X (groupMap r') V} [Algebra.Smooth k e.right.algebra]
    (he : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r') V) e) :
    ∃ (p : BundlesOfType X (parabolicToLevi (innerAction P.torus) μ)
        ((inducedFunctor X (leviBorelTorus hH P μ).borelInclusion).obj e.right) ⥤
          (squareRootGerbe L).obj)
      (κ : p ⋙ (squareRootGerbeProj L).toFunctor ≅ StructuredArrow.proj _ _ ⋙
        inducedFunctor X (parabolicInclusion (innerAction P.torus) μ))
      (E : BundlesOfType X (parabolicToLevi (innerAction P.torus) μ) _)
      (_ : Algebra.Smooth k (CoefficientDatum.untwisted _ p κ).type.algebra)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj
        ((CoefficientDatum.untwisted _ p κ).point.obj E))),
      IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction P.torus) μ) _) E ∧
        Nonempty ((CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
          (CoefficientDatum.untwisted _ p κ).coefficient E ⋙ exponentialTwist (ψ' e) ⋙
            directImage e.hom.map.hom) := by
  have key := exists_borelToLevi hH P hμ
  obtain ⟨a, q, s₁, c₁, ha, hP, hsq, hs₁, hc₁, hrr⟩ := key
  have hs' : s₁ = s := BialgHom.coe_toAlgHom_injective <|
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x => (hs₁ x).trans (hs x).symm)
  subst hs'
  have hq := (hrr hr hr').1
  exact (CoefficientDatum.ofRoots i V ψ hψ).exists_coefficient_iso_of_isPullback hq ha hP
    (leviToParabolic_parabolicToLevi _ _) hb he
    (h.apply_tower_of_zero hq hc₀ hsq h' hcs (hc₁ c hcμ).2 ht hψ₀ hψ' e)

end MainEquivalence

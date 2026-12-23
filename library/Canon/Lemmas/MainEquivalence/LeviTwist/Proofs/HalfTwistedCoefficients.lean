import Canon.Lemmas.MainEquivalence.DeepBundles.ConstantAtlas
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.RootCoefficients

/-!
# Coefficients of inverse images with respect to lines that differ by a square

Half-twisted crystals on the stack of `G`-bundles have an inverse image on that of `M`-bundles with
respect to the inverse image of the line, and one with respect to a line that differs from it by a
square.  For bundles of a constant type both have the same coefficients, on every free atlas.

## Main results

* `MainEquivalence.nonempty_coefficient_iso_halfTwistedAlong`: Borel subgroups.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard TensorProduct SatakeTheory SatakeTheory.MainEquivalence
open MainEquivalence.LeviTwist

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Over the ground field a free extension is a polynomial algebra. -/
theorem exists_iso_mvPolynomial_of_bijective {A B : CommAlgCat.{u} k} {f : A ⟶ B} {n : ℕ}
    {x : Fin n → B} (hx : BunUnipotent.IsFreeExtension f x)
    (hA : Function.Bijective (algebraMap k A)) :
    Nonempty (B ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) := by
  obtain ⟨σ, -⟩ := hx.exists_iso_mvPolynomial
  exact ⟨σ.symm ≪≫ CommAlgCat.isoMk (MvPolynomial.mapAlgEquiv (Fin n)
    (AlgEquiv.ofBijective (Algebra.ofId k A) hA)).symm⟩

variable [IsAlgClosed k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The coefficients of both inverse images** agree on every free atlas if there is one over a
polynomial algebra. -/
theorem nonempty_coefficient_iso_of_isFreeAtlas {X P M T G : Over (Spec (.of k))} [GrpObj P]
    [GrpObj M] [GrpObj T] [GrpObj G] {π : P ⟶ T} [IsMonHom π] [IsAffineHom T.hom] [Flat T.hom]
    [LocallyOfFinitePresentation T.hom] {j : P ⟶ M} [IsMonHom j] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom]
    (J : (bunStack X M).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory)
    {L : StackLine (bunStack X G)} {N R : StackLine (bunStack X M)}
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J))
    {rt : BunPoint X P ⥤ (squareRootGerbe (L.pullback J)).obj}
    (i : rt ⋙ (squareRootGerbeProj (L.pullback J)).toFunctor ≅ inducedFunctor X j)
    {rt' : BunPoint X P ⥤ (squareRootGerbe N).obj}
    (i' : rt' ⋙ (squareRootGerbeProj N).toFunctor ≅ inducedFunctor X j)
    {V : BunPoint X T} [Algebra.Smooth k V.algebra]
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (hV : Function.Bijective (algebraMap k V.algebra))
    (h₀ : ∃ (b₀ : BundlesOfType X π V) (n : ℕ) (x : Fin n → b₀.right.algebra),
      BunUnipotent.IsFreeExtension b₀.hom.map x ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X π V) b₀)
    {b : BundlesOfType X π V} (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b)
    [Algebra.Smooth k ((squareRootGerbe (L.pullback J)).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe N).p.obj
      ((CoefficientDatum.ofRoots i' V ψ hψ).point.obj b))] :
    Nonempty (pullHalfTwisted J (.refl _) ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (halfTwistedAlong J ε) ⋙ (CoefficientDatum.ofRoots i' V ψ hψ).coefficient b) := by
  obtain ⟨b₀, n, x, hx, hb₀⟩ := h₀
  obtain ⟨σ⟩ := exists_iso_mvPolynomial_of_bijective hx hV
  have : Algebra.Smooth k (CommAlgCat.of k (MvPolynomial (Fin n) k)) :=
    (isMonomialBasis_mvPolynomial (Fin n) k).smooth
  have h₁ : Algebra.Smooth k ((squareRootGerbe (L.pullback J)).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b₀)) :=
    .of_equiv (CommAlgCat.algEquivOfIso
      ((bunStack X M).p.mapIso (i.app b₀.right) ≪≫ σ).symm)
  have h₂ : Algebra.Smooth k ((squareRootGerbe N).p.obj
      ((CoefficientDatum.ofRoots i' V ψ hψ).point.obj b₀)) :=
    .of_equiv (CommAlgCat.algEquivOfIso
      ((bunStack X M).p.mapIso (i'.app b₀.right) ≪≫ σ).symm)
  obtain ⟨e₁⟩ := CoefficientDatum.nonempty_coefficient_iso (D := .ofRoots i V ψ hψ) hb hb₀
  obtain ⟨e₂⟩ := CoefficientDatum.nonempty_coefficient_iso (D := .ofRoots i' V ψ hψ) hb₀ hb
  obtain ⟨e⟩ := nonempty_coefficient_iso_rootTwist J ε i i' hψ σ
  exact ⟨Functor.isoWhiskerLeft _ e₁ ≪≫ e ≪≫ Functor.isoWhiskerLeft _ e₂⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Coefficients for a Borel subgroup** of inverse images with respect to lines that differ by a
square. -/
theorem nonempty_coefficient_iso_halfTwistedAlong {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) {P : BorelTorus k H Λ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {G : Over (Spec (.of k))} [GrpObj G]
    (J : (bunStack X P.ambientGroup).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory)
    {L : StackLine (bunStack X G)} {N R : StackLine (bunStack X P.ambientGroup)}
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J))
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe (L.pullback J)).obj}
    (i : rt ⋙ (squareRootGerbeProj (L.pullback J)).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {rt' : BunPoint X P.borelGroup ⥤ (squareRootGerbe N).obj}
    (i' : rt' ⋙ (squareRootGerbeProj N).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {V : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra]
    (hV : Function.Bijective (algebraMap k V.algebra))
    {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {b : BundlesOfType X (groupMap r) V}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b)
    [Algebra.Smooth k ((squareRootGerbe (L.pullback J)).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe N).p.obj
      ((CoefficientDatum.ofRoots i' V ψ hψ).point.obj b))] :
    Nonempty (pullHalfTwisted J (.refl _) ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (halfTwistedAlong J ε) ⋙ (CoefficientDatum.ofRoots i' V ψ hψ).coefficient b) :=
  nonempty_coefficient_iso_of_isFreeAtlas J ε i i' hψ hV
    (exists_isFreeAtlas_borel_constant hH P hr hV) hb

end MainEquivalence

end

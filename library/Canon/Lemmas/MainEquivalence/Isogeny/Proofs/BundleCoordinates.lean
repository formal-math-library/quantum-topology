import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.JoinedFamilies
import Canon.Lemmas.MainEquivalence.Kunneth.BundleFamilies
import Canon.Lemmas.MainEquivalence.Kunneth.ConstantProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleBases
import Canon.Lemmas.MainEquivalence.Kunneth.ZeroProducts

/-!
# Families of sheaves along products with the bundles of an affine space

Let the bundles of a family over an affine space be joined to the trivial bundle.  Then inverse
images of families of sheaves on chains of modifications for a product of groups, along the products
of chains for the first group with these bundles, are those along the inclusion of that group.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_bundleFunctor`,
  `MainEquivalence.areNaturallyEquivalentOver_halfTwisted_bundleFunctor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra InfinityCat LanglandsStatement SatakeTheory
open scoped MonObj

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {φ : H →ₐc[k] H₁}
  (h₁ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₁ : H₁ →ₐ[k] H) = 𝟙 (hopfGroup k H₁))
  (h₂ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H) =
    (1 : hopfGroup k H₁ ⟶ hopfGroup k H₂))
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H₁]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H₁)]
  (p : LieProduct φ₁ φ₂) {ρ : LieRetraction φ} (hρ : ρ.map = lieMap φ₁) (hH₁ : IsReductive k H₁)
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : BunPoint X (hopfGroup k H₂)} (hP : HasTrivialLine P) {n : ℕ}
  (e : MvPolynomial (Fin n) k ≃ₐ[k] P.algebra)

include h₁ h₂ hρ hP

/-- **Inverse images of families of sheaves along products with the bundles of an affine space** are
those along the inclusion of the first group. -/
theorem areNaturallyEquivalentOver_bundleFunctor :
    AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      (sheafFamily.pullback
        (coordinateMap (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor)))
        (coordinateMap_toOperation (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor)))
        (coordinateMap_toAlgebras (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor))))
      (localHeckePullback (ρ.detTransfer hH₁ hH) X ≫
        datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) := by
  obtain ⟨Q, hQ, ⟨m⟩, s, hs⟩ := hP
  obtain ⟨e', S, hS, h₀⟩ := exists_chainCoordinates_hom (H₁ := H₁) (X := X) e
  obtain ⟨β, hβ⟩ := exists_bundleFunctor_hom p hH₁ hH m e e' S hS
  have hs' : (X ◁ testHom (affinePoint e (0 : Fin n → CommAlgCat.of k k)) ≫ s) ≫ Q.proj =
      X ◁ testHom (affinePoint e' (0 : Fin (n + 1) → CommAlgCat.of k k)) := by
    rw [Category.assoc, hs, h₀, PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp]
  let R : CommAlgCat.{u} k := .of k (Polynomial P.algebra)
  exact areNaturallyEquivalentOver_coordinateMap_isogeny hH₁ hH
    (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor))
    (bundleFunctor_toBase (R := R) e' (p.detExtension hH₁ hH Q))
    (fun m i _ _ _ => exists_hom_zeroElement p hH₁ hH (R := R) e' hQ m i) S β hβ
    (ρ.detTransfer hH₁ hH) (zeroProducts h₁ h₂ p ρ hρ hH₁ hH (R := R) e' hs')
    (isHomLift_zeroProducts h₁ h₂ p ρ hρ hH₁ hH (R := R) e' hs')

/-- Half-twisted sheaves pulled back along products with the bundles of an affine space. -/
theorem areNaturallyEquivalentOver_halfTwisted_bundleFunctor {K : SSet.{u + 1}}
    (T : K ⟶ automorphicFamily k H X) :
    AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      (T ≫ (automorphicFamily k H X).ι ≫ sheafFamily.pullback
        (coordinateMap (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor)))
        (coordinateMap_toOperation (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor)))
        (coordinateMap_toAlgebras (bundleFunctor_toBase e (p.detExtension hH₁ hH P.torsor))))
      ((T ≫ isogenyPullback (ρ.detTransfer hH₁ hH) X) ≫ (automorphicFamily k H₁ X).ι ≫
        datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) :=
  CatTransfer.areNaturallyEquivalentOver_comp_left (T ≫ (automorphicFamily k H X).ι)
    (areNaturallyEquivalentOver_bundleFunctor h₁ h₂ p hρ hH₁ hH hP e)

end MainEquivalence

end

import Canon.Lemmas.MainEquivalence.Isogeny.GlobalChains
import Canon.Lemmas.MainEquivalence.Kunneth.CurveBundles
import Canon.Lemmas.MainEquivalence.Kunneth.PairTransfer

/-!
# First factors of products with a fixed torsor on chains on the curve

Let a group be the product of two.  The bundles of a chain of modifications on the curve for the
first group are induced from their products with the inverse images of a bundle of the second.

## Main definitions and results

* `MainEquivalence.CurveBundles.leftFactor`: the first factors.
* `MainEquivalence.CurveBundles.map_leftFactor`: the maps of first factors.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (PairMaps)

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {A B : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}

namespace CurveBundles

variable (T : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) A a)
  (S : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) B b)

/-- **The first factors** of the products are induced from them. -/
abbrev leftFactor : InducedGlobalBundles φ₁ T.chain where
  torsor := A.torsor
  restrict := A.restrict
  restrict_refl := A.restrict_refl
  restrict_trans := A.restrict_trans
  along n := ⟨(T.along n).left, (T.along n).left_proj, (T.along n).act_left⟩
  restrict_along h := PairMaps.mapOver_left _ _ (restrictDomain_domainPoint A a h) _

/-- The map of products of a map of chains has this map of first factors. -/
theorem map_leftFactor (f : GlobalChain.Hom A B) (h : a ≫ f.map = b) :
    T.leftFactor.map S.leftFactor (T.map S f h) = f :=
  GlobalChain.Hom.ext' rfl rfl fun n => (GlobalChain.comp_restrict_self (A := A) _ _).trans
    (hom_ext_along (S.leftFactor.along n) ((T.leftFactor.along_mapTorsor S.leftFactor
      (T.map S f h) n).trans (PairMaps.mapOver_left _ _ (liftDomain_domainPoint f h n) _)))

end CurveBundles

end MainEquivalence

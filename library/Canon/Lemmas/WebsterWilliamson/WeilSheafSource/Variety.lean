import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.ConstructibleSystems
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.EtaleRestriction
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.GeometricFrobenius

/-!
# Constructible Weil sheaves on a variety

Let `X` be a separated scheme of finite type over a finite field, and let `F` be an algebraic
extension of the field, such as its algebraic closure. The constructible Weil sheaves on `X` are the
constructible `ℓ`-adic sheaves `M` on the étale site of the base change of `X` to `F` with a
Frobenius map: an isomorphism `Fr^* M ≅ M`, where `Fr` is the Frobenius morphism, which is linear
over `F`.

## Main definitions

* `WebsterWilliamson.SmallSite.toFrobeniusPair p X F R ℓ`: the `ℓ`-adic sheaf of a constructible
  Weil sheaf, with its Frobenius map.

## Main results

* `WebsterWilliamson.SmallSite.isEquivalence_toFrobeniusPair`
-/

open CategoryTheory AlgebraicGeometry EtaleDuality
open Endofunctor.Algebra (mapInvertible isEquivalence_mapInvertible)

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (F : Type) [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The restriction to the étale site takes the inverse image under the Frobenius automorphism to
the inverse image under the Frobenius morphism. -/
def etaleFrobeniusIso : etaleModules X F R ⋙ EtaleSheaf.pull R (geometricFrobenius p X F) ≅
    (conj (Chart.frobenius k F).symm).sheafPushforwardContinuous (ModuleCat.{0} R)
      (lisseEtaleTopology (schemeStack X) F) (lisseEtaleTopology (schemeStack X) F) ⋙
        etaleModules X F R :=
  Functor.isoWhiskerLeft _ (pullGeometricFrobeniusIso p X F R) ≪≫
    (conjIso X F (Chart.frobenius k F).symm R).symm

/-- The restriction of projective systems to the étale site takes the inverse image under the
Frobenius automorphism to the inverse image under the Frobenius morphism. -/
def systemFrobeniusIso : (Functor.whiskeringRight ℕᵒᵖ _ _).obj (etaleModules X F R) ⋙
    systemPull R (geometricFrobenius p X F) ≅ frobeniusPullback (schemeStack X) F R ⋙
      (Functor.whiskeringRight ℕᵒᵖ _ _).obj (etaleModules X F R) :=
  whiskeringRightSquareIso ℕᵒᵖ (etaleFrobeniusIso p X F R)

variable [QuasiCompact X.hom] (ℓ : ℕ)

/-- The `ℓ`-adic sheaf on the base change of `X` with its Frobenius map that belongs to a
constructible Weil sheaf on `X`. -/
def toFrobeniusPair :
    (Charts.IsConstructible (S := schemeStack X) (F := F) (R := R) ℓ).FullSubcategory ⥤
      FrobeniusPair ℓ R p X F :=
  toConstructibleSystem (schemeStack X) F R ℓ ⋙
    mapInvertible _ (systemFrobeniusIso p X F R) fun _ ↦ ellAdicSheaf_etaleModules

/-- **Constructible Weil sheaves on a variety.** The constructible Weil sheaves on a variety over a
finite field are the constructible `ℓ`-adic sheaves on the étale site of its base change with a
Frobenius map. -/
theorem isEquivalence_toFrobeniusPair [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] :
    (toFrobeniusPair p X F R ℓ).IsEquivalence := by
  have := @isEquivalence_mapInvertible _ _ _ _ _ _ (Weil.IsConstructible ℓ) (ellAdicSheaf ℓ R _) _
    (systemFrobeniusIso p X F R) (fun _ ↦ ellAdicSheaf_etaleModules)
    (fun _ ↦ isConstructible_conj _) (isEquivalence_restrictEtale X F R ℓ)
  exact Functor.isEquivalence_trans _ _

end WebsterWilliamson.SmallSite

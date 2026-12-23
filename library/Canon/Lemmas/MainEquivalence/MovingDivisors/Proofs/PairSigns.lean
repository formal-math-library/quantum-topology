import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledPairs
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootPairs

/-!
# The sign of the first root of a pair

## Main definition

* `SatakeTheory.MainEquivalence.pairSign`: the change of sign of the root of the first bundle.

## Main result

* `SatakeTheory.MainEquivalence.hoCentre_app_eq_id_of_detected`: automorphisms of crystals that are
  trivial after an inverse image.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands LanglandsStatement MainEquivalence
open LanglandsSpectral LanglandsTheory MonoidalCategory CartesianMonoidalCategory DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback qcohHo)

namespace SatakeTheory.MainEquivalence

/-- **Automorphisms of the points that are trivial on a crystal** `M₀` are trivial on `M` if
endomorphisms of `M` are seen on a map from `M₀` to the inverse image of `M`. -/
theorem hoCentre_app_eq_id_of_detected {k : Type u} [Field k] [CharZero k]
    {A B : ClassicalPrestack k} {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {β : A.baseCenter} {γ : B.baseCenter} (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    [SSet.Quasicategory (Prestack.QCoh A.deRham : SSet.{u + 1})]
    [SSet.Quasicategory (Prestack.QCoh B.deRham : SSet.{u + 1})]
    {M₀ : qcohHo.obj (op A.deRham)} {M : qcohHo.obj (op B.deRham)}
    (hM₀ : (A.hoCentre β).app M₀ = 𝟙 M₀) {e : M₀ ⟶ (sheafPullback (deRhamMap F)).obj M}
    (he : ∀ f g : M ⟶ M, e ≫ (sheafPullback (deRhamMap F)).map f =
      e ≫ (sheafPullback (deRhamMap F)).map g → f = g) : (B.hoCentre γ).app M = 𝟙 M := by
  refine he _ _ ?_
  rw [sheafPullback_map_hoCentre_app F β γ h, CategoryTheory.Functor.map_id, Category.comp_id]
  refine ((A.hoCentre β).naturality e).trans ?_
  exact (congrArg (· ≫ e) hM₀).trans (Category.id_comp _)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  (p : U ⟶ (algSpec (.of k)).obj (op S)) (v : U ⟶ X)

/-- The change of sign of the root of the first bundle of a pair. -/
def pairSign : (rootedPairsOff L p v).baseCenter :=
  firstCentre (restrictRoots L p v) (gerbeCentre (lineOver L S)) fun _ =>
    (restrictBundles p (hopfGroup k H) v).map_id _

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.MainEquivalence.DirectImages.Multiples
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.IsolatedCovectors

/-!
# Local points of a covector

Let `E` be a crystal on a product `T × Z` and `θ` a covector of `Z`.  The covectors of the direct
image of `E` on `Z` come from points of `T × Z` which can be found locally, after multiplication of
`E` with crystals on parts of `T`.

## Main definitions

* `SatakeTheory.MainEquivalence.SchemeCrystals`, `SatakeTheory.MainEquivalence.schemeInverse`: crystals
  on schemes and their inverse images.
* `SatakeTheory.MainEquivalence.IsMultipleOn`: a crystal that is a multiple of `E` on a closed part.
* `SatakeTheory.MainEquivalence.localPoints`: the points of `T × Z` that are local for a covector.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral
open DerivedGeometry.Prestack (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The crystals on a scheme. -/
abbrev SchemeCrystals (S : Over (Spec (CommRingCat.of k))) :=
  Crystals ((Scheme.schemePoints (.of k)).obj S)

/-- The inverse images of crystals along a map of schemes. -/
abbrev schemeInverse {S S' : Over (Spec (CommRingCat.of k))} (f : S ⟶ S') :
    SchemeCrystals S' ⥤ SchemeCrystals S :=
  inverse ((Scheme.schemePoints (.of k)).map f)

/-- Inverse images along a composite. -/
theorem schemeInverse_comp {S S' S'' : Over (Spec (CommRingCat.of k))} (f : S ⟶ S') (g : S' ⟶ S'') :
    schemeInverse (f ≫ g) = schemeInverse g ⋙ schemeInverse f := by
  rw [schemeInverse, Functor.map_comp, inverse_comp]

variable {A : Type u} [CommRing A] [Algebra k A] {T Z C V : Over (Spec (CommRingCat.of k))}
  {E : SchemeCrystals (T ⊗ Z)} {G : SchemeCrystals (C ⊗ Z)}

/-- A crystal on `C × Z` is a *multiple* of `E` on `V × Z` if it is there the inverse image of `E`,
multiplied with a crystal on `V`, compatibly with the action of an algebra. -/
def IsMultipleOn (i : V ⟶ C) (a : V ⟶ T) (γ : A →ₐ[k] End E) (δ : A →ₐ[k] End G) : Prop :=
  IsMultipleBy (colourPullback ((schemeDeRham k).map (fst V Z)))
    (fun r => (toSheafColours _).map ((schemeInverse (i ▷ Z)).map (δ r)))
    (fun r => (toSheafColours _).map ((schemeInverse (a ▷ Z)).map (γ r)))

/-- The **local points** of `T × Z` for a covector `θ` of `Z`: over them `(0, θ)` is a covector of a
crystal on `C × Z`, for a smooth affine scheme `C`, that is zero off a closed part `V × Z` and a
multiple of `E` there. -/
def localPoints [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (γ : A →ₐ[k] End E) {K : CommAlgCat.{u} k} [IsDomain K] (χ : A →ₐ[k] K)
    {z : ((Scheme.schemePoints (.of k)).obj Z).obj K} (θ : FunctorCovector z) :
    Set (((Scheme.schemePoints (.of k)).obj (T ⊗ Z)).obj K) :=
  {s | ∃ (C V : Over (Spec (CommRingCat.of k))) (i : V ⟶ C) (a : V ⟶ T)
    (G : SchemeCrystals (C ⊗ Z)) (δ : A →ₐ[k] End G)
    (v : ((Scheme.schemePoints (.of k)).obj (V ⊗ Z)).obj K),
    IsAffine C.left ∧ Smooth C.hom ∧ IsClosedImmersion i.left ∧ v ≫ a ▷ Z = s ∧
      vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G ∧ IsMultipleOn i a γ δ ∧
        v ≫ i ▷ Z ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ}

end SatakeTheory.MainEquivalence

end

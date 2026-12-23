import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Classes of vector bundles

A vector bundle is a connective sheaf with a connective dual.  The classes of vector bundles are
closed under products and pullback, and tensoring with a vector bundle is left adjoint to tensoring
with the dual one.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.bundleClasses Y`: the submonoid of these classes.
* `SatakeTheory.CoarseFunctor.exists_adjunction_bundle`: the adjunction.
-/

universe u

open CategoryTheory Opposite MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.Tori AlgebraicGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- The classes of the connective sheaves with a connective dual. -/
def bundleClasses (Y : Prestack k) : Submonoid (SheafClasses Y) where
  carrier := {c | c ∈ connectiveClasses Y ∧ ∃ o o' : sheafColours Y, Nonempty (ExactPairing o o') ∧
    toSkeleton o = c ∧ toSkeleton o' ∈ connectiveClasses Y}
  one_mem' := ⟨one_mem _, 𝟙_ _, 𝟙_ _, ⟨exactPairingUnit⟩, rfl, one_mem (connectiveClasses Y)⟩
  mul_mem' := by
    rintro _ _ ⟨ho, o, o', ⟨_⟩, rfl, ho'⟩ ⟨hp, p, p', ⟨_⟩, rfl, hp'⟩
    refine ⟨mul_mem ho hp, o ⊗ p, p' ⊗ o', ⟨ExactPairing.tensor⟩,
      Skeleton.toSkeleton_tensorObj _ _, ?_⟩
    rw [Skeleton.toSkeleton_tensorObj]
    exact mul_mem hp' ho'

/-- Vector bundles are dualisable. -/
theorem bundleClasses_le (Y : Prestack k) : bundleClasses Y ≤ dualisableClasses Y :=
  fun _ ⟨_, o, o', h, e, _⟩ => ⟨o, o', h, e⟩

/-- Pullbacks of vector bundles. -/
theorem pullbackClass_mem_bundleClasses (f : Y ⟶ Z) {c : SheafClasses Z}
    (hc : c ∈ bundleClasses Z) : pullbackClass f c ∈ bundleClasses Y := by
  obtain ⟨h, o, o', ⟨_⟩, rfl, h'⟩ := hc
  refine ⟨pullbackClass_mem_connectiveClasses f h, _, _, ⟨Functor.Monoidal.mapExactPairing
    (LanglandsSpectral.colourPullback f) o o'⟩, toSkeleton_colourPullback f o, ?_⟩
  rw [toSkeleton_colourPullback]
  exact pullbackClass_mem_connectiveClasses f h'

/-- Families of vector bundles. -/
theorem spreadClass_mem_bundleClasses (X : Over (Spec (CommRingCat.of k))) {J : Type u} [Fintype J]
    {v : J → SheafClasses Y} (hv : ∀ i, v i ∈ bundleClasses Y) :
    spreadClass X v ∈ bundleClasses (LanglandsStatement.spreadPrestack X Y J) :=
  Submonoid.prod_mem _ fun i _ => pullbackClass_mem_bundleClasses _ (hv i)

/-- **Tensoring with a vector bundle** is left adjoint to tensoring with the dual one. -/
theorem exists_adjunction_bundle {c : SheafClasses Y} (hc : c ∈ bundleClasses Y) :
    ∃ c' ∈ connectiveClasses Y, Nonempty (tensorClass c ⊣ tensorClass c') := by
  obtain ⟨-, o, o', ⟨_⟩, rfl, h⟩ := hc
  exact ⟨toSkeleton o', h, nonempty_adjunction_tensorClass o o'⟩

end SatakeTheory.CoarseFunctor

end

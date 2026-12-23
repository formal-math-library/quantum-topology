import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerTargets
import Canon.Lemmas.SatakeTheory.Existence.TrivialBundles

/-!
# Maps of spectral spaces

A map of prestacks gives one of the spaces of tuples with a point for each class of linked labels.

## Main definitions and results

* `SatakeTheory.spectralSpace.map`: the map.
* `SatakeTheory.leftFibrations_spectralSpace_map`: it is a left fibration when the given map is one.
* `SatakeTheory.rlp_monomorphisms_spectralSpace`: the spaces of a trivially fibred prestack.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {P Y : Prestack k} (φ : P ⟶ Y)

/-- The map of spectral spaces that a map of prestacks gives. -/
def spectralSpace.map : (spectralSpace X P).left ⟶ (spectralSpace X Y).left :=
  variablePower.map _ _ (Prestack.Hom.points φ) (Prestack.Hom.points_proj φ)

/-- It lies over the tuples. -/
@[reassoc]
theorem spectralSpace.map_hom :
    spectralSpace.map X φ ≫ (spectralSpace X Y).hom = (spectralSpace X P).hom :=
  rfl

/-- The map of a left fibration is one. -/
theorem leftFibrations_spectralSpace_map (h : SSet.leftFibrations (Prestack.Hom.points φ)) :
    SSet.leftFibrations (spectralSpace.map X φ) :=
  variablePower.leftFibrations_map _ _ (isDiscreteRightFibration_classesOver X) h

/-- The point at all classes of labels and its image. -/
theorem spectralSpace.ofPoint_map (π : Prestack.point k ⟶ P) :
    spectralSpace.ofPoint X π ≫ spectralSpace.map X φ = spectralSpace.ofPoint X (π ≫ φ) :=
  rfl

/-- The spectral spaces of a prestack that is trivially fibred over the algebras are trivially
fibred over the tuples. -/
theorem rlp_monomorphisms_spectralSpace
    (h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp P.proj) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (spectralSpace X P).hom :=
  variablePower.rlp_monomorphisms_hom h

end SatakeTheory

end

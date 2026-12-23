import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.InfinityCat.MappingFibrationPaths

/-!
# Local systems with values in a fibre product

Local systems with values in a fibre product of prestacks are pairs of local systems with a path
between their images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.localSystemsFibreProductIso`
* `SatakeTheory.MainEquivalence.localSystemsFibreProductIso_hom_fst`, `.._hom_snd`: the projections.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {Z₁ Z₂ Z : Prestack k}
  (f : Z₁ ⟶ Z) (g : Z₂ ⟶ Z)

/-- **Local systems with values in a fibre product** are pairs of local systems with a path between
their images. -/
def localSystemsFibreProductIso : localSystems X (fibreProduct f g) ≅
    fibreProduct (localSystemsMap X f) (localSystemsMap X g) :=
  ObjectProperty.isoMk _
    (InfinityCat.mappingFibration.pathsIso (schemeDeRham X).obj f.hom g.hom)

theorem localSystemsFibreProductIso_hom_fst :
    (localSystemsFibreProductIso X f g).hom ≫ fibreProduct.fst _ _ =
      localSystemsMap X (fibreProduct.fst f g) :=
  ObjectProperty.hom_ext _ (InfinityCat.mappingFibration.toPaths_fst _ _ _)

theorem localSystemsFibreProductIso_hom_snd :
    (localSystemsFibreProductIso X f g).hom ≫ fibreProduct.snd _ _ =
      localSystemsMap X (fibreProduct.snd f g) :=
  ObjectProperty.hom_ext _ (InfinityCat.mappingFibration.toPaths_snd _ _ _)

end SatakeTheory.MainEquivalence

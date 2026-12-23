import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.MainEquivalence.Isogeny.LocalSystemsFibreProduct

/-!
# Local systems with frames in a family

Let `V` be a map of prestacks and `σ` a family of local systems with values in its source.  Local
systems with an isomorphism of their images along `V` with those of `σ` are a base change of the
local systems with values in the fibre product of `V` with itself.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_frames`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Local systems with frames in a family** are a base change. -/
theorem isPullback_frames {k : Type u} [Field k]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {Y Z S : Prestack k} (V : Y ⟶ Z)
    (σ : S ⟶ localSystems X Y) :
    IsPullback (Hom.points (fibreProduct.mapRight (localSystemsMap X V) σ rfl ≫
        (localSystemsFibreProductIso X V V).inv))
      (Hom.points (fibreProduct.snd (localSystemsMap X V) (σ ≫ localSystemsMap X V)))
      (Hom.points (localSystemsMap X (fibreProduct.snd V V))) (Hom.points σ) := by
  rw [← localSystemsFibreProductIso_hom_snd]
  let i := (ObjectProperty.ι _ ⋙ Over.forget _).mapIso (localSystemsFibreProductIso X V V)
  refine (fibreProduct.isPullback_mapRight_snd (localSystemsMap X V) (localSystemsMap X V)
    σ).of_iso (Iso.refl _) i.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (i.inv_hom_id_assoc _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end SatakeTheory.MainEquivalence

end

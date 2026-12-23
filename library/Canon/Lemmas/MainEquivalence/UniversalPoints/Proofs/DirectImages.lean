import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineFibres
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ElementsPush

/-!
# Direct images of crystals along morphisms with universal points

## Main result

* `SatakeTheory.MainEquivalence.exists_rightAdjoint_of_hasUniversalPoints`: direct images exist.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

/-- **Direct images of crystals** along a morphism with universal points exist. -/
theorem exists_rightAdjoint_of_hasUniversalPoints {k : Type u} [Field k] [CharZero k]
    {V E : ClassicalPrestack k} {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hq : HasUniversalPoints q) :
    ∃ R : StableHomotopy (isStableCategory_qcoh E.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh V.deRham), Nonempty (pullbackCrystals q ⊣ R) := by
  obtain ⟨F, u, hF, hu, _⟩ := exists_elements_of_hasUniversalPoints hq
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_rightAdjoint_elementsProj hF
  have := isEquivalence_pullbackCrystals u
  exact ⟨_, ⟨(adj.comp (pullbackCrystals u).asEquivalence.toAdjunction).ofNatIsoLeft
    (eqToIso (pullbackCrystals_comp hu))⟩⟩

end SatakeTheory.MainEquivalence

end

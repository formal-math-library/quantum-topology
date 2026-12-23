import Canon.Lemmas.MainEquivalence.CasselmanShalika.RestrictedArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Images that avoid a set of points

A universal arrow of crystals along a map of prestacks ends in a crystal that is zero off every
closed set of points that contains the image of the map.

## Main results

* `SatakeTheory.MainEquivalence.zeroColours_of_isUniversalArrowTo`.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPoints restrictPointsLift restrictPointsι)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Images that avoid a set**: a universal arrow along a map ends in a crystal that is zero off
every cut-out set that contains the image of the map. -/
theorem zeroColours_of_isUniversalArrowTo {Z T : ClassicalPrestack k}
    {c : Z.toBasedCategory ⥤ᵇ T.toBasedCategory} {S O : Set T.obj} (hS : Kashiwara.CutOut T S O)
    (hS' : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ S → b ∈ S) (hc : ∀ z, c.obj z ∈ S)
    {M : sheafColours Z.deRham} {W : sheafColours T.deRham}
    {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) : OneLabel.zeroColours O W := by
  let i := restrictPointsι T S hS'
  let c' := deRhamMap (restrictPointsLift (hP := hS') c hc)
  have h := colourPullback_comp (rfl : c' ≫ deRhamMap i = _)
  rw [show c' ≫ deRhamMap i = deRhamMap c from rfl] at h
  revert η
  rw [h]
  intro η hη
  refine prop_of_isUniversalArrowTo (I := colourPullback (deRhamMap i))
    (fun hN W => OneLabel.bijective_colourPullback_map hS hS' hN W) (fun N' => ?_) hη
  have : (toSheafColours (restrictPoints T S hS').deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨N, hN, ⟨e⟩⟩ := (OneLabel.isEquivalenceOnto_restrictPointsι hS hS').exists_iso
    (b := (toSheafColours _).objPreimage N') trivial
  exact ⟨(toSheafColours _).obj N, ⟨N, OneLabel.mem_zeroCrystals_iff.1 hN, ⟨Iso.refl _⟩⟩,
    ⟨(toSheafColoursIso _).symm.app N ≪≫ (toSheafColours _).mapIso e ≪≫
      (toSheafColours _).objObjPreimageIso N'⟩⟩

end SatakeTheory.MainEquivalence

import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Pullbacks of crystals that vanish over a set of points

A crystal vanishes over a set of points if its values there have no homology.  Its pullback along a
morphism of prestacks in groupoids vanishes over the inverse image of a set exactly when the crystal
vanishes over the points of the set that come from the source.

## Main results

* `SatakeTheory.MainEquivalence.isZero_iff_zeroOver_univ`.
* `SatakeTheory.MainEquivalence.zeroOver_pullback_iff`.
-/

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}
  {G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory} {N : StableHomotopy (isStableCategory_qcoh X.deRham)}

/-- A crystal is zero exactly when it vanishes over all points. -/
theorem isZero_iff_zeroOver_univ : IsZero N ↔ ZeroOver Set.univ N :=
  (Tori.isZero_iff_forall_homologyVanishes _).trans
    ⟨fun h y _ n => h y n, fun h y n => h y (Set.mem_univ _) n⟩

/-- **The pullback of a crystal vanishes over the inverse image of a set** exactly when the crystal
vanishes over the points of the set that come from the source. -/
theorem zeroOver_pullback_iff {O : Set X.obj} :
    ZeroOver (G.obj ⁻¹' O) ((StableHomotopy.map _ (isStableCategory_qcoh Z.deRham)
      (underlyingPullback (deRhamMap G))).obj N) ↔ ZeroOver (O ∩ Set.range G.obj) N := by
  refine ⟨fun hN => ?_, fun hN y hy n => ?_⟩
  · rintro y ⟨hy, z, hz⟩ n
    obtain ⟨q, rfl, rfl⟩ := exists_dgPoint_lift G y hz
    have e := Prestack.valueTuple_pullback (deRhamMap G) N.as.as q
    exact e ▸ hN q (show G.obj (classicalPointAt q) ∈ O from hz ▸ hy) n
  · have e := Prestack.valueTuple_pullback (deRhamMap G) N.as.as y
    exact e.symm ▸ hN _ (by rw [classicalPointAt_dgPointsMap]; exact ⟨hy, _, rfl⟩) n

end SatakeTheory.MainEquivalence

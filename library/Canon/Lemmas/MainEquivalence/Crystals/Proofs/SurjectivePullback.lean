import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Pullback of crystals along equivalences of prestacks

Pullback of crystals along a fully faithful morphism of prestacks in groupoids that is surjective on
points is an equivalence.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_pullback_of_surjective`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}

/-- **Pullback along an equivalence** of prestacks in groupoids. -/
theorem isEquivalence_pullback_of_surjective {Φ : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hff : ∀ a b, Function.Bijective (Φ.map : (a ⟶ b) → _)) (h : ∀ a, ∃ b, Φ.obj b = a) :
    (pullbackCrystals Φ).IsEquivalence :=
  StableHomotopy.isEquivalence_map (isEquivalence_dmodPullback_of_smooth
    (fun a b _ => hff a b) fun a _ p => by
      obtain ⟨b, rfl⟩ := h a
      have h : (X.p.map (𝟙 (Φ.obj b))).hom.toRingHom = RingHom.id _ := by
        rw [CategoryTheory.Functor.map_id]
        rfl
      exact ⟨b, 𝟙 _, h ▸ RingHom.Smooth.id _, h ▸ ⟨p, rfl⟩⟩)

end SatakeTheory.MainEquivalence

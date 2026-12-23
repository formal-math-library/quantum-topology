import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals

/-!
# The slices of a map that forgets automorphisms

The slice of a map of prestacks in groupoids at a point has the points of the source with a map from
the given point to their value. Central automorphisms that the map forgets act on it. A crystal that
is pulled back from the target has the same restriction to the slice as its value at the point.

## Main definitions

* `SatakeTheory.MainEquivalence.sliceCentre`: the action on the slice.

## Main results

* `SatakeTheory.MainEquivalence.hoPull_slice`: the two restrictions.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (sliceTotal sliceMap deRhamMap_sliceMap_comp)
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}
  (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {Γ : Type*} [Group Γ] (ρ : Γ →* W.baseCenter)
  (hρ : ∀ z b, T.map ((ρ z).1.app b) = 𝟙 (T.obj b)) (v : V.obj)

/-- Central elements that a map forgets act on its slices. -/
def sliceCentre : Γ →* (sliceTotal T v).baseCenter where
  toFun z := ⟨{ app := fun x => CategoryOfElements.homMk x x ((ρ z).1.app x.1)
                  ((congrArg (x.2 ≫ ·) (hρ z x.1)).trans (Category.comp_id x.2))
                naturality := fun _ _ φ => CategoryOfElements.ext _ _ _ ((ρ z).1.naturality φ.1) },
    fun x => (ρ z).2 x.1⟩
  map_one' := Subtype.ext (NatTrans.ext (funext fun x => CategoryOfElements.ext _ _ _
    (congrArg (fun γ : W.baseCenter => γ.1.app x.1) (map_one ρ))))
  map_mul' z w := Subtype.ext (NatTrans.ext (funext fun x => CategoryOfElements.ext _ _ _
    (congrArg (fun γ : W.baseCenter => γ.1.app x.1) (map_mul ρ z w))))

/-- The two restrictions of a crystal to a slice agree. -/
theorem hoPull_slice [CharZero k] :
    hoPull (deRhamMap T) ⋙ hoPull (deRhamMap (elementsProj W _)) =
      valuesAt v ⋙ hoPull (deRhamMap (sliceMap T v)) := by
  have h : ∀ {A B C : Prestack k} (f : A ⟶ B) (g : B ⟶ C), hoPull g ⋙ hoPull f = hoPull (f ≫ g) :=
    fun f g => (SatakeTheory.StableHomotopy.map_comp _ _).symm.trans
      (congrArg (SatakeTheory.StableHomotopy.map _ _) (Prestack.underlyingPullback_comp f g).symm)
  rw [h, h, deRhamMap_sliceMap_comp]

end SatakeTheory.MainEquivalence

end

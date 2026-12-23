import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals at the points of a prestack

The maps out of a point of a prestack in groupoids are the points of the scheme of that point. They
form a prestack over the given one. Crystals restrict to it, and the restrictions along maps of
points compose strictly. The centre of the prestack acts on all crystals.

## Main definitions

* `SatakeTheory.MainEquivalence.crystalAction`: the action of the centre.
* `SatakeTheory.MainEquivalence.crystalsAt`: the crystals at a point.
* `SatakeTheory.MainEquivalence.valuesAt`: the restriction of crystals to a point.
* `SatakeTheory.MainEquivalence.crystalsAlong`: the inverse image along a map of points.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback_comp)
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- **The centre of a prestack acts on its crystals.** -/
def crystalAction :
    X.baseCenter →* CatCenter (StableHomotopy (isStableCategory_qcoh X.deRham)) :=
  haveI := (isStableCategory_qcoh X.deRham).quasicategory
  X.hoCentre

variable {X} {a b c : X.obj}

variable (a) in
/-- **The crystals at a point**: those on the prestack of maps out of the point. -/
abbrev crystalsAt : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op a))).deRham)

variable (a) in
/-- Restriction of crystals to a point. -/
abbrev valuesAt : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ crystalsAt a :=
  hoPull (deRhamMap (elementsProj X (coyoneda.obj (op a))))

/-- Inverse image of crystals along a map of points. -/
abbrev crystalsAlong (g : a ⟶ b) : crystalsAt a ⥤ crystalsAt b :=
  hoPull (deRhamMap (⟨CategoryOfElements.map (coyoneda.map g.op), rfl⟩ :
    (elementsPrestack X (coyoneda.obj (op b))).toBasedCategory ⥤ᵇ
      (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory))

/-- Restrictions are inverse images of each other. -/
theorem valuesAt_comp_crystalsAlong (g : a ⟶ b) : valuesAt a ⋙ crystalsAlong g = valuesAt b :=
  (StableHomotopy.map_comp _ _).symm.trans
    (congrArg (StableHomotopy.map _ _) (underlyingPullback_comp _ _).symm)

/-- Inverse images compose. -/
theorem crystalsAlong_comp (g : a ⟶ b) (h : b ⟶ c) :
    crystalsAlong g ⋙ crystalsAlong h = crystalsAlong (g ≫ h) := by
  have e : CategoryOfElements.map (coyoneda.map h.op) ⋙
      CategoryOfElements.map (coyoneda.map g.op) =
        CategoryOfElements.map (coyoneda.map (g ≫ h).op) := by
    rw [op_comp, Functor.map_comp]
    rfl
  refine ((StableHomotopy.map_comp _ _).symm.trans
    (congrArg (StableHomotopy.map _ _) (underlyingPullback_comp _ _).symm)).trans ?_
  simp only [crystalsAlong, ← e]
  rfl

end SatakeTheory.MainEquivalence

end

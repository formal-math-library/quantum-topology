import Canon.Lemmas.MainEquivalence.LineImages.CompletedLine

/-!
# Families of affine spaces

The points of a prestack with several elements of their algebra form a family of affine spaces over
it, built one affine line at a time.

## Main definitions and results

* `SatakeTheory.MainEquivalence.affineTower`, with `SatakeTheory.MainEquivalence.affineTowerProj` and
  `SatakeTheory.MainEquivalence.affineTowerMap`.
* `SatakeTheory.MainEquivalence.isPullback_affineTowerMap`: families over a base change.
-/

noncomputable section

universe u

open CategoryTheory Limits
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (pointsMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- Families of affine spaces: points with `d` elements of their algebra. -/
def affineTower (X : ClassicalPrestack k) : ℕ → ClassicalPrestack k
  | 0 => X
  | d + 1 => timesFunctor (affineTower X d) (forget (CommAlgCat.{u} k))

/-- The projection to the points. -/
def affineTowerProj (X : ClassicalPrestack k) :
    ∀ d, (affineTower X d).toBasedCategory ⥤ᵇ X.toBasedCategory
  | 0 => BasedFunctor.id _
  | d + 1 => (timesFunctorProj (affineTower X d) _).comp (affineTowerProj X d)

variable {X Y : ClassicalPrestack k}

/-- A map of points, with the same elements. -/
def affineTowerMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ∀ d, (affineTower X d).toBasedCategory ⥤ᵇ (affineTower Y d).toBasedCategory
  | 0 => f
  | d + 1 => timesFunctorMap _ (affineTowerMap f d)

/-- The projections of families of affine spaces over a base change. -/
theorem affineTowerMap_comp_proj (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : ∀ d,
    (affineTowerMap f d).comp (affineTowerProj Y d) = (affineTowerProj X d).comp f
  | 0 => rfl
  | d + 1 => congrArg (fun g => (timesFunctorProj (affineTower X d) _).comp g)
      (affineTowerMap_comp_proj f d)

/-- Families of affine spaces over a base change. -/
theorem isPullback_affineTowerMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (d : ℕ) :
    IsPullback (pointsMap (affineTowerMap f d)) (pointsMap (affineTowerProj X d))
      (pointsMap (affineTowerProj Y d)) (pointsMap f) := by
  induction d with
  | zero => exact IsPullback.id_vert (pointsMap f)
  | succ d ih => exact (isPullback_timesFunctorMap (affineTowerMap f d) _).paste_vert ih

end SatakeTheory.MainEquivalence

end

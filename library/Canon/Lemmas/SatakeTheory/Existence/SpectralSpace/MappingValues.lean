import Canon.InfinityCat.MappingFibration

/-!
# The values of a map to a mapping object

A map to a mapping object over `S` is a map out of a fibre product, whose value at a pair is that of
the evaluation.

## Main results

* `SatakeTheory.lift_uncurry`
-/

universe u

open CategoryTheory Limits InfinityCat

noncomputable section

namespace SatakeTheory

/-- The value at an end of a map to a mapping object. -/
theorem lift_uncurry {S K : SSet.{u}} {T N W : Over S} (f : T ⟶ mappingFibration N W)
    (t : K ⟶ T.left) (z : K ⟶ N.left) (h : t ≫ T.hom = z ≫ N.hom)
    (h' : (t ≫ f.left) ≫ (mappingFibration N W).hom = z ≫ N.hom) :
    pullback.lift t z h ≫ (mappingFibration.uncurry f).left =
      pullback.lift (t ≫ f.left) z h' ≫ (mappingFibration.eval N W).left := by
  have e : (mappingFibration.uncurry f).left = pullback.lift (pullback.fst T.hom N.hom ≫ f.left)
      (pullback.snd T.hom N.hom) (by rw [Category.assoc, Over.w f, pullback.condition]) ≫
        (mappingFibration.eval N W).left := rfl
  rw [e, ← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

end SatakeTheory

end

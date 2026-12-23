/-
Knots of infinite order in the first homology of a three-manifold.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Knot.Basic
import Canon.Lemmas.FloerTheory.NegativeDefinite.Keep.Filling

/-!
# Knots of infinite order

The class of a knot in the first homology of a three-manifold is that of the circle which runs once
along it.

## Main definition

* `RefinedNotions.HasInfiniteCore`: the class of the knot has infinite order.

## Main result

* `RefinedNotions.HasInfiniteCore.reverse`: reversed knots.
-/

open SingularHomology FloerAnalysis FloerTheory.NegativeDefinite
open scoped Manifold

namespace RefinedNotions

/-- The class of the knot in the first homology has infinite order. -/
def HasInfiniteCore {X : BasedThreeManifold} (C : Knot.Link (𝓡 3) X.carrier 1) : Prop :=
  ∀ c : C(Circle, X.carrier), (∀ t, c (Circle.exp t) = C 0 t) →
    ¬IsOfFinAddOrder (integralH1.map c windingOne)

/-- The reversed knot has infinite order, too. -/
theorem HasInfiniteCore.reverse {X : BasedThreeManifold} {C : Knot.Link (𝓡 3) X.carrier 1}
    (h : HasInfiniteCore C) : HasInfiniteCore C.reverse := fun c hc hfin => by
  let i : C(Circle, Circle) := ⟨fun u => u⁻¹, continuous_inv⟩
  obtain ⟨k, hk⟩ := exists_zsmul_windingOne (integralH1.map i windingOne)
  refine h (c.comp i) (fun t => ?_) ?_
  · exact (congrArg c (Circle.exp_neg t).symm).trans ((hc _).trans (congrArg (C 0) (neg_neg t)))
  · rw [integralH1.map_comp_apply, ← hk, map_zsmul]
    exact hfin.zsmul

end RefinedNotions

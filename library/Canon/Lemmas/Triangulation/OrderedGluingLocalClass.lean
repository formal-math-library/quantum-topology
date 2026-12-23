/-
The local class of a glued space as the class of a chain.
-/
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.Triangulation.OrderedGluingCycle
import Canon.Topology.Triangulation.LocalClass

/-!
# Local classes of glued spaces

The local class of a map from an ordered gluing with signs is the relative class of the chain of
any singular simplices that are the images of its tetrahedra.

## Main results

* `OrderedGluing.localClass_eq_relativeClass`
-/

noncomputable section

open AlgebraicTopology SingularSubdivision Finsupp

namespace OrderedGluing

/-- **The local class is the class of the chain of the images.** -/
theorem localClass_eq_relativeClass (K : OrderedGluing) (ε : Fin K.numTet → ℤ) {Y : Type}
    [TopologicalSpace Y] (g : C(K.Space, Y)) (y : Y) (τ : Fin K.numTet → C(Splx 3, Y))
    (hτ : ∀ t x, τ t x = g (K.toSpace t x)) :
    K.localClass ε g y = relativeClass ({y}ᶜ : Set Y) (∑ t, single (τ t) (ε t)) := by
  obtain rfl : τ = fun t => g.comp (K.simplexMap t) :=
    funext fun t => ContinuousMap.ext fun x => hτ t x
  rw [OrderedGluing.localClass, relativeClass, map_sum, relativeHomology.ofChain]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← smul_single_one, map_zsmul, univChain_single]
  rfl

/-- It is the class of the signed chain of the images of the tetrahedra. -/
theorem localClass_eq_relativeClass_imageChain (K : OrderedGluing) (ε : Fin K.numTet → ℤ) {Y : Type}
    [TopologicalSpace Y] (g : C(K.Space, Y)) (y : Y) :
    K.localClass ε g y = relativeClass ({y}ᶜ : Set Y) (K.imageChain ε g) :=
  K.localClass_eq_relativeClass ε g y _ fun _ _ => rfl

end OrderedGluing

end

import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange

/-!
# Cartesian modules from their transition maps along injections

Let modules be given on the nonempty finite sets over a functor of rings, with semilinear maps
along injective maps which are functorial and exhibit each value as extended from each point.  A
semilinear map out of such a value is determined by its composite with one vertex, and the map
prescribed at one vertex by an arbitrary map of sets is then right at every vertex: for the map of
a pair to a point the composite with the other vertex is idempotent, by the three point set, and
surjective.  So the data extends uniquely to a cartesian module over the nerve.
-/

open CategoryTheory Opposite FintypeCat

universe u

namespace SatakeTheory.RankOne.LinearMap

open _root_.LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] {ρ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {g : M →ₛₗ[ρ] N}

/-- Induction over a base change. -/
theorem IsSemilinearBaseChange.induction (hg : g.IsSemilinearBaseChange) {p : N → Prop} (x : N)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (s : S) m, p (s • g m)) : p x := by
  let := ρ.toAlgebra
  obtain ⟨z, rfl⟩ := ((isSemilinearBaseChange_iff g).1 hg).2 x
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul s m => exact smul s m
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

end SatakeTheory.RankOne.LinearMap

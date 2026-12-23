import Canon.Other.Proofs.Lemmas.Skein.Torus.ThreeGenerator.Spanning
import Canon.Skein.Torus.CyclicCommutator

/-!
# Cyclic commutator relations

The cyclic relations of three elements of an algebra, a proposition, say that the elements of the
published set of relators are zero.

## Main results

* `Published3.Links.cyclicRelations_iff`
* `Published3.Links.cyclicRelations_iff_map`
-/

namespace Published3.Links

open Canon.Skein.Torus.ThreeGenerator

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- **The cyclic relations.**  Three elements of an algebra satisfy
`Canon.Skein.Torus.ThreeGenerator.CyclicRelations` exactly when all the published cyclic commutator
relators of the three elements are zero. -/
theorem cyclicRelations_iff (A : Rˣ) (x : Fin 3 → B) :
    CyclicRelations A x ↔ ∀ r ∈ Skein.cyclicCommutatorRelators A x, r = 0 := by
  simp only [CyclicRelations, Skein.cyclicCommutatorRelators, Set.forall_mem_range, sub_eq_zero]

/-- An algebra homomorphism kills the published relators of three elements exactly when the images
of the elements satisfy the cyclic relations. -/
theorem cyclicRelations_iff_map {C : Type*} [Ring C] [Algebra R C] (f : B →ₐ[R] C) (A : Rˣ)
    (x : Fin 3 → B) :
    CyclicRelations A (fun i => f (x i)) ↔ ∀ r ∈ Skein.cyclicCommutatorRelators A x, f r = 0 := by
  simp only [CyclicRelations, Skein.cyclicCommutatorRelators, Set.forall_mem_range, map_sub,
    map_smul, map_mul, sub_eq_zero]

end Published3.Links

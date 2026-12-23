/-
The canonical morphism from the square roots of unity to the centre of the Langlands dual group.
-/
import Canon.LinearAlgebra.RootSystem.ParityMap
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The canonical morphism `α : μ₂ → Z`

Let `G` be a connected reductive group with a maximal torus `T` and a system of positive roots,
and let `P` be its root datum: `M` is the lattice of characters and `N` the lattice of
cocharacters of `T`. The Langlands dual group of `G` has the dual root datum. Its maximal torus
`T'` has `N` as its lattice of characters and `M` as its lattice of cocharacters, so that
`T'(R)` is the group of homomorphisms from `N` to `Rˣ` for a commutative ring `R`. Its centre `Z`
is the subgroup of `T'` on which the roots of the dual group, the coroots of `G`, are trivial:
`Z(R)` is the group of homomorphisms from `N ⧸ Q^∨` to `Rˣ`, where `Q^∨` is the coroot lattice
of `G`.

The sum `2ρ` of the positive roots of `G` is a cocharacter `λ#` of `T'`, the one whose image in
the adjoint torus `T' ⧸ Z` is the square of the cocharacter given by the sum of the fundamental
coweights of the dual group. On `R`-points, `λ#(t)` is the homomorphism `μ ↦ t ^ (2ρ, μ)`. The
integer `(2ρ, c)` is even for every `c` in `Q^∨`, so `λ#(t)` lies in `Z(R)` when `t ^ 2 = 1`.
The restriction of `λ#` to the square roots of unity is the canonical morphism `α : μ₂ → Z`.

## Main definitions

* `RootPairing.Base.muTwoToCenter b R`: the morphism `α` on points with values in `R`.
-/

noncomputable section

namespace RootPairing.Base

/-- The canonical morphism `α : μ₂ → Z` from the group of square roots of unity to the centre
`Z` of the Langlands dual group, on points with values in a commutative ring `R`.

Here `P` is the root datum of a connected reductive group `G`, with a base `b`. The dual group
has the dual root datum, so that its centre `Z` is the diagonalisable group whose group of
characters is `N ⧸ Q^∨`, the cocharacters of `G` modulo the coroot lattice, and `Z(R)` is the
group of homomorphisms from `N ⧸ Q^∨` to `Rˣ`. The morphism sends `t` with `t ^ 2 = 1` to the
homomorphism `[μ] ↦ t ^ (2ρ, μ)`, where `2ρ` is the sum of the positive roots; as `t ^ 2 = 1`,
the exponent enters through its class modulo `2`, the value at `[μ]` of the second map of
`b.parityMap`. This is the restriction to `μ₂` of the cocharacter `2ρ` of the maximal torus of
the dual group. It does not depend on the base: for two systems of positive roots the sums `2ρ`
differ by twice an element of the root lattice (test `muTwoToCenter_eq_of_base`).

See more: beilinson-drinfeld-hitchin p.181
See more: beilinson-drinfeld-hitchin p.182
See more: beilinson-drinfeld-hitchin p.181
Convention: `G` enters through its root datum with a base, the dual group through the dual datum: `Z(R) = Hom(N ⧸ Q^∨, Rˣ)`, as `Z` is diagonalisable with characters `π₁(G)`; `α` is given on `R`-points, naturally in `R`; `α^∨` is the parity map (test `muTwoToCenter_negOne_eq_one_iff`). -/
def muTwoToCenter {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} [P.IsReduced] (b : P.Base) (R : Type*) [CommRing R] :
    rootsOfUnity 2 R →* (Multiplicative (N ⧸ P.corootSpan ℤ) →* Rˣ) where
  toFun t :=
    { toFun := fun x => (t : Rˣ) ^ (b.parityMap.2 x.toAdd).val
      map_one' := by
        rw [toAdd_one, map_zero, ZMod.val_zero, pow_zero]
      map_mul' := fun x y => by
        rw [toAdd_mul, map_add, ZMod.val_add, ← pow_eq_pow_mod _ ((mem_rootsOfUnity 2 _).1 t.2),
          pow_add] }
  map_one' := by
    ext x
    simp
  map_mul' := fun s t => by
    ext x
    simp [mul_pow]

end RootPairing.Base

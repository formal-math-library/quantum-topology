/-
The parity map of a based root datum, on cocharacters and on the fundamental group.
-/
import Canon.LinearAlgebra.RootSystem.ParityDescent

/-!
# The parity map on cocharacters and on the components of the affine Grassmannian

Let `G` be a connected reductive group with a maximal torus `T` and a system of positive roots.
The root datum of `(G, T)` has the characters of `T` as its weight lattice `M` and the
cocharacters of `T` as its coweight lattice `N`, and the positive system is that of a base `b`.
The sum `2ρ` of the positive roots is a character, and the parity map `p` sends a cocharacter `μ`
to the class modulo `2` of the integer `(2ρ, μ)`.  Every coroot pairs with `2ρ` to an even
integer, so `p` takes the same value on two cocharacters that differ by an element of the coroot
lattice.  The quotient of `N` by the coroot lattice is the algebraic fundamental group `π₁(G)`,
whose elements label the connected components of the affine Grassmannian of `G`, and `p` induces
a map on it, again written `p`.

## Main definitions

* `RootPairing.Base.parityMap b`: the pair formed by the parity map on `N` and by the map that
  it induces on the quotient of `N` by the coroot lattice.
-/

noncomputable section

namespace RootPairing.Base

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N}

open Classical in
/-- The parity map `p` of a reduced root datum `P` with a base `b`, on cocharacters and on the
components of the affine Grassmannian: the pair `(p, p̄)` in which

* `p : N → ℤ/2` sends a cocharacter `μ` to the class modulo `2` of the integer `(2ρ, μ)`, the
  pairing of `μ` with the sum `2ρ` of the roots that are positive for `b`;
* `p̄ : N ⧸ Q^∨ → ℤ/2` is the map that `p` induces on the quotient of `N` by the coroot lattice
  `Q^∨`, so that `p̄ [μ] = p μ`.

For the root datum of a connected reductive group `G` with a maximal torus `T`, where `M` is the
lattice of characters and `N` the lattice of cocharacters of `T`, the quotient `N ⧸ Q^∨` is the
algebraic fundamental group `π₁(G)`, which labels the connected components of the affine
Grassmannian `Gr_G`; then `p̄` is the parity map on `π₀(Gr_G)`.

See more: zhu-intro-affine-grassmannians p.26
See more: zhu-intro-affine-grassmannians p.26
Convention: the group enters through its root datum with a base; `π₀(Gr_G)` is taken as `π₁(G) = N ⧸ Q^∨`, its standard identification; `ℤ/2` is written additively as `ZMod 2`, the class of `(2ρ, μ)` standing for the sign `(−1)^(2ρ, μ)` (test `parityMap_fst_eq_iff_neg_one_zpow`). -/
def parityMap [P.IsReduced] (b : P.Base) :
    (N →ₗ[ℤ] ZMod 2) × (N ⧸ P.corootSpan ℤ →ₗ[ℤ] ZMod 2) :=
  ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ P.toLinearMap (∑ i with b.IsPos i, P.root i),
    (P.corootSpan ℤ).liftQ
      ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ P.toLinearMap (∑ i with b.IsPos i, P.root i))
      b.corootSpan_le_ker_parity)

end RootPairing.Base

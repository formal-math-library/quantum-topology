import Canon.Lemmas.RingTheory.OreOfMonomialBasis
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Algebras with a twisted basis are Ore domains

Let `T` be an algebra over a commutative ring `k` with a basis `b` indexed by an additive
commutative group `Λ` such that `b u * b v = c u v • b (u + v)` for scalars `c u v`: a twisted
group algebra of `Λ`. Quantum tori are of this kind. This file proves, without reference to a
particular construction of `T`:

* `TwistedBasis.mul_eq_sum`, `TwistedBasis.repr_mul_apply`: the coordinates of a product;
* `TwistedBasis.noZeroDivisors`: if `k` has no zero divisors, the `c u v` do not vanish and `Λ`
  has unique sums (every lattice does), then `T` has no zero divisors;
* `TwistedBasis.oreSet`: if moreover `k` is nontrivial, the non-zero-divisors of `T` form an Ore
  set, so that Mathlib's `OreLocalization` at them is a division ring, the skew field of
  fractions of `T`. The Ore condition itself is `MonomialBasis.exists_mul_eq_mul_nonZeroDivisors`.
-/

open scoped nonZeroDivisors

namespace TwistedBasis

variable {k T Λ : Type*} [CommRing k] [Ring T] [Algebra k T] [AddCommGroup Λ]

/-- Product of two elements expanded in a basis whose vectors multiply, up to scalars, like the
group elements indexing them. -/
theorem mul_eq_sum (b : Module.Basis Λ k T) (c : Λ → Λ → k)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (x y : T) :
    x * y = ∑ u ∈ (b.repr x).support, ∑ v ∈ (b.repr y).support,
      (b.repr x u * b.repr y v * c u v) • b (u + v) := by
  have hx : x = ∑ u ∈ (b.repr x).support, b.repr x u • b u := by
    conv_lhs => rw [← b.linearCombination_repr x]
    rfl
  have hy : y = ∑ v ∈ (b.repr y).support, b.repr y v • b v := by
    conv_lhs => rw [← b.linearCombination_repr y]
    rfl
  conv_lhs => rw [hx, hy]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, hc, smul_smul, smul_smul]

/-- The coordinate of a product at `w`: the sum of the products of coordinates over the pairs of
exponents adding up to `w`, each weighted by its structure constant. -/
theorem repr_mul_apply [DecidableEq Λ] (b : Module.Basis Λ k T) (c : Λ → Λ → k)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (x y : T) (w : Λ) :
    b.repr (x * y) w = ∑ u ∈ (b.repr x).support, ∑ v ∈ (b.repr y).support,
      if u + v = w then b.repr x u * b.repr y v * c u v else 0 := by
  rw [mul_eq_sum b c hc x y]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- A ring with a basis indexed by a group with unique sums, whose basis vectors multiply like
the group elements up to non-zero scalars of a domain, has no zero divisors. -/
theorem noZeroDivisors [NoZeroDivisors k] [UniqueSums Λ] (b : Module.Basis Λ k T) (c : Λ → Λ → k)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (hc0 : ∀ u v, c u v ≠ 0) : NoZeroDivisors T := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  have hx' : (b.repr x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hx
  have hy' : (b.repr y).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hy
  obtain ⟨u₀, hu₀, v₀, hv₀, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty hx' hy'
  have key := repr_mul_apply b c hc x y (u₀ + v₀)
  rw [hxy] at key
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at key
  rw [Finset.sum_eq_single u₀, Finset.sum_eq_single v₀] at key
  · simp only [if_true] at key
    have h1 : b.repr x u₀ ≠ 0 := Finsupp.mem_support_iff.mp hu₀
    have h2 : b.repr y v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
    exact mul_ne_zero (mul_ne_zero h1 h2) (hc0 u₀ v₀) key.symm
  · intro v hv hne
    rw [if_neg]
    intro heq
    exact hne (huniq hu₀ hv heq).2
  · intro h; exact absurd hv₀ h
  · intro u hu hne
    apply Finset.sum_eq_zero
    intro v hv
    rw [if_neg]
    intro heq
    exact hne (huniq hu hv heq).1
  · intro h; exact absurd hu₀ h

/-- The non-zero-divisors of an algebra with a twisted basis over a domain, indexed by a group
with unique sums and with non-vanishing structure constants, form a left Ore set, so that
Mathlib's Ore localization at them is a division ring. This is a definition and not an instance:
numerators and denominators are obtained by choice, and every choice yields the same
localization. -/
@[instance_reducible]
noncomputable def oreSet [IsDomain k] [UniqueSums Λ] (b : Module.Basis Λ k T) (c : Λ → Λ → k)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (hc0 : ∀ u v, c u v ≠ 0) :
    OreLocalization.OreSet (nonZeroDivisors T) :=
  haveI : NoZeroDivisors T := noZeroDivisors b c hc hc0
  Classical.choice <| OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
    (MonomialBasis.exists_mul_eq_mul_nonZeroDivisors b fun u v => ⟨c u v, hc u v⟩)

end TwistedBasis

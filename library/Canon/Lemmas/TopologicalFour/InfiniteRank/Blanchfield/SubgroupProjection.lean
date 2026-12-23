/-
A unit outside the sum of two one-sided ideals of a group algebra.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.GroupRingCoset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The bimodule projection and the sum `pR + Rp`

The retraction of a group algebra `R = k[G]` onto the algebra of a subgroup `H` is linear over
`k[H]` on both sides.  So, for `p` central in `k[H]`, an element of `k[H]` that `p` does not divide
there lies outside `pR + Rp`.

## Main results

* `TopologicalFour.InfiniteRank.mapDomain_ne_add`: the element outside `pR + Rp`.
* `TopologicalFour.InfiniteRank.eq_mul_of_mul_eq_sq_mul`: `p r ∈ p²R` only if `r ∈ pR`.
-/

open MonoidAlgebra

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {k : Type*} [Ring k] {G H : Type*} [Group G] [Group H] {f : H →* G}
  (hf : Function.Injective f)

include hf

/-- The retraction is linear for multiplication by the subgroup algebra on the left. -/
theorem comapDomain_mapDomain_mul (y : k[H]) (x : k[G]) :
    comapDomain f hf (mapDomain f y * x) = y * comapDomain f hf x := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, add_mul, ha, hb]
  | single h a =>
    ext h'
    simp

/-- The retraction retracts. -/
theorem comapDomain_mapDomain (y : k[H]) : comapDomain f hf (mapDomain f y) = y :=
  coeff_injective (Finsupp.comapDomain_mapDomain f hf y.coeff)

/-- An element of the algebra of a subgroup that is not divisible there by the central `p` lies
outside `pR + Rp` in the algebra `R` of the group. -/
theorem mapDomain_ne_add {c p : k[H]} (hp : ∀ x, Commute p x) (hc : ¬ p ∣ c)
    (x y : k[G]) : mapDomain f p * x + y * mapDomain f p ≠ mapDomain f c := by
  intro h
  have h' := congrArg (comapDomain f hf) h
  rw [comapDomain_add, comapDomain_mapDomain_mul hf, comapDomain_mul_mapDomain hf,
    comapDomain_mapDomain hf, ← (hp _).eq, ← mul_add] at h'
  exact hc ⟨_, h'.symm⟩

/-- An element of the subgroup algebra that is left regular there annihilates nothing from the
left in the group algebra. -/
theorem mapDomain_mul_eq_zero {p : k[H]} (hp : ∀ q, p * q = 0 → q = 0) {x : k[G]}
    (hx : mapDomain f p * x = 0) : x = 0 := by
  refine coeff_injective (Finsupp.ext fun g => ?_)
  have h : comapDomain f hf (x * single g⁻¹ 1) = 0 := hp _ (by
    rw [← comapDomain_mapDomain_mul hf, ← mul_assoc, hx, zero_mul, comapDomain_zero])
  simpa using congrArg (fun z : k[H] => z.coeff 1) h

/-- If `p` is left regular in the subgroup algebra, then `p x` is in `p²R` only for `x` in
`pR`. -/
theorem eq_mul_of_mul_eq_sq_mul {p : k[H]} (hp : ∀ q, p * q = 0 → q = 0) {x y : k[G]}
    (h : mapDomain f p * x = mapDomain f (p * p) * y) : x = mapDomain f p * y := by
  rw [mapDomain_mul, mul_assoc, ← sub_eq_zero, ← mul_sub] at h
  exact sub_eq_zero.1 (mapDomain_mul_eq_zero hf hp h)

omit hf

/-- The powers of an element of infinite order embed the infinite cyclic group. -/
theorem zpowersHom_injective {g : G} (hg : ¬ IsOfFinOrder g) :
    Function.Injective (zpowersHom G g) := fun _ _ h =>
  Multiplicative.toAdd.injective (injective_zpow_iff_not_isOfFinOrder.2 hg h)

end TopologicalFour.InfiniteRank

end

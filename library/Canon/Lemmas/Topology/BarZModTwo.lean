/-
The cyclic group of order two, its homomorphisms to a monoid, and two points of a classifying
space told apart by a real function on the monoid.
-/
import Canon.Lemmas.Topology.BarCells
import Mathlib.Topology.Instances.ZMod

/-!
# The cyclic group of order two and its classifying space

* `ZModTwo.gen`: the generator of `Multiplicative (ZMod 2)`, and `ZModTwo.hom s hs`: the
  homomorphism to a monoid that sends the generator to an element `s` with `s * s = 1`.
* `Monoid.classifyingSpace.cell_single_mid_ne_base`: the middle of the edge of an element `m`
  of a topological monoid is not the base point of the classifying space when a continuous
  real function on the monoid takes different values at `m` and at the unit; then a set made
  of these two points is not preconnected (`Monoid.classifyingSpace.not_isPreconnected_pair`).
-/

universe u

noncomputable section

namespace ZModTwo

/-- The generator of the cyclic group of order two, written multiplicatively. -/
def gen : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- The square of the generator is the unit. -/
theorem gen_mul_gen : gen * gen = 1 := by
  decide

/-- The generator is not the unit. -/
theorem gen_ne_one : gen ≠ 1 := by
  decide

/-- The group has two elements, the unit and the generator. -/
theorem eq_one_or_eq_gen (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = gen := by
  revert g
  decide

/-- The homomorphism from the cyclic group of order two to a monoid that sends the generator
to a given element `s` with `s * s = 1`. -/
def hom {N : Type*} [Monoid N] (s : N) (hs : s * s = 1) : Multiplicative (ZMod 2) →* N where
  toFun g := if g = 1 then 1 else s
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases eq_one_or_eq_gen g with rfl | rfl <;> rcases eq_one_or_eq_gen h with rfl | rfl
    · simp
    · simp
    · simp
    · rw [gen_mul_gen, if_pos rfl, if_neg gen_ne_one, hs]

/-- The homomorphism of an element `s` sends the generator to `s`. -/
theorem hom_gen {N : Type*} [Monoid N] (s : N) (hs : s * s = 1) : hom s hs gen = s :=
  if_neg (c := gen = 1) (t := (1 : N)) gen_ne_one

/-- The real function on the cyclic group of order two with the value `0` at the unit and `1`
at the generator. -/
def indicator : C(Multiplicative (ZMod 2), ℝ) :=
  ⟨fun g => if g = 1 then 0 else 1, continuous_of_discreteTopology⟩

/-- The indicator is `0` at the unit. -/
theorem indicator_one : indicator 1 = 0 :=
  if_pos (c := (1 : Multiplicative (ZMod 2)) = 1) (t := (0 : ℝ)) (e := (1 : ℝ)) rfl

/-- The indicator is `1` at the generator. -/
theorem indicator_gen : indicator gen = 1 :=
  if_neg (c := gen = 1) (t := (0 : ℝ)) gen_ne_one

end ZModTwo

namespace Monoid.classifyingSpace

open BarSimplex

variable {M : Type u} [Monoid M] [TopologicalSpace M]

/-- The middle of the edge of an element `m` of a topological monoid is not the base point of
the classifying space, as soon as a continuous real function on the monoid takes different
values at `m` and at the unit. -/
theorem cell_single_mid_ne_base (φ : C(M, ℝ)) {m : M} (h : φ m ≠ φ 1) :
    cell (single m) mid ≠ (base : Monoid.classifyingSpace M) := fun hc => by
  have h' := congrArg (weight φ) hc
  rw [weight_cell_single_mid, weight_base] at h'
  exact h (by linarith)

/-- A set that consists of the base point of the classifying space and the middle of the edge
of an element `m` is not preconnected, as soon as a continuous real function on the monoid takes
different values at `m` and at the unit. -/
theorem not_isPreconnected_pair (φ : C(M, ℝ)) {m : M} (h : φ m ≠ φ 1)
    {s : Set (Monoid.classifyingSpace M)} (h0 : base ∈ s) (h1 : cell (single m) mid ∈ s)
    (hs : ∀ p ∈ s, p = base ∨ p = cell (single m) mid) : ¬ IsPreconnected s := fun hp => by
  have hi := hp.image (weight φ) (weight φ).continuous.continuousOn
  have hmem : (φ 1 + (φ 1 + φ m) / 2) / 2 ∈ Set.uIcc (φ 1) ((φ 1 + φ m) / 2) := by
    rw [Set.mem_uIcc]
    rcases le_total (φ 1) (φ m) with hle | hle
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨p, hp', hw⟩ := hi.ordConnected.uIcc_subset ⟨base, h0, weight_base φ⟩
    ⟨_, h1, weight_cell_single_mid φ m⟩ hmem
  rcases hs p hp' with rfl | rfl
  · rw [weight_base] at hw
    exact h (by linarith)
  · rw [weight_cell_single_mid] at hw
    exact h (by linarith)

/-- The classifying space of the cyclic group of order two is not a point: the middle of the
edge of the generator is not the base point. -/
theorem cell_single_gen_mid_ne_base :
    cell (single ZModTwo.gen) mid ≠ (base : Monoid.classifyingSpace (Multiplicative (ZMod 2))) :=
  cell_single_mid_ne_base ZModTwo.indicator (by
    rw [ZModTwo.indicator_one, ZModTwo.indicator_gen]
    exact one_ne_zero)

end Monoid.classifyingSpace

end

import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

namespace DominantWeightPolynomial

open Polynomial

/-- Multiplication `x ↦ (y ↦ x y)` is a bijection of `ℚ[X]` onto its dual.

See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
theorem mul_bijective : Function.Bijective (LinearMap.mul ℚ[X] ℚ[X]) :=
  ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- The roots `±2` of `A₁` in `ℚ[X]`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
def rootEmb : Bool ↪ ℚ[X] := ⟨fun b => bif b then 2 else -2, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The coroots `±1` of `A₁` in `ℚ[X]`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
def corootEmb : Bool ↪ ℚ[X] := ⟨fun b => bif b then 1 else -1, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The value of `rootEmb`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem rootEmb_apply (b : Bool) : rootEmb b = bif b then 2 else -2 := rfl

/-- The value of `corootEmb`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem corootEmb_apply (b : Bool) : corootEmb b = bif b then 1 else -1 := rfl

/-- The root pairing `A₁` over `ℚ[X]`, pairing `⟨x, y⟩ = x y`, `α = 2`, `α^∨ = 1`.
Auxiliary definition.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
def aOne : RootPairing Bool ℚ[X] ℚ[X] ℚ[X] where
  toLinearMap := LinearMap.mul ℚ[X] ℚ[X]
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ mul_bijective
  root := rootEmb
  coroot := corootEmb
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The pairing of `aOne`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem aOne_pairing (x y : ℚ[X]) : aOne.toLinearMap x y = x * y := rfl

/-- The roots of `aOne`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem aOne_root (b : Bool) : aOne.root b = bif b then 2 else -2 := rfl

/-- The coroots of `aOne`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem aOne_coroot (b : Bool) : aOne.coroot b = bif b then 1 else -1 := rfl

/-- The pairing of the dual pairing `aOne.flip`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem aOne_flip_pairing (y x : ℚ[X]) : aOne.flip.toLinearMap y x = x * y := rfl

/-- The coroots of the dual pairing `aOne.flip` (the roots of `aOne`).

See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem aOne_flip_coroot (b : Bool) : aOne.flip.coroot b = bif b then 2 else -2 := rfl

/-- The base `{α}` of `A₁` over `ℚ[X]`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
def aOneBase : aOne.Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (aOne.ne_zero true)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (aOne.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · right
      have h : -aOne.root false = aOne.root true := by simp [aOne]
      rw [h]; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      have h : -aOne.coroot false = aOne.coroot true := by simp
      rw [h]; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩

/-- The support of `aOneBase`.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
@[simp] theorem aOneBase_support : aOneBase.support = {true} := rfl

/-- Over `ℚ[X]` the weight `1` (`⟨1, α^∨⟩ = 1 ∈ ℕ`) is dominant and the weight `X`
(`⟨X, α^∨⟩ = X`, not the image of a natural number) is not.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
See more: lusztig-asterisque-101-q-analog, §2, unnumbered, prose.
Catalogue: rt-def-dominant-weight. -/
theorem one_mem_X_not_mem_dominantWeightMonoid :
    (1 : ℚ[X]) ∈ aOneBase.dominantWeightMonoid ∧ (X : ℚ[X]) ∉ aOneBase.dominantWeightMonoid := by
  refine ⟨fun i hi => ⟨1, ?_⟩, fun h => ?_⟩
  · rw [aOneBase_support, Finset.coe_singleton, Set.mem_singleton_iff] at hi
    subst hi; simp
  · obtain ⟨n, hn⟩ := h true (by simp)
    simp only [aOne_pairing, aOne_coroot, cond_true, mul_one] at hn
    exact X_ne_C (n : ℚ) (by rw [map_natCast]; exact hn)

/-- Over `ℚ[X]` the coweight `1` (`⟨α, 1⟩ = 2 ∈ ℕ`) is dominant and the coweight `X`
(`⟨α, X⟩ = 2 X`) is not.
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
Catalogue: rt-def-dominant-weight. -/
theorem one_mem_X_not_mem_dominantCoweights :
    (1 : ℚ[X]) ∈ aOneBase.dominantCoweights ∧ (X : ℚ[X]) ∉ aOneBase.dominantCoweights := by
  refine ⟨fun i hi => ⟨2, ?_⟩, fun h => ?_⟩
  · have hi' : i = true := by simpa using hi
    subst hi'; norm_num
  · obtain ⟨n, hn⟩ := h true (by simp)
    simp only [aOne_flip_pairing, aOne_flip_coroot, cond_true] at hn
    have h2 : C (1 / 2 : ℚ) * (2 * X) = C (1 / 2 : ℚ) * (n : ℚ[X]) := by rw [hn]
    rw [← mul_assoc, ← map_ofNat C 2, ← C_mul, ← map_natCast C n, ← C_mul] at h2
    rw [show (1 / 2 : ℚ) * 2 = 1 by norm_num, C_1, one_mul] at h2
    exact X_ne_C _ h2

/-- The ring `ℚ[X]` is not a field, so `aOne` is not a root system over a field (Lusztig's
regime); and there is no ring isomorphism `ℚ[X] ≃+* ℤ` (in `ℚ[X]` the element `2` is a unit, in `ℤ`
it is not), so `aOne` is not a root datum over `ℤ` (Gaitsgory's regime).
See more: gaitsgory-outline-gl2, §10.2.1, unnumbered.
See more: lusztig-asterisque-101-q-analog, §2, unnumbered, prose.
Catalogue: rt-def-dominant-weight. -/
theorem not_isField_and_isEmpty_ringEquiv_int :
    ¬ IsField ℚ[X] ∧ IsEmpty (ℚ[X] ≃+* ℤ) := by
  refine ⟨Polynomial.not_isField (R := ℚ), ⟨fun e => ?_⟩⟩
  have h1 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  have h2 := congrArg e h1
  rw [map_mul, map_one, map_ofNat] at h2
  omega

end DominantWeightPolynomial

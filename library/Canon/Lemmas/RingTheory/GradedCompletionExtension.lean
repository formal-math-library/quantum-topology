/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.GradedCompletionAction
import Mathlib.Topology.Algebra.Monoid

/-!
# Extending graded bilinear maps to formal sums

A bilinear map `B` that adds degrees extends in only one way to a continuous bilinear map of formal
sums of homogeneous elements, for the product topology of the discrete spaces of homogeneous
elements: by collecting the terms of equal degree.

## Main results

* `GradedBilin.eq_extend_iff`
-/

open Filter Finset Topology

namespace GradedBilin

variable {R A M N : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] {𝒜 : ℕ → Submodule R A} {ℳ : ℕ → Submodule R M}
  {𝒩 : ℕ → Submodule R N}

/-- A formal sum of homogeneous elements is the limit of its partial sums. -/
theorem tendsto_sum_single [∀ d, TopologicalSpace (𝒜 d)] (a : (d : ℕ) → 𝒜 d) :
    Tendsto (fun N => ∑ d ∈ range N, Pi.single d (a d)) atTop (𝓝 a) := by
  refine tendsto_pi_nhds.2 fun d => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop d] with N hN
  rw [Finset.sum_apply, sum_eq_single d (fun i _ hi => Pi.single_eq_of_ne hi.symm _)
    fun h => (h (mem_range.2 hN)).elim, Pi.single_eq_same]

/-- The extension of a degree-adding bilinear map to formal sums takes homogeneous elements to
their value. -/
theorem extend_single_single {B : A →ₗ[R] M →ₗ[R] N}
    (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q)) (p q : ℕ) (a : 𝒜 p) (x : ℳ q) :
    extend 𝒜 ℳ 𝒩 B hB (Pi.single p a) (Pi.single q x) =
      Pi.single (p + q) ⟨B a x, hB p q a a.2 x x.2⟩ := by
  funext n
  apply Subtype.ext
  rw [extend_apply]
  obtain rfl | h := eq_or_ne n (p + q)
  · rw [sum_eq_single (p, q), Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    · intro i hi h
      obtain h | h : i.1 ≠ p ∨ i.2 ≠ q := by
        rw [← not_and_or]
        exact fun h' => h (Prod.ext h'.1 h'.2)
      · simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne h]
    · exact fun h => (h (mem_antidiagonal.2 rfl)).elim
  · rw [Pi.single_eq_of_ne h]
    refine sum_eq_zero fun i hi => ?_
    obtain h | h : i.1 ≠ p ∨ i.2 ≠ q := by
      rw [← not_and_or]
      rintro ⟨rfl, rfl⟩
      exact h (mem_antidiagonal.1 hi).symm
    · simp [Pi.single_eq_of_ne h]
    · simp [Pi.single_eq_of_ne h]

variable [∀ d, TopologicalSpace (𝒜 d)] [∀ d, DiscreteTopology (𝒜 d)]
  [∀ d, TopologicalSpace (ℳ d)] [∀ d, DiscreteTopology (ℳ d)] [∀ d, TopologicalSpace (𝒩 d)]

/-- The extension of a degree-adding bilinear map to formal sums is continuous, for the product
topology of the discrete spaces of homogeneous elements. -/
theorem continuous_extend {B : A →ₗ[R] M →ₗ[R] N}
    (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q)) :
    Continuous fun z : ((d : ℕ) → 𝒜 d) × ((d : ℕ) → ℳ d) => extend 𝒜 ℳ 𝒩 B hB z.1 z.2 := by
  refine continuous_pi fun n => continuous_iff_continuousAt.2 fun z => ?_
  have h₁ : ∀ᶠ y in 𝓝 z, ∀ d ∈ range (n + 1), y.1 d = z.1 d := (eventually_all_finset _).2
    fun d _ => ((continuous_apply d).comp continuous_fst).continuousAt.eventually
      ((isOpen_discrete {z.1 d}).mem_nhds rfl)
  have h₂ : ∀ᶠ y in 𝓝 z, ∀ d ∈ range (n + 1), y.2 d = z.2 d := (eventually_all_finset _).2
    fun d _ => ((continuous_apply d).comp continuous_snd).continuousAt.eventually
      ((isOpen_discrete {z.2 d}).mem_nhds rfl)
  refine (continuousAt_const (y := extend 𝒜 ℳ 𝒩 B hB z.1 z.2 n)).congr
    (h₁.and h₂ |>.mono fun y hy => Subtype.ext ?_)
  rw [extend_apply, extend_apply]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_antidiagonal.1 hi
  rw [hy.1 i.1 (mem_range.2 (by lia)), hy.2 i.2 (mem_range.2 (by lia))]

/-- The extension of a degree-adding bilinear map to formal sums is its only continuous bilinear
extension, for the product topology of the discrete spaces of homogeneous elements. -/
theorem eq_extend_iff [∀ d, T2Space (𝒩 d)] {B : A →ₗ[R] M →ₗ[R] N}
    {hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ ℳ q, B a x ∈ 𝒩 (p + q)}
    {F : ((d : ℕ) → 𝒜 d) →ₗ[R] ((d : ℕ) → ℳ d) →ₗ[R] ((d : ℕ) → 𝒩 d)} :
    F = extend 𝒜 ℳ 𝒩 B hB ↔
      (Continuous fun z : ((d : ℕ) → 𝒜 d) × ((d : ℕ) → ℳ d) => F z.1 z.2) ∧
      ∀ p q (a : 𝒜 p) (x : ℳ q),
        F (Pi.single p a) (Pi.single q x) = Pi.single (p + q) ⟨B a x, hB p q a a.2 x x.2⟩ := by
  refine ⟨fun h => h ▸ ⟨continuous_extend hB, extend_single_single hB⟩, fun ⟨hF, hs⟩ => ?_⟩
  ext1 a
  ext1 x
  have ht := (tendsto_sum_single a).prodMk_nhds (tendsto_sum_single x)
  refine tendsto_nhds_unique ((hF.tendsto (a, x)).comp ht)
    ((((continuous_extend hB).tendsto (a, x)).comp ht).congr fun N => ?_)
  simp [map_sum, LinearMap.sum_apply, hs, extend_single_single]

end GradedBilin

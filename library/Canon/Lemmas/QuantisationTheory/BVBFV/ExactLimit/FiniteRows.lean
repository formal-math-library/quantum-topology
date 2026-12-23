/-
Linear maps of families that use finitely many entries for each entry of the value.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Closed images of linear maps with finite rows

A linear map between spaces of arbitrary families in which every entry of the value depends on
finitely many entries of the argument is the transpose of a linear map of finite combinations.
So its image is the annihilator of the combinations that it kills, and is closed in the topology
of entrywise convergence.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set
open scoped Topology

namespace QuantisationTheory.BVBFV

variable {I J 𝕜 : Type*} [Field 𝕜] {T : (J → 𝕜) →ₗ[𝕜] (I → 𝕜)}

/-- A linear map in which each entry of the value depends on finitely many entries of the argument
is given by finite rows. -/
theorem exists_rows
    (hT : ∀ i, ∃ s : Finset J, ∀ x : J → 𝕜, (∀ j ∈ s, x j = 0) → T x i = 0) :
    ∃ r : I → J →₀ 𝕜, ∀ x i, T x i = Finsupp.linearCombination 𝕜 x (r i) := by
  classical
  choose s hs using hT
  refine ⟨fun i => ∑ j ∈ s i, Finsupp.single j (T (Pi.single j 1) i), fun x i => ?_⟩
  simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul]
  have h := hs i (x - ∑ j ∈ s i, x j • Pi.single j (1 : 𝕜)) fun j hj => by
    simp [Finset.sum_apply, Pi.single_apply, hj]
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A family is the value of the map given by the rows `r` exactly when every combination of the
rows that vanishes annihilates it. -/
theorem exists_linearCombination_row_eq_iff (r : I → J →₀ 𝕜) (y : I → 𝕜) :
    (∃ x : J → 𝕜, ∀ i, Finsupp.linearCombination 𝕜 x (r i) = y i) ↔
      ∀ c : I →₀ 𝕜, Finsupp.linearCombination 𝕜 r c = 0 →
        Finsupp.linearCombination 𝕜 y c = 0 := by
  constructor
  · rintro ⟨x, hx⟩ c hc
    have : Finsupp.linearCombination 𝕜 y c =
        Finsupp.linearCombination 𝕜 x (Finsupp.linearCombination 𝕜 r c) := by
      rw [Finsupp.linearCombination_apply 𝕜 c (v := r), Finsupp.linearCombination_apply 𝕜 c (v := y),
        map_finsuppSum]
      exact Finsupp.sum_congr fun i _ => by rw [map_smul, hx]
    rw [this, hc, map_zero]
  · intro h
    set R := Finsupp.linearCombination 𝕜 r
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((LinearMap.ker R).liftQ (Finsupp.linearCombination 𝕜 y) h ∘ₗ
        R.quotKerEquivRange.symm.toLinearMap)
    refine ⟨fun j => φ (Finsupp.single j (1 : 𝕜)), fun i => ?_⟩
    have hφ' : Finsupp.linearCombination 𝕜 (fun j => φ (Finsupp.single j (1 : 𝕜))) = φ :=
      Finsupp.lhom_ext fun j a => by
        rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single_one]
    rw [hφ']
    have hi : R (Finsupp.single i 1) = r i := by simp [R]
    have := LinearMap.congr_fun hφ ⟨r i, Finsupp.single i 1, hi⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
    have hmem : (⟨r i, Finsupp.single i 1, hi⟩ : LinearMap.range R) =
        R.quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single i 1)) := Subtype.ext (by
      rw [LinearMap.quotKerEquivRange_apply_mk]; exact hi.symm)
    rw [this, hmem, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (Submodule.liftQ_apply _ _ _).trans (by simp)

/-- **The image of a linear map with finite rows is closed** for entrywise convergence. -/
theorem isClosed_range_of_finite_rows [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T1Space 𝕜]
    (hT : ∀ i, ∃ s : Finset J, ∀ x : J → 𝕜, (∀ j ∈ s, x j = 0) → T x i = 0) :
    IsClosed (Set.range T) := by
  obtain ⟨r, hr⟩ := exists_rows hT
  have hset : Set.range T = ⋂ (c : I →₀ 𝕜) (_ : Finsupp.linearCombination 𝕜 r c = 0),
      (fun y : I → 𝕜 => Finsupp.linearCombination 𝕜 y c) ⁻¹' {0} := by
    ext y
    rw [Set.mem_iInter₂]
    refine Iff.trans ⟨?_, ?_⟩ (exists_linearCombination_row_eq_iff r y)
    · rintro ⟨x, rfl⟩
      exact ⟨x, fun i => (hr x i).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, funext fun i => (hr x i).trans (hx i)⟩
  rw [hset]
  refine isClosed_iInter fun c => isClosed_iInter fun _ => IsClosed.preimage ?_ isClosed_singleton
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  fun_prop

/-- An entrywise limit of values of a map with finite rows is a value. -/
theorem mem_range_of_tendsto [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T1Space 𝕜]
    (hT : ∀ i, ∃ s : Finset J, ∀ x : J → 𝕜, (∀ j ∈ s, x j = 0) → T x i = 0)
    {α : Type*} {f : Filter α} [f.NeBot] {x : α → J → 𝕜} {y : I → 𝕜}
    (h : ∀ i, Tendsto (fun a => T (x a) i) f (𝓝 (y i))) : y ∈ Set.range T :=
  (isClosed_range_of_finite_rows hT).mem_of_tendsto (tendsto_pi_nhds.2 h)
    (Eventually.of_forall fun a => ⟨x a, rfl⟩)

end QuantisationTheory.BVBFV

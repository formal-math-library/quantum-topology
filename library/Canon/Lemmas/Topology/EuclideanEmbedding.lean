/-
Compact spaces that lie locally in a Euclidean space lie in one.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact spaces in Euclidean spaces

A compact Hausdorff space, each point of which has a neighbourhood that is mapped continuously and
injectively to a Euclidean space of a fixed dimension, is mapped so itself to some Euclidean space.

## Main result

* `exists_continuous_injective_of_local`
-/

open Set Function Topology

/-- A compact Hausdorff space that lies locally in a Euclidean space lies in one. -/
theorem exists_continuous_injective_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {m : ℕ}
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ e : X → Fin m → ℝ, ContinuousOn e U ∧ InjOn e U) :
    ∃ (k : ℕ) (e : X → Fin k → ℝ), Continuous e ∧ Injective e := by
  choose U hU e he hinj using h
  have key (x : X) : ∃ φ : C(X, ℝ), tsupport φ ⊆ interior (U x) ∧ ∀ᶠ y in 𝓝 x, φ y = 1 := by
    obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 (hU x))
    obtain ⟨φ, hφ, hφt, -⟩ := exists_tsupport_one_of_isOpen_isClosed isOpen_interior
      isClosed_closure.isCompact htc htU
    exact ⟨φ, hφ, Filter.mem_of_superset ht fun y hy => hφt hy⟩
  choose φ hφ hφ1 using key
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover _ hφ1
  let f : X → s → ℝ × (Fin m → ℝ) := fun y x => (φ x y, φ x y • e x y)
  have hf : Continuous f := by
    refine continuous_pi fun x => (φ x).continuous.prodMk
      (continuous_iff_continuousAt.2 fun y => ?_)
    by_cases hy : y ∈ tsupport (φ x)
    · exact (φ x).continuous.continuousAt.smul
        ((he x).continuousAt (mem_interior_iff_mem_nhds.1 (hφ x hy)))
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  refine ⟨_, _, (Module.finBasis ℝ (s → ℝ × (Fin m → ℝ))).equivFunL.continuous.comp hf,
    (ContinuousLinearEquiv.injective _).comp fun y z hyz => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs.ge (mem_univ y))
  have h₁ := congrArg Prod.fst (congrFun hyz ⟨x, hx⟩)
  have h₂ := congrArg Prod.snd (congrFun hyz ⟨x, hx⟩)
  have hy : φ x y = 1 := hy
  have hz : φ x z = 1 := h₁.symm.trans hy
  have mem {w : X} (hw : φ x w = 1) : w ∈ U x :=
    interior_subset (hφ x (subset_tsupport _ (by simp [hw])))
  refine hinj x (mem hy) (mem hz) ?_
  simpa [f, hy, hz] using h₂

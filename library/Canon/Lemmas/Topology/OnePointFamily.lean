/-
Continuous families of maps between one-point compactifications.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Families of maps of one-point compactifications

A continuous family of maps extends to the one-point compactifications if the preimages of every
compact set under all its members lie in one compact set.

## Main results

* `OnePoint.continuous_map_uncurry`.
-/

open Topology

namespace OnePoint

/-- A continuous family of maps extends to one-point compactifications if the preimages of a compact
set lie in one compact set. -/
theorem continuous_map_uncurry {P A B : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace B] {φ : P → A → B} (hφ : Continuous fun q : P × A => φ q.1 q.2)
    (h : ∀ s : Set B, IsClosed s → IsCompact s →
      ∃ t : Set A, IsClosed t ∧ IsCompact t ∧ ∀ p x, φ p x ∈ s → x ∈ t) :
    Continuous fun q : P × OnePoint A => OnePoint.map (φ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p, x⟩ => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine (nhds_basis_opens _).tendsto_right_iff.2 fun s ⟨hs, hso⟩ => ?_
    obtain ⟨hc, hk⟩ := (OnePoint.isOpen_iff_of_mem hs).1 hso
    obtain ⟨t, htc, htk, ht⟩ := h _ hc hk
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem
      ((OnePoint.isOpen_compl_image_coe.2 ⟨htc, htk⟩).mem_nhds fun ⟨y, _, hy⟩ =>
        OnePoint.coe_ne_infty y hy)) ?_
    rintro ⟨q, y⟩ ⟨-, hy⟩
    induction y using OnePoint.rec with
    | infty => exact hs
    | coe y =>
      by_contra hmem
      exact hy ⟨y, ht q y hmem, rfl⟩
  | coe x =>
    have he : IsOpenEmbedding (Prod.map id ((↑) : A → OnePoint A) : P × A → P × OnePoint A) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p, x))).1 (OnePoint.continuous_coe.comp hφ).continuousAt

end OnePoint

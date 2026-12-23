/-
Homeomorphisms with pairwise disjoint, locally finite supports make one homeomorphism.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyFinite

/-!
# Homeomorphisms with disjoint supports

A family of homeomorphisms of a space, each the identity outside a closed set, where the closed
sets are pairwise disjoint and form a locally finite family, is glued to one homeomorphism which
agrees with each member away from the supports of the others.

## Main results

* `Homeomorph.exists_eq_of_disjoint_supports`
-/

open Set Function Topology

namespace Homeomorph

variable {ι X : Type*} [TopologicalSpace X]

/-- A homeomorphism that is the identity off a set keeps that set. -/
theorem apply_mem_of_eq_id_off {T : X ≃ₜ X} {C : Set X} (hT : ∀ x ∉ C, T x = x) {x : X}
    (hx : x ∈ C) : T x ∈ C := by
  by_contra h
  exact h ((T.injective (hT _ h)).symm ▸ hx)

/-- The inverse of a homeomorphism that is the identity off a set is the identity off it. -/
theorem symm_eq_id_off {T : X ≃ₜ X} {C : Set X} (hT : ∀ x ∉ C, T x = x) {x : X}
    (hx : x ∉ C) : T.symm x = x := by
  conv_lhs => rw [← hT x hx]
  exact T.symm_apply_apply x

/-- The map that is `T i` on the support `C i` and the identity elsewhere. -/
private noncomputable def glue (T : ι → X ≃ₜ X) (C : ι → Set X) (x : X) : X :=
  open Classical in if h : ∃ i, x ∈ C i then T h.choose x else x

private theorem glue_eq {T : ι → X ≃ₜ X} {C : ι → Set X} (hT : ∀ i, ∀ x ∉ C i, T i x = x)
    {i : ι} {x : X} (h : ∀ j, j ≠ i → x ∉ C j) : glue T C x = T i x := by
  classical
  by_cases hex : ∃ j, x ∈ C j
  · have : hex.choose = i := by_contra fun hne => h _ hne hex.choose_spec
    simp [glue, dif_pos hex, this]
  · simp only [glue, dif_neg hex]
    exact (hT i x fun hi => hex ⟨i, hi⟩).symm

private theorem glue_left_inverse {T S : ι → X ≃ₜ X} {C : ι → Set X}
    (hT : ∀ i, ∀ x ∉ C i, T i x = x) (hS : ∀ i, ∀ x ∉ C i, S i x = x)
    (hST : ∀ i x, S i (T i x) = x) (hd : Pairwise (Disjoint on C)) (x : X) :
    glue S C (glue T C x) = x := by
  classical
  by_cases h : ∃ i, x ∈ C i
  · obtain ⟨i, hi⟩ := h
    have hsep : ∀ {y}, y ∈ C i → ∀ j, j ≠ i → y ∉ C j := fun hy j hj hyj =>
      disjoint_left.1 (hd hj) hyj hy
    rw [glue_eq hT (hsep hi), glue_eq hS (hsep (apply_mem_of_eq_id_off (hT i) hi)), hST]
  · simp [glue, dif_neg h]

private theorem continuous_glue {T : ι → X ≃ₜ X} {C : ι → Set X}
    (hT : ∀ i, ∀ x ∉ C i, T i x = x) (hd : Pairwise (Disjoint on C)) (hfin : LocallyFinite C)
    (hC : ∀ i, IsClosed (C i)) : Continuous (glue T C) := by
  classical
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : ∃ i, x ∈ C i
  · obtain ⟨i, hi⟩ := h
    refine (T i).continuous.continuousAt.congr ?_
    filter_upwards [hfin.iInter_compl_mem_nhds hC x] with y hy
    refine (glue_eq hT fun j hj => ?_).symm
    exact mem_iInter₂.1 hy j (fun hxj => disjoint_left.1 (hd hj) hxj hi)
  · refine continuousAt_id.congr ?_
    filter_upwards [hfin.iInter_compl_mem_nhds hC x] with y hy
    have : ¬∃ j, y ∈ C j := fun ⟨j, hj⟩ => mem_iInter₂.1 hy j (fun hxj => h ⟨j, hxj⟩) hj
    simp [glue, dif_neg this]

/-- Homeomorphisms supported in pairwise disjoint closed sets of a locally finite family are glued
to one homeomorphism: it agrees with the `i`-th one off the other supports and is the identity
off all of them. -/
theorem exists_eq_of_disjoint_supports (T : ι → X ≃ₜ X) {C : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) (hfin : LocallyFinite C) (hd : Pairwise (Disjoint on C))
    (hT : ∀ i, ∀ x ∉ C i, T i x = x) :
    ∃ H : X ≃ₜ X, (∀ i x, (∀ j, j ≠ i → x ∉ C j) → H x = T i x) ∧
      ∀ x, (∀ i, x ∉ C i) → H x = x := by
  classical
  have hS : ∀ i, ∀ x ∉ C i, (T i).symm x = x := fun i x hx => symm_eq_id_off (hT i) hx
  refine ⟨⟨⟨glue T C, glue (fun i => (T i).symm) C,
      glue_left_inverse hT hS (fun i => (T i).symm_apply_apply) hd,
      glue_left_inverse hS hT (fun i => (T i).apply_symm_apply) hd⟩,
      continuous_glue hT hd hfin hC, continuous_glue hS hd hfin hC⟩,
    fun i x h => glue_eq hT h, fun x h => ?_⟩
  show glue T C x = x
  simp [glue, h]

end Homeomorph

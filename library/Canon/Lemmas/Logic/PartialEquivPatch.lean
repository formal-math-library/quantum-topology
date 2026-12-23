/-
A bijection acting through a family of partial bijections with disjoint sources.
-/
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Patching a set along partial bijections with disjoint sources

Let `ψ i : PartialEquiv X P` be a family of partial bijections of `X` with a common model `P`,
with pairwise disjoint sources, and let `J i : P → P` be a family of maps of the model.  The map
`PartialEquiv.patch ψ J` of `X` acts on the source of `ψ i` as `J i` read through `ψ i`, and
fixes the points outside all the sources.  When every `J i` is a bijection of `P` preserving the
target of `ψ i`, it is a bijection of `X` (`PartialEquiv.patchEquiv`).

This is the set-theoretic part of the modification of a manifold by diffeomorphisms supported in
disjoint charts.
-/

open Set

namespace PartialEquiv

variable {ι X P : Type*}

open Classical in
/-- The map of `X` which, on the source of each partial bijection `ψ i`, is the map `J i` of the
model read through `ψ i`, and which fixes the points outside the sources.  It is meant for
partial bijections with pairwise disjoint sources; in general one of the sources containing the
point is chosen. -/
noncomputable def patch (ψ : ι → PartialEquiv X P) (J : ι → P → P) (x : X) : X :=
  if h : ∃ i, x ∈ (ψ i).source then (ψ h.choose).symm (J h.choose (ψ h.choose x)) else x

variable {ψ : ι → PartialEquiv X P}

/-- On the source of `ψ i` the patched map is `J i` read through `ψ i`. -/
theorem patch_of_mem (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    (J : ι → P → P) {i : ι} {x : X} (hx : x ∈ (ψ i).source) :
    patch ψ J x = (ψ i).symm (J i (ψ i x)) := by
  have h : ∃ i, x ∈ (ψ i).source := ⟨i, hx⟩
  have hi : h.choose = i := hψ _ _ x h.choose_spec hx
  unfold patch
  rw [dif_pos h, hi]

/-- Outside the sources the patched map is the identity. -/
theorem patch_of_forall_notMem (J : ι → P → P) {x : X} (hx : ∀ i, x ∉ (ψ i).source) :
    patch ψ J x = x := by
  unfold patch
  rw [dif_neg fun ⟨i, hi⟩ => hx i hi]

/-- The patched map preserves the source of each `ψ i`, when `J i` preserves its target. -/
theorem patch_mem_source (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    {J : ι → P → P} (hJ : ∀ i p, p ∈ (ψ i).target → J i p ∈ (ψ i).target) {i : ι} {x : X}
    (hx : x ∈ (ψ i).source) : patch ψ J x ∈ (ψ i).source := by
  rw [patch_of_mem hψ J hx]
  exact (ψ i).map_target (hJ i _ ((ψ i).map_source hx))

/-- Patching by left inverses undoes patching. -/
theorem patch_patch (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    {J J' : ι → P → P} (hJ : ∀ i p, p ∈ (ψ i).target → J i p ∈ (ψ i).target)
    (hJ' : ∀ i p, p ∈ (ψ i).target → J' i (J i p) = p) (x : X) :
    patch ψ J' (patch ψ J x) = x := by
  by_cases h : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hx⟩ := h
    rw [patch_of_mem hψ J' (patch_mem_source hψ hJ hx), patch_of_mem hψ J hx,
      (ψ i).right_inv (hJ i _ ((ψ i).map_source hx)), hJ' i _ ((ψ i).map_source hx),
      (ψ i).left_inv hx]
  · push Not at h
    rw [patch_of_forall_notMem J h, patch_of_forall_notMem J' h]

/-- The patched map fixes the points outside a family of sets `C i` such that `J i` does nothing
at the images of the points of the source of `ψ i` outside `C i`. -/
theorem patch_eq_self (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    {J : ι → P → P} {C : ι → Set X}
    (hJC : ∀ i, ∀ x ∈ (ψ i).source, x ∉ C i → J i (ψ i x) = ψ i x) {x : X}
    (hx : ∀ i, x ∉ C i) : patch ψ J x = x := by
  by_cases h : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := h
    rw [patch_of_mem hψ J hi, hJC i x hi (hx i), (ψ i).left_inv hi]
  · push Not at h
    exact patch_of_forall_notMem J h

/-- The bijection of `X` which, on the source of each partial bijection `ψ i`, is the bijection
`J i` of the model read through `ψ i`, and which fixes the points outside the sources: the
sources are pairwise disjoint and each `J i` preserves the target of `ψ i`. -/
noncomputable def patchEquiv (ψ : ι → PartialEquiv X P)
    (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j) (J : ι → Equiv.Perm P)
    (hJ : ∀ i p, J i p ∈ (ψ i).target ↔ p ∈ (ψ i).target) : Equiv.Perm X where
  toFun := patch ψ fun i => J i
  invFun := patch ψ fun i => (J i).symm
  left_inv := patch_patch hψ (fun i p hp => (hJ i p).2 hp)
    fun i p _ => (J i).symm_apply_apply p
  right_inv := patch_patch hψ
    (fun i p hp => (hJ i _).1 (by rwa [Equiv.apply_symm_apply]))
    fun i p _ => (J i).apply_symm_apply p

end PartialEquiv

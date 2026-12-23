/-
Maps that shift the labels of clusters of generators.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Supported
import Canon.Lemmas.MonopoleFloer.Levels.ClusterContraction
import Mathlib.Tactic.Linarith

/-!
# Shift maps

The labels of the clusters are the pairs `(x, n)` of a generator `x` of a Heegaard diagram and a
number `n`. The action of a monopole complex raises the degrees in the clusters, except on the way
from `(x, n + 1)` to `(x, n)`.

## Main definition

* `MonopoleFloer.IsShiftMap A a lab deg U`: the map `U` leads from `(x, n + 1)` to `(x, n)`, up to
  terms of larger inner degrees.

## Main results

* `MonopoleFloer.IsShiftMap.comp`: compositions with maps of clusters.
* `MonopoleFloer.IsShiftMap.eq_of_functional_ne_zero`: shift maps between two clusters.
-/

open Finsupp

namespace MonopoleFloer

variable {R G B B' : Type*} [CommRing R] {A : G → ℝ} {a : ℝ} {lab : B → G × ℕ} {deg : B → ℤ}
  {lab' : B' → G × ℕ} {deg' : B' → ℤ} {U : Module.End R (B →₀ R)}

/-- The map `U` leads from labels of action at most `a` to labels of smaller action, and it raises
the inner degrees, except between the labels `(x, n + 1)` and `(x, n)`. -/
def IsShiftMap (A : G → ℝ) (a : ℝ) (lab : B → G × ℕ) (deg : B → ℤ)
    (U : Module.End R (B →₀ R)) : Prop :=
  ∀ g, A (lab g).1 + (lab g).2 ≤ a → ∀ g', U (single g 1) g' ≠ 0 →
    lab g = ((lab g').1, (lab g').2 + 1) ∧ deg g' = deg g ∨
      A (lab g').1 + (lab g').2 < A (lab g).1 + (lab g).2 ∧ deg g < deg g'

namespace IsShiftMap

/-- Shift maps lower the action, and they do not lower the inner degrees. -/
theorem lt_and_le (hU : IsShiftMap A a lab deg U) {g : B} (hg : A (lab g).1 + (lab g).2 ≤ a)
    {g' : B} (h : U (single g 1) g' ≠ 0) :
    A (lab g').1 + (lab g').2 < A (lab g).1 + (lab g).2 ∧ deg g ≤ deg g' := by
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hU g hg g' h
  · refine ⟨?_, h2.ge⟩
    rw [h1]
    push_cast
    linarith
  · exact ⟨h1, h2.le⟩

/-- Shift maps, seen through maps of clusters. -/
theorem comp (hU : IsShiftMap A a lab deg U) {F : (B →₀ R) →ₗ[R] (B' →₀ R)}
    {F' : (B' →₀ R) →ₗ[R] (B →₀ R)}
    (hF : IsClusterMap (fun m : G × ℕ => A m.1 + m.2) a lab deg lab' deg' 0 F)
    (hF' : IsClusterMap (fun m : G × ℕ => A m.1 + m.2) a lab' deg' lab deg 0 F') :
    IsShiftMap A a lab' deg' (F ∘ₗ U ∘ₗ F') := by
  intro g hg g' h
  by_contra h0
  refine h (apply_eq_zero_of_forall (F := F ∘ₗ U) fun g₁ h1 => by_contra fun h2 => h2 ?_)
  refine apply_eq_zero_of_forall (F := F) fun g₂ h3 => by_contra fun h4 => h0 ?_
  have h5 := hF' g hg g₁ h1
  have h5' : A (lab g₁).1 + (lab g₁).2 ≤ A (lab' g).1 + (lab' g).2 :=
    hF'.isFilteredMap g hg g₁ h1
  obtain ⟨h6, h6'⟩ := hU.lt_and_le (h5'.trans hg) h3
  have h7 := hF g₂ (h6.le.trans (h5'.trans hg)) g' h4
  have h7' : A (lab' g').1 + (lab' g').2 ≤ A (lab g₂).1 + (lab g₂).2 :=
    hF.isFilteredMap g₂ (h6.le.trans (h5'.trans hg)) g' h4
  obtain ⟨h5, h8⟩ | ⟨-, h8⟩ := h5 <;> obtain ⟨h7, h9⟩ | ⟨-, h9⟩ := h7
  · obtain ⟨h10, h11⟩ | ⟨-, h11⟩ := hU g₁ (h5'.trans hg) g₂ h3
    · exact .inl ⟨by rw [← h5, h10, h7], by omega⟩
    · exact .inr ⟨h7'.trans_lt (h6.trans_le h5'), by omega⟩
  all_goals exact .inr ⟨h7'.trans_lt (h6.trans_le h5'), by omega⟩

/-- Shift maps between two clusters. -/
theorem eq_of_functional_ne_zero (hU : IsShiftMap A a lab deg U) {δ : Module.End R (B →₀ R)}
    {l m : G × ℕ} {i i' p p' h h'} (hl : IsClusterContraction lab deg δ l i p' h)
    (hm : IsClusterContraction lab deg δ m i' p h') (hla : A l.1 + l.2 ≤ a) (h0 : p (U i) ≠ 0) :
    l = (m.1, m.2 + 1) := by
  by_contra hlm
  refine h0 (eqOn_supported (f := p ∘ₗ U) (g := 0) (fun g hg => ?_)
    fun g hg => hl.chain_apply (mem_support_iff.1 hg))
  obtain ⟨rfl, hg⟩ : lab g = l ∧ deg g = 0 := hg
  refine eqOn_supported (f := p) (g := 0) (fun g' hg' => by_contra fun h1 => ?_)
    fun g' hg' => hU g hla g' (mem_support_iff.1 hg')
  obtain ⟨rfl, h2⟩ := hm.functional_single h1
  obtain ⟨h3, -⟩ | ⟨-, h3⟩ := hg'
  · exact hlm h3
  · omega

end IsShiftMap

end MonopoleFloer

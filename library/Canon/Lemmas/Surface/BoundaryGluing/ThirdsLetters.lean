/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.Thirds
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The letters of the thirds of a band line

A closed curve on a disc with bands reads a word in the free group on the bands: an arc inside
the disc reads the trivial letter, an arc along a line `s = const` of a band from its bottom to
its top reads the generator of the band, and such an arc run backwards reads its inverse
(`Surface.IsBandLetter`).

For bands `b j` over a disc `D₀` whose sides are glued in thirds (`Surface.IsBandGluing`), the
disc with bands is the disc with its flaps `Surface.IsBandGluing.thirdsCore` with the bands
`Surface.IsBandGluing.cutBand`.  This file reads the letters of the three thirds of an arc
(`Surface.subdivideArc 3`) which lies in the disc `D₀`, or runs along a line `s = const` of an
old band `b j`, forwards or backwards.

## Main definitions

* `Surface.IsBandLetter C q c w`: the arc `c` reads the letter `w` on the disc `C` with the
  bands `q`.

## Main results

* `Surface.IsBandGluing.forall₂_isBandLetter_of_subset`: an arc of the disc reads `1, 1, 1`.
* `Surface.IsBandGluing.forall₂_isBandLetter_of_notMem`,
  `Surface.IsBandGluing.forall₂_isBandLetter_of_mem`: a line of a band which is not glued reads
  `1, j, 1`; a line of a glued band reads `j, 1, σ j`.
* `Surface.IsBandGluing.forall₂_isBandLetter_symm_of_notMem`,
  `Surface.IsBandGluing.forall₂_isBandLetter_symm_of_mem`: the same lines run backwards read
  `1, j⁻¹, 1` and `(σ j)⁻¹, 1, j⁻¹`.
-/

open Set Function

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The arc `c` **reads the letter** `w` on the set `C` with the bands `q i`: the arc lies in `C`
and `w = 1`, or the arc is a line `s = const` of a band `q i` run from the bottom `t = 0` to the
top `t = 1` and `w` is the generator `i`, or it is such a line run backwards and `w` is the
inverse of the generator. -/
def IsBandLetter {ι : Type*} (C : Set X) (q : ι → C(unitInterval × unitInterval, X))
    (c : C(unitInterval, X)) (w : FreeGroup ι) : Prop :=
  (range c ⊆ C ∧ w = 1) ∨ (∃ i u, (∀ t, c t = q i (u, t)) ∧ w = FreeGroup.of i) ∨
    ∃ i u, (∀ t, c t = q i (u, unitInterval.symm t)) ∧ w = (FreeGroup.of i)⁻¹

/-- Arcs that read letters one by one: every pair of an arc and its letter satisfies the
condition on the letters of a closed curve on a disc with bands. -/
theorem IsBandLetter.forall_mem_zip {ι : Type*} {C : Set X}
    {q : ι → C(unitInterval × unitInterval, X)} {l : List C(unitInterval, X)}
    {ws : List (FreeGroup ι)} (h : List.Forall₂ (IsBandLetter C q) l ws) :
    ∀ cw ∈ l.zip ws, (range cw.1 ⊆ C ∧ cw.2 = 1) ∨
      (∃ i u, (∀ t, cw.1 t = q i (u, t)) ∧ cw.2 = FreeGroup.of i) ∨
      ∃ i u, (∀ t, cw.1 t = q i (u, unitInterval.symm t)) ∧ cw.2 = (FreeGroup.of i)⁻¹ :=
  fun _ hcw => (List.forall₂_iff_zip.1 h).2 hcw

/-- The three thirds of an arc. -/
theorem subdivideArc_three (c : C(unitInterval, X)) :
    subdivideArc 3 c = [c.comp (subInterval 3 0 (by norm_num)),
      c.comp (subInterval 3 1 (by norm_num)), c.comp (subInterval 3 2 (by norm_num))] := by
  simp [subdivideArc, List.ofFn_succ]

/-- The reflection of the unit interval exchanges the first and the last third. -/
theorem symm_subInterval_three_zero (t : unitInterval) :
    unitInterval.symm (subInterval 3 0 (by norm_num) t) =
      subInterval 3 2 (by norm_num) (unitInterval.symm t) := by
  refine Subtype.ext ?_
  rw [unitInterval.coe_symm_eq, coe_subInterval_three_zero, coe_subInterval_three_two,
    unitInterval.coe_symm_eq]
  ring

/-- The reflection of the unit interval preserves the middle third. -/
theorem symm_subInterval_three_one (t : unitInterval) :
    unitInterval.symm (subInterval 3 1 (by norm_num) t) =
      subInterval 3 1 (by norm_num) (unitInterval.symm t) := by
  refine Subtype.ext ?_
  rw [unitInterval.coe_symm_eq, coe_subInterval_three_one, coe_subInterval_three_one,
    unitInterval.coe_symm_eq]
  ring

/-- The reflection of the unit interval exchanges the last and the first third. -/
theorem symm_subInterval_three_two (t : unitInterval) :
    unitInterval.symm (subInterval 3 2 (by norm_num) t) =
      subInterval 3 0 (by norm_num) (unitInterval.symm t) := by
  refine Subtype.ext ?_
  rw [unitInterval.coe_symm_eq, coe_subInterval_three_two, coe_subInterval_three_zero,
    unitInterval.coe_symm_eq]
  ring

namespace IsBandGluing

variable {J : Type*} {D₀ : Set X} {b : J → C(unitInterval × unitInterval, X)} {G : Set J}
  {σ : J → J}

/-- The thirds of an arc of the disc read trivial letters. -/
theorem forall₂_isBandLetter_of_subset (h : IsBandGluing D₀ b G σ) {c : C(unitInterval, X)}
    (hc : range c ⊆ D₀) :
    List.Forall₂ (IsBandLetter (thirdsCore D₀ b G) h.cutBand) (subdivideArc 3 c) [1, 1, 1] := by
  have key : ∀ e : C(unitInterval, unitInterval),
      IsBandLetter (thirdsCore D₀ b G) h.cutBand (c.comp e) 1 := fun e =>
    Or.inl ⟨by
      rintro _ ⟨t, rfl⟩
      exact subset_thirdsCore (hc ⟨e t, rfl⟩), rfl⟩
  rw [subdivideArc_three]
  exact .cons (key _) (.cons (key _) (.cons (key _) .nil))

/-- The thirds of a line of a band which is not glued, run forwards: the middle third crosses
the new band. -/
theorem forall₂_isBandLetter_of_notMem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∉ G)
    {c : C(unitInterval, X)} {s₀ : unitInterval} (hc : ∀ t, c t = b j (s₀, t)) :
    List.Forall₂ (IsBandLetter (thirdsCore D₀ b G) h.cutBand) (subdivideArc 3 c)
      [1, FreeGroup.of j, 1] := by
  rw [subdivideArc_three]
  refine .cons (Or.inl ⟨?_, rfl⟩) (.cons (Or.inr (Or.inl ⟨j, s₀, fun t => ?_, rfl⟩))
    (.cons (Or.inl ⟨?_, rfl⟩) .nil))
  · rintro _ ⟨t, rfl⟩
    rw [ContinuousMap.comp_apply, hc]
    exact (h.thirds_of_notMem hj s₀ t).1
  · rw [ContinuousMap.comp_apply, hc]
    exact (h.thirds_of_notMem hj s₀ t).2.1
  · rintro _ ⟨t, rfl⟩
    rw [ContinuousMap.comp_apply, hc]
    exact (h.thirds_of_notMem hj s₀ t).2.2

/-- The thirds of a line of a glued band, run forwards: the first third crosses the new band of
the band and the last third the new band of its partner. -/
theorem forall₂_isBandLetter_of_mem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G)
    {c : C(unitInterval, X)} {s₀ : unitInterval} (hc : ∀ t, c t = b j (s₀, t)) :
    List.Forall₂ (IsBandLetter (thirdsCore D₀ b G) h.cutBand) (subdivideArc 3 c)
      [FreeGroup.of j, 1, FreeGroup.of (σ j)] := by
  rw [subdivideArc_three]
  refine .cons (Or.inr (Or.inl ⟨j, halfPlus s₀, fun t => ?_, rfl⟩)) (.cons (Or.inl ⟨?_, rfl⟩)
    (.cons (Or.inr (Or.inl ⟨σ j, halfMinus s₀, fun t => ?_, rfl⟩)) .nil))
  · rw [ContinuousMap.comp_apply, hc]
    exact (h.thirds_of_mem hj s₀ t).1
  · rintro _ ⟨t, rfl⟩
    rw [ContinuousMap.comp_apply, hc]
    exact (h.thirds_of_mem hj s₀ t).2.1
  · rw [ContinuousMap.comp_apply, hc]
    exact (h.thirds_of_mem hj s₀ t).2.2

/-- The thirds of a line of a band which is not glued, run backwards: the middle third crosses
the new band backwards. -/
theorem forall₂_isBandLetter_symm_of_notMem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∉ G)
    {c : C(unitInterval, X)} {s₀ : unitInterval}
    (hc : ∀ t, c t = b j (s₀, unitInterval.symm t)) :
    List.Forall₂ (IsBandLetter (thirdsCore D₀ b G) h.cutBand) (subdivideArc 3 c)
      [1, (FreeGroup.of j)⁻¹, 1] := by
  rw [subdivideArc_three]
  refine .cons (Or.inl ⟨?_, rfl⟩) (.cons (Or.inr (Or.inr ⟨j, s₀, fun t => ?_, rfl⟩))
    (.cons (Or.inl ⟨?_, rfl⟩) .nil))
  · rintro _ ⟨t, rfl⟩
    rw [ContinuousMap.comp_apply, hc, symm_subInterval_three_zero]
    exact (h.thirds_of_notMem hj s₀ _).2.2
  · rw [ContinuousMap.comp_apply, hc, symm_subInterval_three_one]
    exact (h.thirds_of_notMem hj s₀ _).2.1
  · rintro _ ⟨t, rfl⟩
    rw [ContinuousMap.comp_apply, hc, symm_subInterval_three_two]
    exact (h.thirds_of_notMem hj s₀ _).1

/-- The thirds of a line of a glued band, run backwards: the first third crosses the new band
of the partner backwards and the last third the new band of the band backwards. -/
theorem forall₂_isBandLetter_symm_of_mem (h : IsBandGluing D₀ b G σ) {j : J} (hj : j ∈ G)
    {c : C(unitInterval, X)} {s₀ : unitInterval}
    (hc : ∀ t, c t = b j (s₀, unitInterval.symm t)) :
    List.Forall₂ (IsBandLetter (thirdsCore D₀ b G) h.cutBand) (subdivideArc 3 c)
      [(FreeGroup.of (σ j))⁻¹, 1, (FreeGroup.of j)⁻¹] := by
  rw [subdivideArc_three]
  refine .cons (Or.inr (Or.inr ⟨σ j, halfMinus s₀, fun t => ?_, rfl⟩)) (.cons (Or.inl ⟨?_, rfl⟩)
    (.cons (Or.inr (Or.inr ⟨j, halfPlus s₀, fun t => ?_, rfl⟩)) .nil))
  · rw [ContinuousMap.comp_apply, hc, symm_subInterval_three_zero]
    exact (h.thirds_of_mem hj s₀ _).2.2
  · rintro _ ⟨t, rfl⟩
    rw [ContinuousMap.comp_apply, hc, symm_subInterval_three_one]
    exact (h.thirds_of_mem hj s₀ _).2.1
  · rw [ContinuousMap.comp_apply, hc, symm_subInterval_three_two]
    exact (h.thirds_of_mem hj s₀ _).1

end IsBandGluing

end Surface

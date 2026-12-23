/-
Loose ends of the pattern read at the corners of the cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# The pattern at a vertex

With steady bridges, marks on seams and no lake beside a cap in a cell, a marked edge ends at a
corner of three lakes or at one of two corners with one glued region each. So the pattern has no
loose end when no corner of three lakes has exactly one marked edge and two such partner corners
have their seams marked together.

## Main results

* `PatternedComplex.HasSeparateCaps.kind_flip_ne_cap`.
* `PatternedComplex.HasSteadyBridges.hasClosedMarks_iff`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {d x : Fin C.size}

/-- Inside a cell no lake meets a cap when caps are separate. -/
theorem HasSeparateCaps.kind_flip_ne_cap (h : C.HasSeparateCaps) (hd : C.kind d = .lake) :
    C.kind (C.flip d) ≠ .cap := fun hf => by
  have := h d hd
  rw [boundaryMate_eq_flip (by simp [hd]) (by simp [hf]), hf] at this
  cases this

/-- Between two lakes of a cell the turn is the rotation. -/
theorem turn_eq_rot (hd : C.kind d = .lake) (hf : C.kind (C.flip d) = .lake) :
    C.turn d = C.rot d := by
  rw [turn_apply, boundaryMate_eq_flip (by simp [hd]) (by simp [hf]), next_flip]

/-- Past the corner at a glued dart the turn goes on to the partner corner. -/
theorem HasSteadyBridges.turn_rot_rot (hs : C.HasSteadyBridges) (hx : C.kind x = .glued)
    (h₂ : C.kind (C.rot (C.rot x)) = .lake) :
    C.turn (C.rot (C.rot x)) = C.rot (C.next (C.glue x)) := by
  have hy : C.kind (C.flip (C.rot (C.rot x))) = .glued := by rw [kind_flip_rot_rot, hx]
  rw [turn_apply, hs.boundaryMate_eq_flip_glue_flip (by simp [h₂]) hy, next_flip]
  have h := C.next_glue_next _ hy
  rw [C.flip_flip, C.rot_rot_rot] at h
  exact congrArg C.rot h.symm

/-- The partner of a corner between a glued region and two lakes is one, too. -/
theorem HasSteadyBridges.kinds_next_glue (hs : C.HasSteadyBridges) (hx : C.kind x = .glued)
    (h₁ : C.kind (C.flip x) = .lake) (h₂ : C.kind (C.rot (C.rot x)) = .lake) :
    C.kind (C.flip (C.next (C.glue x))) = .lake ∧
      C.kind (C.rot (C.rot (C.next (C.glue x)))) = .lake := by
  constructor
  · rw [← hs _ (kind_next_glue hx), flip_glue_next_glue hx, rot_inv_apply, h₂]
  · rw [next_apply, C.rot_rot_rot, hs x hx, h₁]

/-- **No loose end, read at the corners.** -/
theorem HasSteadyBridges.hasClosedMarks_iff (hs : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hlc : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap) :
    C.HasClosedMarks ↔
      (∀ d, C.mark d = true → C.kind (C.rot (C.rot d)) = .lake →
        C.mark (C.rot d) = true ∨ C.mark (C.rot (C.rot d)) = true) ∧
      ∀ x, C.kind x = .glued → C.kind (C.flip x) = .lake → C.kind (C.rot (C.rot x)) = .lake →
        C.mark (C.rot x) = true → C.mark (C.rot (C.next (C.glue x))) = true := by
  constructor
  · intro hC
    have horbit : ∀ (S : List (Fin C.size)), (∀ y ∈ S, C.turn y ∈ S) → ∀ d ∈ S, ∀ e,
        C.turn.SameCycle d e → e ∈ S := by
      intro S hS d hd e he
      obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
      clear he
      induction n with
      | zero => simpa using hd
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact hS _ ih
    constructor
    · intro d hd h₂
      obtain ⟨hk, hf⟩ := hm d hd
      have h₁ : C.kind (C.rot d) = .lake := (kind_rot d).trans hf
      obtain ⟨e, hed, ⟨hem, -⟩, he⟩ := hC d ⟨hd, hk⟩
      have hmem := horbit [d, C.rot d, C.rot (C.rot d)] ?_ d (by simp) e he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        exacts [absurd rfl hed, Or.inl hem, Or.inr hem]
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simp [turn_eq_rot hk hf]
        · simp [turn_eq_rot h₁ (by rw [← kind_rot, h₂])]
        · simp [turn_eq_rot h₂ (by rw [kind_flip_rot_rot, hk]), C.rot_rot_rot]
    · intro x hx h₁ h₂ hd
      obtain ⟨hk', hf'⟩ := hs.kinds_next_glue hx h₁ h₂
      set x' := C.next (C.glue x) with hx'
      have hkx : C.kind (C.rot x) = .lake := (kind_rot x).trans h₁
      have hkx' : C.kind (C.rot x') = .lake := (kind_rot x').trans hk'
      obtain ⟨e, hed, ⟨hem, -⟩, he⟩ := hC (C.rot x) ⟨hd, hkx⟩
      have hmem := horbit [C.rot x, C.rot (C.rot x), C.rot x', C.rot (C.rot x')] ?_
        (C.rot x) (by simp) e he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd rfl hed
        · have := (hm _ hem).2
          rw [kind_flip_rot_rot, hx] at this
          cases this
        · exact hem
        · have := (hm _ hem).2
          rw [kind_flip_rot_rot, hx', kind_next_glue hx] at this
          cases this
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · simp [turn_eq_rot hkx (by rw [← kind_rot, h₂])]
        · simp [hs.turn_rot_rot hx h₂, hx']
        · simp [turn_eq_rot hkx' (by rw [← kind_rot, hf'])]
        · simp [hs.turn_rot_rot (kind_next_glue hx) hf', hx', next_glue_next_glue hx,
            -next_apply]
  · rintro ⟨hthree, htwo⟩ d ⟨hd, hk⟩
    have hf := (hm d hd).2
    have h₁ : C.kind (C.rot d) = .lake := (kind_rot d).trans hf
    have hcyc : C.turn.SameCycle d (C.rot d) := ⟨1, by simp [turn_eq_rot hk hf]⟩
    cases h₂ : C.kind (C.rot (C.rot d)) with
    | lake =>
      rcases hthree d hd h₂ with h | h
      · exact ⟨_, C.rot_ne d, ⟨h, h₁⟩, hcyc⟩
      · refine ⟨_, fun e => ?_, ⟨h, h₂⟩, ?_⟩
        · have h' := congrArg C.rot e
          rw [C.rot_rot_rot] at h'
          exact C.rot_ne d h'.symm
        · rw [← turn_eq_rot h₁ (by rw [← kind_rot, h₂])]
          exact hcyc.apply_right
    | cap => exact absurd (by rw [← kind_rot, h₂]) (hlc _ h₁)
    | glued =>
      set x := C.rot (C.rot d) with hx
      have hrx : C.rot x = d := C.rot_rot_rot d
      have hxf : C.kind (C.flip x) = .lake := by rw [← kind_rot, hrx, hk]
      have hxx : C.kind (C.rot (C.rot x)) = .lake := by rw [hrx, h₁]
      have h := htwo x h₂ hxf hxx (by rw [hrx, hd])
      refine ⟨_, fun e => ?_, ⟨h, (hm _ h).1⟩, ?_⟩
      · exact next_glue_ne h₂ (C.rot.injective (e.trans hrx.symm))
      · rw [← hs.turn_rot_rot h₂ hxx, hrx]
        exact hcyc.apply_right

end NormalSurfaces.Knottedness.PatternedComplex

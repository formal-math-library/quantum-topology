/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Flags

/-!
# The sign of a crossing along its curve

At a crossing one passes from the coloured to the uncoloured point either with or against the
numbering of the rim of its face.  Corrected by the parity of the face this gives a sign that
changes at every step along a curve on the boundary of a tetrahedron
(`NormalSurfaces.State.Crossing.sign_endFlip`, `sign_sideFlip`): the two sides of a curve are
told apart.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State.Crossing

variable {Q : State g N}

/-- The uncoloured point comes next to the coloured one round the rim. -/
def IsForward (φ : Q.Crossing) : Prop :=
  φ.far.key φ.face = φ.near.key φ.face + 1 ∨
    φ.far.key φ.face = 0 ∧ φ.near.key φ.face + 1 = 3 * (N + 1)

/-- A crossing that is not forward goes one place back. -/
theorem backward_of_not_isForward {φ : Q.Crossing} (h : ¬ φ.IsForward) :
    φ.near.key φ.face = φ.far.key φ.face + 1 ∨
      φ.near.key φ.face = 0 ∧ φ.far.key φ.face + 1 = 3 * (N + 1) := by
  have := Point.key_of_adj φ.onFace_near φ.onFace_far φ.adj
  unfold IsForward at h
  omega

/-- The two ends of an arc are passed in opposite directions. -/
theorem isForward_endFlip_iff (φ : Q.Crossing) : φ.endFlip.IsForward ↔ ¬ φ.IsForward := by
  obtain ⟨hne, ht, hf, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  have hs := hdual.2.2.2.2 _ _ hrel
  have h1 := Point.key_lt φ.onFace_near
  have h2 := Point.key_lt φ.onFace_far
  have hn := (Q.rel_mem' hrel).2.1
  have hr : φ.endFlip.far.OnFace φ.face := hdual.2.1
  have h3 := Point.key_lt hn
  have h4 := Point.key_lt hr
  have hdiff : ¬ (φ.endFlip.near.key φ.face = φ.near.key φ.face ∧
      φ.endFlip.far.key φ.face = φ.far.key φ.face) := fun e =>
    hne (Crossing.ext ht hf (Point.key_injective hn φ.onFace_near e.1)
      (Point.key_injective hr φ.onFace_far e.2))
  have n1 := Q.key_ne (f := (φ.tetrahedron, φ.face)) φ.onFace_near φ.onFace_far φ.near_mem
    φ.far_notMem
  have n2 := Q.key_ne (f := (φ.tetrahedron, φ.face)) φ.onFace_near hr φ.near_mem hdual.2.2.2.1
  have n3 := Q.key_ne (f := (φ.tetrahedron, φ.face)) hn φ.onFace_far (Q.rel_mem' hrel).2.2.2
    φ.far_notMem
  have n4 := Q.key_ne (f := (φ.tetrahedron, φ.face)) hn hr (Q.rel_mem' hrel).2.2.2
    hdual.2.2.2.1
  constructor
  · intro h h'
    unfold IsForward at h h'
    rw [hf] at h
    unfold SameSide at hs
    dsimp only at *
    omega
  · intro h
    by_contra h'
    have := backward_of_not_isForward h
    have h'' := backward_of_not_isForward h'
    rw [hf] at h''
    unfold SameSide at hs
    dsimp only at *
    omega

/-- The direction of a crossing is given by the corners of its edge. -/
theorem isForward_iff (φ : Q.Crossing) {x y : Fin 4} (hxy : x ≠ y)
    (h0 : ∀ c, c ≠ x → c ≠ y → φ.near.1 c = 0 ∧ φ.far.1 c = 0) (hx : φ.far.1 x + 1 = φ.near.1 x)
    (hy : φ.near.1 y + 1 = φ.far.1 y) :
    φ.IsForward ↔ ∃ i, φ.face.succAbove i = x ∧ φ.face.succAbove (i + 1) = y := by
  obtain ⟨p1, p2⟩ := φ.onFace_near.weights
  obtain ⟨q1, q2⟩ := φ.onFace_far.weights
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := x) (y := φ.face)
    (fun e => by rw [e, φ.onFace_near] at hx; omega)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := y) (y := φ.face)
    (fun e => by rw [e, φ.onFace_far] at hy; omega)
  have hij : i ≠ j := fun e => hxy (congrArg _ e)
  have h0' : ∀ k, k ≠ i → k ≠ j →
      φ.near.1 (φ.face.succAbove k) = 0 ∧ φ.far.1 (φ.face.succAbove k) = 0 := fun k hi hj =>
    h0 _ (Fin.succAbove_right_injective.ne hi) (Fin.succAbove_right_injective.ne hj)
  have k0 := h0' 0
  have k1 := h0' 1
  have k2 := h0' 2
  have hij' : (∃ k, φ.face.succAbove k = φ.face.succAbove i ∧
      φ.face.succAbove (k + 1) = φ.face.succAbove j) ↔ i + 1 = j := by
    simp only [Fin.succAbove_right_inj, exists_eq_left]
  rw [hij']
  simp only [IsForward, Point.key, Point.rimNumber]
  fin_cases i <;> fin_cases j <;> simp at hij k0 k1 k2 hx hy ⊢ <;> split_ifs <;> omega

/-- Along one edge the two faces turn in opposite directions, up to the parity of the faces. -/
theorem xor_parity_eq_not {a c x y : Fin 4} (hca : c ≠ a) (hxy : x ≠ y) (hax : a ≠ x)
    (hay : a ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) :
    xor (decide (∃ i, c.succAbove i = x ∧ c.succAbove (i + 1) = y)) (decide (c.val % 2 = 1)) =
      !xor (decide (∃ i, a.succAbove i = x ∧ a.succAbove (i + 1) = y))
        (decide (a.val % 2 = 1)) := by
  revert hca hxy hax hay hcx hcy
  fin_cases a <;> fin_cases c <;> fin_cases x <;> fin_cases y <;> decide

open Classical in
/-- The sign of a crossing: its direction, corrected by the parity of the face. -/
noncomputable def sign (φ : Q.Crossing) : Bool :=
  xor (decide φ.IsForward) (decide (φ.face.val % 2 = 1))

/-- The sign changes from one end of an arc to the other. -/
theorem sign_endFlip (φ : Q.Crossing) : φ.endFlip.sign = !φ.sign := by
  classical
  have h := isForward_endFlip_iff φ
  have hf : φ.endFlip.face = φ.face := φ.isOtherEnd_endFlip.2.2.1
  unfold sign
  rw [hf]
  by_cases h' : φ.IsForward
  · simp [h', show ¬ φ.endFlip.IsForward from fun e => h.1 e h']
  · simp [h', h.2 h']

/-- The sign changes from one face to the other at an edge. -/
theorem sign_sideFlip (φ : Q.Crossing) : φ.sideFlip.sign = !φ.sign := by
  classical
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := φ.adj
  have h1 := φ.isForward_iff hxy h0 hx hy
  have h2 := φ.sideFlip.isForward_iff hxy h0 hx hy
  have hon : ∀ χ : Q.Crossing, χ.near = φ.near → χ.far = φ.far → χ.face ≠ x ∧ χ.face ≠ y := by
    intro χ hn hf
    constructor <;> intro e
    · have : φ.near.1 x = 0 := hn ▸ e ▸ χ.onFace_near
      omega
    · have : φ.far.1 y = 0 := hf ▸ e ▸ χ.onFace_far
      omega
  unfold sign
  rw [show decide φ.sideFlip.IsForward = decide (∃ i, φ.sideFlip.face.succAbove i = x ∧
      φ.sideFlip.face.succAbove (i + 1) = y) from decide_eq_decide.2 h2,
    show decide φ.IsForward = decide (∃ i, φ.face.succAbove i = x ∧
      φ.face.succAbove (i + 1) = y) from decide_eq_decide.2 h1]
  convert xor_parity_eq_not φ.sideFlip_face_ne hxy (hon φ rfl rfl).1 (hon φ rfl rfl).2
    (hon φ.sideFlip rfl rfl).1 (hon φ.sideFlip rfl rfl).2

end State.Crossing

end NormalSurfaces

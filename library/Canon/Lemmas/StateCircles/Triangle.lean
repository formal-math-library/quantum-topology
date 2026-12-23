import Canon.Lemmas.StateCircles.Block
import Canon.Lemmas.Diagram.CircleCount
import Mathlib.Data.Fin.VecNotation

/-!
# The circles of the local states at a triangle

Three crossings of a diagram whose strands bound a triangular face form a block with twelve darts:
six of them are joined in pairs by the three sides of the triangle, the other six are the boundary
darts through which the three strands leave the block.  Each crossing is smoothed in one of two
ways: the smoothing either joins the two darts on the sides of the triangle, cutting the corner
off, or it does not.

This file computes, for the eight local states, how the closed curves of the block join the six
boundary darts and whether the block contains a closed curve of its own, both for the triangle
(`triEdge`, `triBoundary`) and for the triangle obtained by pushing one strand across the
opposite crossing (`triEdgeFlip`, `triBoundaryFlip`).  The block is the explicit set
`Fin 3 × ZMod 4`, so these are finite checks.  Combined with
`StateCircles.numCircles_block` this gives the number of circles of any diagram containing such a
block, `StateCircles.numCircles_triangle` and `StateCircles.numCircles_triangleFlip`, in terms of
five numbers that only depend on the rest of the diagram.
-/

namespace StateCircles

open Equiv

/-- The pairing of the four darts of a crossing that joins `0` with `3` and `1` with `2`. -/
def pairCut : Perm (ZMod 4) := ⟨fun i => 3 - i, fun i => 3 - i, by decide, by decide⟩

/-- The pairing of the four darts of a crossing that joins `0` with `1` and `2` with `3`. -/
def pairPass : Perm (ZMod 4) := ⟨fun i => 1 - i, fun i => 1 - i, by decide, by decide⟩

/-- The smoothing of a corner of the standard triangle, whose sides leave the crossing through the
darts `0` and `3`: it joins these two darts if `cut` is true. -/
def cornerPairing (cut : Bool) : Perm (ZMod 4) := if cut then pairCut else pairPass

/-- The smoothing of the three corners of the standard triangle. -/
def trianglePairing (tx ty tz : Bool) : Perm (Fin 3 × ZMod 4) :=
  Equiv.prodCongrRight ![cornerPairing tx, cornerPairing ty, cornerPairing tz]

/-- The three sides of the standard triangle: the dart `0` of each crossing is joined to the dart
`3` of the next one. -/
def triEdge : Perm (Fin 3 × ZMod 4) :=
  swap ((0 : Fin 3), (0 : ZMod 4)) (1, 3) * swap ((1 : Fin 3), (0 : ZMod 4)) (2, 3) *
    swap ((2 : Fin 3), (0 : ZMod 4)) (0, 3)

/-- The six boundary darts of the standard triangle. -/
def triBoundary : Fin 6 → Fin 3 × ZMod 4 :=
  ![(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]

/-- The three sides of the triangle after one strand has been pushed across the opposite crossing:
now the dart `2` of each crossing is joined to the dart `1` of the next one. -/
def triEdgeFlip : Perm (Fin 3 × ZMod 4) :=
  swap ((0 : Fin 3), (2 : ZMod 4)) (1, 1) * swap ((1 : Fin 3), (2 : ZMod 4)) (2, 1) *
    swap ((2 : Fin 3), (2 : ZMod 4)) (0, 1)

/-- The six boundary darts after the move, in the order of the strand ends they continue. -/
def triBoundaryFlip : Fin 6 → Fin 3 × ZMod 4 :=
  ![(2, 0), (1, 3), (0, 0), (2, 3), (1, 0), (0, 3)]

/-- The involution of the twelve darts that exchanges, along each of the three strands, its
passage through one crossing with its passage through the other. -/
def triSwap : Perm (Fin 3 × ZMod 4) :=
  swap ((0 : Fin 3), (0 : ZMod 4)) (1, 1) * swap ((0 : Fin 3), (2 : ZMod 4)) (1, 3) *
    swap ((1 : Fin 3), (0 : ZMod 4)) (2, 1) * swap ((1 : Fin 3), (2 : ZMod 4)) (2, 3) *
    swap ((2 : Fin 3), (0 : ZMod 4)) (0, 1) * swap ((2 : Fin 3), (2 : ZMod 4)) (0, 3)

/-- Each corner joins its two boundary darts. -/
def matchC : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

/-- Each strand runs straight through. -/
def matchS : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]

/-- The first corner joins its two boundary darts, the other four are joined across. -/
def matchX : Fin 6 → Fin 6 := ![1, 0, 5, 4, 3, 2]

/-- The second corner joins its two boundary darts, the other four are joined across. -/
def matchY : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]

/-- The third corner joins its two boundary darts, the other four are joined across. -/
def matchZ : Fin 6 → Fin 6 := ![3, 2, 1, 0, 5, 4]

/-- The relation on six boundary points given by a pairing `μ`. -/
def matchRel (μ : Fin 6 → Fin 6) : Fin 6 → Fin 6 → Prop := fun b b' => b' = b ∨ b' = μ b

/-- The pairing of the boundary darts of the triangle in the local state with the given cut
corners. -/
def triMatch : Bool → Bool → Bool → Fin 6 → Fin 6
  | true, true, true => matchC
  | true, true, false => matchC
  | true, false, true => matchC
  | false, true, true => matchC
  | true, false, false => matchX
  | false, true, false => matchY
  | false, false, true => matchZ
  | false, false, false => matchS

/-- The pairing of the boundary darts after the move. -/
def triMatchFlip : Bool → Bool → Bool → Fin 6 → Fin 6
  | true, true, true => matchS
  | true, true, false => matchS
  | true, false, true => matchS
  | false, true, true => matchS
  | true, false, false => matchX
  | false, true, false => matchY
  | false, false, true => matchZ
  | false, false, false => matchC

/-- The curve through each of the twelve darts of the triangle in the local state with the given
cut corners: darts on the same curve have the same number. -/
def triCurve : Bool → Bool → Bool → Fin 3 → Fin 4 → ℕ
  | true, true, true => ![![4, 1, 1, 4], ![4, 2, 2, 4], ![4, 3, 3, 4]]
  | true, true, false => ![![3, 1, 1, 3], ![3, 2, 2, 3], ![3, 3, 3, 3]]
  | true, false, true => ![![2, 1, 1, 2], ![2, 2, 2, 2], ![2, 3, 3, 2]]
  | false, true, true => ![![1, 1, 1, 1], ![1, 2, 2, 1], ![1, 3, 3, 1]]
  | true, false, false => ![![2, 1, 1, 2], ![3, 3, 2, 2], ![2, 2, 3, 3]]
  | false, true, false => ![![1, 1, 3, 3], ![1, 2, 2, 1], ![3, 3, 1, 1]]
  | false, false, true => ![![1, 1, 2, 2], ![2, 2, 1, 1], ![2, 3, 3, 2]]
  | false, false, false => ![![1, 1, 2, 2], ![3, 3, 1, 1], ![2, 2, 3, 3]]

/-- The curve through each of the twelve darts after the move. -/
def triCurveFlip : Bool → Bool → Bool → Fin 3 → Fin 4 → ℕ
  | true, true, true => ![![1, 4, 4, 1], ![2, 4, 4, 2], ![3, 4, 4, 3]]
  | true, true, false => ![![1, 2, 2, 1], ![3, 2, 2, 3], ![2, 2, 2, 2]]
  | true, false, true => ![![1, 2, 2, 1], ![2, 2, 2, 2], ![3, 2, 2, 3]]
  | false, true, true => ![![1, 1, 1, 1], ![2, 1, 1, 2], ![3, 1, 1, 3]]
  | true, false, false => ![![1, 2, 2, 1], ![2, 2, 3, 3], ![3, 3, 2, 2]]
  | false, true, false => ![![1, 1, 2, 2], ![3, 2, 2, 3], ![2, 2, 1, 1]]
  | false, false, true => ![![1, 1, 2, 2], ![2, 2, 1, 1], ![3, 1, 1, 3]]
  | false, false, false => ![![1, 1, 2, 2], ![2, 2, 3, 3], ![3, 3, 1, 1]]

/-- The number of closed curves inside the triangle: one if all three corners are cut off. -/
def triClosed (tx ty tz : Bool) : ℕ := if tx && ty && tz then 1 else 0

theorem triEdge_invol : ∀ z, triEdge (triEdge z) = z := by decide

theorem triEdgeFlip_invol : ∀ z, triEdgeFlip (triEdgeFlip z) = z := by decide

theorem triSwap_invol : ∀ z, triSwap (triSwap z) = z := by decide

theorem trianglePairing_invol : ∀ tx ty tz z, trianglePairing tx ty tz (trianglePairing tx ty tz z) = z := by
  decide

theorem triEdge_fixed : ∀ z, triEdge z = z → ∃ b, triBoundary b = z := by decide

theorem triEdgeFlip_fixed : ∀ z, triEdgeFlip z = z → ∃ b, triBoundaryFlip b = z := by decide

/-- The move carries the sides of the triangle to the sides of the new triangle. -/
theorem triSwap_triEdge : ∀ z, triEdge z ≠ z → triSwap (triEdge z) = triEdgeFlip (triSwap z) := by
  decide

/-- The move carries the boundary darts to the boundary darts. -/
theorem triSwap_triBoundary : ∀ b, triSwap (triBoundary b) = triBoundaryFlip b := by decide

/-- The decidable form of the closed curves of two involutions, through the cycles of their
product. -/
theorem circleSetoid_iff_dec (ε τb : Perm (Fin 3 × ZMod 4)) (hε : ∀ z, ε (ε z) = z)
    (hτ : ∀ z, τb (τb z) = z) (a b : Fin 3 × ZMod 4) :
    circleSetoid ε τb a b ↔ (τb * ε).SameCycle a b ∨ (τb * ε).SameCycle (ε a) b :=
  circleSetoid_iff_sameCycle hε hτ a b

/-- A permutation `f` of the twelve darts joins the boundary darts `bd` as the pairing `μ` says if
it leads each of them to its partner and some numbering `c` of the darts, constant along `f`,
tells the pairs apart. -/
theorem sameCycle_iff_matchRel {f : Perm (Fin 3 × ZMod 4)} {bd : Fin 6 → Fin 3 × ZMod 4}
    {μ : Fin 6 → Fin 6} (c : Fin 3 → ZMod 4 → ℕ)
    (h : (∀ z, c (f z).1 (f z).2 = c z.1 z.2) ∧ (∀ b, ∃ n < 5, f^[n] (bd b) = bd (μ b)) ∧
      ∀ b b', c (bd b).1 (bd b).2 = c (bd b').1 (bd b').2 → b' = b ∨ b' = μ b) (b b' : Fin 6) :
    f.SameCycle (bd b) (bd b') ↔ matchRel μ b b' := by
  constructor
  · intro hf
    obtain ⟨n, -, hn⟩ := hf.exists_pow_eq'
    refine h.2.2 b b' ?_
    rw [← hn, ← Perm.iterate_eq_pow]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h.1, ih]
  · rintro (rfl | rfl)
    · rfl
    · obtain ⟨n, -, hn⟩ := h.2.1 b
      exact ⟨n, by rw [← hn, Perm.iterate_eq_pow, zpow_natCast]⟩

set_option maxRecDepth 100000 in
theorem tri_boundary_dec : ∀ tx ty tz : Bool, ∀ b b' : Fin 6,
    ((trianglePairing tx ty tz * triEdge).SameCycle (triBoundary b) (triBoundary b') ∨
      (trianglePairing tx ty tz * triEdge).SameCycle (triEdge (triBoundary b)) (triBoundary b')) ↔
      matchRel (triMatch tx ty tz) b b' := by
  have h : ∀ b, triEdge (triBoundary b) = triBoundary b := by decide
  intro tx ty tz b b'
  rw [h, or_self]
  refine sameCycle_iff_matchRel (triCurve tx ty tz) ?_ b b'
  revert tx ty tz
  decide +kernel

set_option maxRecDepth 100000 in
theorem triFlip_boundary_dec : ∀ tx ty tz : Bool, ∀ b b' : Fin 6,
    ((trianglePairing tx ty tz * triEdgeFlip).SameCycle (triBoundaryFlip b) (triBoundaryFlip b') ∨
      (trianglePairing tx ty tz * triEdgeFlip).SameCycle (triEdgeFlip (triBoundaryFlip b))
        (triBoundaryFlip b')) ↔
      matchRel (triMatchFlip tx ty tz) b b' := by
  have h : ∀ b, triEdgeFlip (triBoundaryFlip b) = triBoundaryFlip b := by decide
  intro tx ty tz b b'
  rw [h, or_self]
  refine sameCycle_iff_matchRel (triCurveFlip tx ty tz) ?_ b b'
  revert tx ty tz
  decide +kernel

set_option maxRecDepth 100000 in
theorem tri_open_dec : ∀ tx ty tz : Bool, (tx && ty && tz) = false → ∀ z : Fin 3 × ZMod 4,
    ∃ b, (trianglePairing tx ty tz * triEdge).SameCycle (triBoundary b) z ∨
      (trianglePairing tx ty tz * triEdge).SameCycle (triEdge (triBoundary b)) z := by
  have h : ∀ tx ty tz : Bool, (tx && ty && tz) = false → ∀ z : Fin 3 × ZMod 4, ∃ n < 5,
      triEdge ((trianglePairing tx ty tz * triEdge)^[n] z) =
        (trianglePairing tx ty tz * triEdge)^[n] z := by
    decide +kernel
  intro tx ty tz ht z
  obtain ⟨n, -, hn⟩ := h tx ty tz ht z
  obtain ⟨b, hb⟩ := triEdge_fixed _ hn
  exact ⟨b, Or.inl (by rw [hb, Perm.iterate_eq_pow, Perm.sameCycle_pow_left])⟩

set_option maxRecDepth 100000 in
theorem triFlip_open_dec : ∀ tx ty tz : Bool, (tx && ty && tz) = false → ∀ z : Fin 3 × ZMod 4,
    ∃ b, (trianglePairing tx ty tz * triEdgeFlip).SameCycle (triBoundaryFlip b) z ∨
      (trianglePairing tx ty tz * triEdgeFlip).SameCycle (triEdgeFlip (triBoundaryFlip b)) z := by
  have h : ∀ tx ty tz : Bool, (tx && ty && tz) = false → ∀ z : Fin 3 × ZMod 4, ∃ n < 5,
      triEdgeFlip ((trianglePairing tx ty tz * triEdgeFlip)^[n] z) =
        (trianglePairing tx ty tz * triEdgeFlip)^[n] z := by
    decide +kernel
  intro tx ty tz ht z
  obtain ⟨n, -, hn⟩ := h tx ty tz ht z
  obtain ⟨b, hb⟩ := triEdgeFlip_fixed _ hn
  exact ⟨b, Or.inl (by rw [hb, Perm.iterate_eq_pow, Perm.sameCycle_pow_left])⟩

set_option maxRecDepth 100000 in
theorem tri_closed_dec :
    (∀ b, ¬((trianglePairing true true true * triEdge).SameCycle (triBoundary b) (0, 0) ∨
      (trianglePairing true true true * triEdge).SameCycle (triEdge (triBoundary b)) (0, 0))) ∧
    ∀ z : Fin 3 × ZMod 4,
      ((trianglePairing true true true * triEdge).SameCycle (0, 0) z ∨
        (trianglePairing true true true * triEdge).SameCycle (triEdge (0, 0)) z) ∨
      ∃ b, (trianglePairing true true true * triEdge).SameCycle (triBoundary b) z ∨
        (trianglePairing true true true * triEdge).SameCycle (triEdge (triBoundary b)) z := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem triFlip_closed_dec :
    (∀ b, ¬((trianglePairing true true true * triEdgeFlip).SameCycle (triBoundaryFlip b) (0, 1) ∨
      (trianglePairing true true true * triEdgeFlip).SameCycle (triEdgeFlip (triBoundaryFlip b))
        (0, 1))) ∧
    ∀ z : Fin 3 × ZMod 4,
      ((trianglePairing true true true * triEdgeFlip).SameCycle (0, 1) z ∨
        (trianglePairing true true true * triEdgeFlip).SameCycle (triEdgeFlip (0, 1)) z) ∨
      ∃ b, (trianglePairing true true true * triEdgeFlip).SameCycle (triBoundaryFlip b) z ∨
        (trianglePairing true true true * triEdgeFlip).SameCycle (triEdgeFlip (triBoundaryFlip b))
          z := by
  decide +kernel

/-- The closed curves of the triangle join its boundary darts as `triMatch` says. -/
theorem tri_boundary (tx ty tz : Bool) (b b' : Fin 6) :
    circleSetoid triEdge (trianglePairing tx ty tz) (triBoundary b) (triBoundary b') ↔
      matchRel (triMatch tx ty tz) b b' :=
  (circleSetoid_iff_dec _ _ triEdge_invol (trianglePairing_invol tx ty tz) _ _).trans
    (tri_boundary_dec tx ty tz b b')

/-- The closed curves of the triangle after the move join its boundary darts as `triMatchFlip`
says. -/
theorem triFlip_boundary (tx ty tz : Bool) (b b' : Fin 6) :
    circleSetoid triEdgeFlip (trianglePairing tx ty tz) (triBoundaryFlip b) (triBoundaryFlip b') ↔
      matchRel (triMatchFlip tx ty tz) b b' :=
  (circleSetoid_iff_dec _ _ triEdgeFlip_invol (trianglePairing_invol tx ty tz) _ _).trans
    (triFlip_boundary_dec tx ty tz b b')

/-- The triangle contains a closed curve without boundary darts exactly when all three corners
are cut off, and then only one. -/
theorem card_closedClass_tri (tx ty tz : Bool) :
    Nat.card (ClosedClass triBoundary (circleSetoid triEdge (trianglePairing tx ty tz))) =
      triClosed tx ty tz := by
  unfold triClosed
  split_ifs with h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (tx = true ∧ ty = true) ∧ tz = true := by simpa using h
    refine card_closedClass_eq_one _ _ (0, 0) (fun b hb => ?_) (fun z => ?_)
    · exact tri_closed_dec.1 b
        ((circleSetoid_iff_dec _ _ triEdge_invol (trianglePairing_invol _ _ _) _ _).1 hb)
    · rcases tri_closed_dec.2 z with h' | ⟨b, h'⟩
      · exact Or.inl ((circleSetoid_iff_dec _ _ triEdge_invol (trianglePairing_invol _ _ _) _ _).2 h')
      · exact Or.inr
          ⟨b, (circleSetoid_iff_dec _ _ triEdge_invol (trianglePairing_invol _ _ _) _ _).2 h'⟩
  · refine card_closedClass_eq_zero _ _ fun z => ?_
    obtain ⟨b, hb⟩ := tri_open_dec tx ty tz (by simpa using h) z
    exact ⟨b, (circleSetoid_iff_dec _ _ triEdge_invol (trianglePairing_invol _ _ _) _ _).2 hb⟩

/-- After the move the triangle contains a closed curve without boundary darts exactly when all
three corners are cut off, and then only one. -/
theorem card_closedClass_triFlip (tx ty tz : Bool) :
    Nat.card (ClosedClass triBoundaryFlip (circleSetoid triEdgeFlip (trianglePairing tx ty tz))) =
      triClosed tx ty tz := by
  unfold triClosed
  split_ifs with h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (tx = true ∧ ty = true) ∧ tz = true := by simpa using h
    refine card_closedClass_eq_one _ _ (0, 1) (fun b hb => ?_) (fun z => ?_)
    · exact triFlip_closed_dec.1 b
        ((circleSetoid_iff_dec _ _ triEdgeFlip_invol (trianglePairing_invol _ _ _) _ _).1 hb)
    · rcases triFlip_closed_dec.2 z with h' | ⟨b, h'⟩
      · exact Or.inl
          ((circleSetoid_iff_dec _ _ triEdgeFlip_invol (trianglePairing_invol _ _ _) _ _).2 h')
      · exact Or.inr
          ⟨b, (circleSetoid_iff_dec _ _ triEdgeFlip_invol (trianglePairing_invol _ _ _) _ _).2 h'⟩
  · refine card_closedClass_eq_zero _ _ fun z => ?_
    obtain ⟨b, hb⟩ := triFlip_open_dec tx ty tz (by simpa using h) z
    exact ⟨b, (circleSetoid_iff_dec _ _ triEdgeFlip_invol (trianglePairing_invol _ _ _) _ _).2 hb⟩

variable {X : Type*} [Finite X]

/-- **Circles of a diagram with a triangle.**  Let the block `j` of twelve darts of a smoothed
diagram be a triangle: its sides are edges of the diagram and the smoothing cuts the corners off
as the flags `tx`, `ty`, `tz` say.  Then the number of circles is the number of classes of the
outside closed up by the matching `triMatch tx ty tz` of the six boundary darts, plus one if all
three corners are cut off. -/
theorem numCircles_triangle (e τ : X → X) (he : ∀ x, e (e x) = x) (j : Fin 3 × ZMod 4 → X)
    (hj : Function.Injective j) (tx ty tz : Bool)
    (hε : ∀ z, triEdge z ≠ z → e (j z) = j (triEdge z))
    (hτb : ∀ z, τ (j z) = j (trianglePairing tx ty tz z))
    (hτ : ∀ x, x ∉ Set.range j → τ x ∉ Set.range j) :
    numCircles e τ =
      Nat.card (Quotient (closedUpSetoid (outsideRel e τ j triBoundary)
        (matchRel (triMatch tx ty tz)))) + triClosed tx ty tz := by
  rw [numCircles_block e τ he j hj triEdge (trianglePairing tx ty tz) triEdge_invol hε hτb hτ
    triBoundary triEdge_fixed (tri_boundary tx ty tz), card_closedClass_tri]

/-- **Circles of a diagram with a flipped triangle.**  The same for a block that is the triangle
after the move, with the boundary darts named by `triBoundaryFlip` and the matching
`triMatchFlip tx ty tz`. -/
theorem numCircles_triangleFlip (e τ : X → X) (he : ∀ x, e (e x) = x) (j : Fin 3 × ZMod 4 → X)
    (hj : Function.Injective j) (tx ty tz : Bool)
    (hε : ∀ z, triEdgeFlip z ≠ z → e (j z) = j (triEdgeFlip z))
    (hτb : ∀ z, τ (j z) = j (trianglePairing tx ty tz z))
    (hτ : ∀ x, x ∉ Set.range j → τ x ∉ Set.range j) :
    numCircles e τ =
      Nat.card (Quotient (closedUpSetoid (outsideRel e τ j triBoundaryFlip)
        (matchRel (triMatchFlip tx ty tz)))) + triClosed tx ty tz := by
  rw [numCircles_block e τ he j hj triEdgeFlip (trianglePairing tx ty tz) triEdgeFlip_invol hε hτb hτ
    triBoundaryFlip triEdgeFlip_fixed (triFlip_boundary tx ty tz), card_closedClass_triFlip]

/-- The sides of the new triangle come from sides of the old one. -/
theorem triEdge_triSwap_ne : ∀ z, triEdgeFlip z ≠ z → triEdge (triSwap z) ≠ triSwap z := by
  decide

/-- **Circles after moving a strand across a triangle.**  In the situation of
`StateCircles.numCircles_triangle`, let `σ` be a permutation of the darts that fixes the darts
outside the block and exchanges, inside it, the two passages of each strand (`triSwap`).  Then
the diagram with the edges carried along `σ` has the same outside, closed up by the matching
`triMatchFlip tx ty tz`, and again one more circle if all three corners are cut off. -/
theorem numCircles_triangle_conj (e τ : X → X) (he : ∀ x, e (e x) = x) (j : Fin 3 × ZMod 4 → X)
    (hj : Function.Injective j) (tx ty tz : Bool)
    (hε : ∀ z, triEdge z ≠ z → e (j z) = j (triEdge z))
    (hτb : ∀ z, τ (j z) = j (trianglePairing tx ty tz z))
    (hτ : ∀ x, x ∉ Set.range j → τ x ∉ Set.range j)
    (σ : Perm X) (hσ : ∀ x, x ∉ Set.range j → σ x = x) (hσj : ∀ z, σ (j z) = j (triSwap z)) :
    numCircles (fun x => σ (e (σ.symm x))) τ =
      Nat.card (Quotient (closedUpSetoid (outsideRel e τ j triBoundary)
        (matchRel (triMatchFlip tx ty tz)))) + triClosed tx ty tz := by
  have hσs : ∀ z, σ.symm (j z) = j (triSwap z) := by
    intro z
    rw [Equiv.symm_apply_eq, hσj, triSwap_invol]
  rw [numCircles_triangleFlip (fun x => σ (e (σ.symm x))) τ ?_ j hj tx ty tz ?_ hτb hτ,
    outsideRel_conj e τ j triBoundary triBoundaryFlip σ hσ fun b => by
      rw [hσj, triSwap_triBoundary]]
  · intro x
    show σ (e (σ.symm (σ (e (σ.symm x))))) = x
    rw [Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
  · intro z hz
    show σ (e (σ.symm (j z))) = j (triEdgeFlip z)
    have h := triEdge_triSwap_ne z hz
    rw [hσs, hε _ h, hσj, triSwap_triEdge _ h, triSwap_invol]

end StateCircles

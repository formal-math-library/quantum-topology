/-
Values at the corners of the first stage from values at the tails along the edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.EdgeCrossing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# Values at the corners of the first stage

Round a tail of an edge in the boundary lie the corners of the tetrahedra at this edge, and where
the edge is truncated two corners lie at one tail, joined by a short edge across the strip. Values
on the darts along the edges give values at all corners, with prescribed changes across the
strips, and these are values at the vertices of the first stage as soon as they agree across the
glued faces.

## Main definitions

* `IsStageData.cornerValue`: the values at the corners.

## Main results

* `IsStageData.cornerValue_eq_of_vertexSetoid`.
-/

namespace NormalSurfaces.Knottedness

open Equiv TruncatedTetrahedron PatternedComplex Stage

namespace TruncatedTetrahedron

/-- Just one of the three darts at a tail is long, and turning keeps the far end. -/
theorem long_turn : ∀ x : Dart,
    (x.2.1 = x.2.2 ∨ (rot x).2.1 = (rot x).2.2 ∨ (rot (rot x)).2.1 = (rot (rot x)).2.2) ∧
      (x.2.1 = x.2.2 → (rot x).2.1 ≠ (rot x).2.2 ∧ (rot (rot x)).2.1 ≠ (rot (rot x)).2.2) ∧
      farEnd (rot x) = farEnd x := by
  decide +kernel

/-- Along a hexagon a long dart follows a short one. -/
theorem long_next_of_short : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a → x.2.1 ≠ x.2.2 →
    (rot (flip x)).2.1 = (rot (flip x)).2.2 := by
  decide +kernel

end TruncatedTetrahedron

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

variable (n) in
/-- A turn never leads from a long dart to a long one. -/
theorem not_isLong_turn {d : Fin (n * 36)} (hd : IsLong n d) :
    ¬ IsLong n (turn n d) ∧ ¬ IsLong n (turn n (turn n d)) := by
  simp only [IsLong, dartEquiv_lift]
  exact (long_turn _).2.1 hd

variable (n) in
/-- Three turns lead back. -/
theorem turn_turn_turn (d : Fin (n * 36)) : turn n (turn n (turn n d)) = d :=
  (dartEquiv n).injective (by
    simp only [dartEquiv_lift]
    exact Prod.ext rfl (rotFun_rotFun_rotFun _))

variable (n) in
/-- One of the three darts at a tail is long. -/
theorem isLong_or (d : Fin (n * 36)) :
    IsLong n d ∨ IsLong n (turn n d) ∨ IsLong n (turn n (turn n d)) := by
  simp only [IsLong, dartEquiv_lift]
  exact (long_turn _).1

variable (n) in
/-- Flipping twice does nothing. -/
theorem reverse_reverse (d : Fin (n * 36)) : reverse n (reverse n d) = d :=
  (dartEquiv n).injective (by
    simp only [dartEquiv_lift]
    exact Prod.ext rfl (flipFun_flipFun _))

omit [DecidableEq V] in
/-- Turning keeps the ends of the edge at the tail. -/
theorem ends_turn (d : Fin (n * 36)) :
    tailVertex v (turn n d) = tailVertex v d ∧ farVertex v (turn n d) = farVertex v d := by
  refine ⟨congrArg Prod.snd (oldVertex_turn d), ?_⟩
  simp only [farVertex, dartEquiv_lift]
  exact congrArg (v _) (long_turn _).2.2

/-- A truncated bridge is long. -/
theorem isLong_of_boundaryBridge (h : IsStageData v) {d : Fin (n * 36)}
    (hd : boundaryBridge v d = true) : IsLong n d := by
  simp only [boundaryBridge, decide_eq_true_eq, dartEquiv_lift] at hd
  exact (long_of_glued_glued h hd.1 hd.2.1).1

variable (n) in
/-- The value at the corner of an old dart: that of the long dart there, changed beyond its
strip. -/
def oldValue (φ β : Fin (n * 36) → ZMod 2) (d : Fin (n * 36)) : ZMod 2 :=
  if (dartEquiv n d).2.2.1 = (dartEquiv n d).2.2.2 then φ d
  else if (dartEquiv n (turn n d)).2.2.1 = (dartEquiv n (turn n d)).2.2.2 then φ (turn n d)
  else φ (turn n (turn n d)) + β (turn n (turn n d))

variable (φ β : Fin (n * 36) → ZMod 2)

variable (v) in
/-- The values at the corners after truncation. -/
def truncValue : (stage v h).TruncDart (boundaryBridge v) → ZMod 2
  | .old (d : Fin (n * 36)) => oldValue n φ β d
  | .side e => let d : Fin (n * 36) := e.1
    φ (reverse n d) + β (reverse n d)
  | .across e => let d : Fin (n * 36) := e.1
    φ d
  | .back e => let d : Fin (n * 36) := e.1
    φ d + β d

/-- The values at the corners of the first stage. -/
def cornerValue (u : Fin h.start.size) : ZMod 2 :=
  h.truncValue v φ β ((truncEquiv (C := stage v h) (boundaryBridge v)).symm u)

/-- The value at an old dart. -/
theorem cornerValue_oldDart (d : Fin (n * 36)) :
    h.cornerValue φ β (h.oldDart d) = oldValue n φ β d := by
  simp only [cornerValue, oldDart, symm_apply_apply]
  rfl

variable {φ β}

/-- The value at a long dart. -/
theorem oldValue_of_long {d : Fin (n * 36)} (hd : IsLong n d) :
    oldValue n φ β d = φ d ∧ oldValue n φ β (turn n d) = φ d + β d ∧
      oldValue n φ β (turn n (turn n d)) = φ d := by
  obtain ⟨h₁, h₂⟩ := not_isLong_turn n hd
  simp only [IsLong] at hd h₁ h₂
  refine ⟨if_pos hd, ?_, ?_⟩
  · rw [oldValue, if_neg h₁, if_neg h₂, turn_turn_turn]
  · rw [oldValue, if_neg h₂, turn_turn_turn, if_pos hd]

omit [DecidableEq V] in
/-- Values given by the ends of the edges. -/
theorem oldValue_ends (G : V → V → ZMod 2) (hφ : ∀ d, φ d = G (tailVertex v d) (farVertex v d))
    (hβ : ∀ d, β d = 0) (d : Fin (n * 36)) :
    oldValue n φ β d = G (tailVertex v d) (farVertex v d) := by
  obtain ⟨e₁, e₂⟩ := ends_turn (v := v) d
  obtain ⟨e₃, e₄⟩ := ends_turn (v := v) (turn n d)
  simp only [oldValue, hφ, hβ, add_zero, e₁, e₂, e₃, e₄, ite_self]

/-- The value at the next dart along an old rim. -/
theorem cornerValue_next_oldDart (hβ : ∀ d, boundaryBridge v d = false → β d = 0)
    (d : Fin (n * 36)) :
    h.cornerValue φ β (h.start.next (h.oldDart d)) =
      oldValue n φ β (turn n (reverse n d)) + β (turn n (turn n (reverse n d))) := by
  rw [show h.start.next (h.oldDart d) = truncEquiv (C := stage v h) (boundaryBridge v)
    (truncNext (isTruncatable_boundaryBridge h) (.old d)) from truncate_next _ _]
  simp only [cornerValue, symm_apply_apply]
  by_cases hb : boundaryBridge v (turn n (turn n (reverse n d))) = true
  · rw [show truncNext (isTruncatable_boundaryBridge h) (TruncDart.old (C := stage v h) d) =
      .back ⟨turn n (turn n (reverse n d)), hb⟩ from dif_pos hb]
    show φ _ + β _ = _
    have hl := h.isLong_of_boundaryBridge hb
    rw [← (oldValue_of_long (φ := φ) (β := β) hl).2.2, turn_turn_turn]
  · rw [show truncNext (isTruncatable_boundaryBridge h) (TruncDart.old (C := stage v h) d) =
      .old (turn n (reverse n d)) from dif_neg hb, hβ _ (by simpa using hb), add_zero]
    rfl

/-- The values are those of whole corners. -/
theorem truncValue_truncNext_truncFlip (hβ : ∀ d, boundaryBridge v d = false → β d = 0)
    (u : (stage v h).TruncDart (boundaryBridge v)) :
    h.truncValue v φ β (truncNext (isTruncatable_boundaryBridge h) (truncFlip u)) =
      h.truncValue v φ β u := by
  have hE := isTruncatable_boundaryBridge h
  rcases u with d | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · revert d
    show ∀ d : Fin (n * 36), _
    intro d
    by_cases hd : boundaryBridge v d = true
    · rw [show truncFlip (TruncDart.old (C := stage v h) d) = .side ⟨d, hd⟩ from dif_pos hd]
      show φ d = oldValue n φ β d
      rw [(oldValue_of_long (h.isLong_of_boundaryBridge hd)).1]
    · rw [truncNext_truncFlip_old hE hd]
      by_cases hb : boundaryBridge v (turn n (turn n d)) = true
      · rw [dif_pos (show boundaryBridge v ((stage v h).rot ((stage v h).rot d)) = true from hb)]
        show φ (turn n (turn n d)) + β (turn n (turn n d)) = oldValue n φ β d
        conv_rhs => rw [← turn_turn_turn n d]
        rw [(oldValue_of_long (h.isLong_of_boundaryBridge hb)).2.1]
      · rw [dif_neg (show ¬ boundaryBridge v ((stage v h).rot ((stage v h).rot d)) = true from hb)]
        show oldValue n φ β (turn n d) = oldValue n φ β d
        rcases isLong_or n d with hl | hl | hl
        · rw [(oldValue_of_long hl).2.1, (oldValue_of_long hl).1, hβ d (by simpa using hd),
            add_zero]
        · conv_rhs => rw [← turn_turn_turn n d]
          rw [(oldValue_of_long hl).1, (oldValue_of_long hl).2.2]
        · conv_rhs => rw [← turn_turn_turn n d]
          rw [(oldValue_of_long hl).2.1, hβ _ (by simpa using hb), add_zero]
          conv_lhs => rw [← turn_turn_turn n (turn n d)]
          rw [(oldValue_of_long hl).2.2]
  · revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    have hl := isLong_reverse (h.isLong_of_boundaryBridge he)
    have hb : ¬ boundaryBridge v (turn n (turn n (reverse n e))) = true := fun hb =>
      (not_isLong_turn n hl).2 (h.isLong_of_boundaryBridge hb)
    rw [show truncNext hE (truncFlip (TruncDart.side (C := stage v h) ⟨e, he⟩)) =
      .old (turn n (reverse n e)) from dif_neg hb]
    show oldValue n φ β (turn n (reverse n e)) = φ (reverse n e) + β (reverse n e)
    rw [(oldValue_of_long hl).2.1]
  · revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    show oldValue n φ β (turn n (turn n e)) = φ e
    rw [(oldValue_of_long (h.isLong_of_boundaryBridge he)).2.2]
  · revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    show φ (reverse n (reverse n e)) + β (reverse n (reverse n e)) = φ e + β e
    rw [reverse_reverse]

/-- **The values are values at the vertices**, when they agree across the glued faces. -/
theorem cornerValue_eq_of_vertexSetoid (hβ : ∀ d, boundaryBridge v d = false → β d = 0)
    (hφ : ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
      φ d = φ (reverse n (gluePerm h d)) + β (reverse n (gluePerm h d)))
    {u u' : Fin h.start.size} (hu : h.start.vertexSetoid u u') :
    h.cornerValue φ β u' = h.cornerValue φ β u := by
  have hrot : ∀ x, h.cornerValue φ β (h.start.rot x) = h.cornerValue φ β x := fun x => by
    obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective x
    rw [show h.start.rot (truncEquiv _ w) = _ from truncate_rot _ w]
    simp only [cornerValue, symm_apply_apply]
    exact h.truncValue_truncNext_truncFlip hβ w
  have hglue : ∀ x, h.start.kind x = .glued →
      h.cornerValue φ β (h.start.next (h.start.glue x)) = h.cornerValue φ β x := fun x hx => by
    obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective x
    rw [show h.start.kind (truncEquiv _ w) = _ from truncate_kind _ w] at hx
    have hE := isTruncatable_boundaryBridge h
    rcases w with d | e | e | e
    · have hg := truncNext_old_of_glued hE
        (show (stage v h).kind ((stage v h).glue d) = .glued from
          ((stage v h).kind_glue d).trans hx)
      rw [show h.start.glue (truncEquiv _ (TruncDart.old d)) = _ from truncate_glue _ _,
        show h.start.next (truncEquiv _ _) = _ from truncate_next _ _]
      simp only [cornerValue, symm_apply_apply, truncGlue, hg]
      revert d
      show ∀ d : Fin (n * 36), _
      intro d hd _
      show oldValue n φ β (turn n (reverse n (gluePerm h d))) = oldValue n φ β d
      have key : ∀ y : Fin (n * 36), IsLong n y → kindOf v (dartEquiv n y) = .glued →
          oldValue n φ β (turn n (reverse n (gluePerm h y))) = oldValue n φ β y := fun y hl hy => by
        rw [(oldValue_of_long (isLong_reverse (h.isLong_gluePerm hy hl))).2.1,
          (oldValue_of_long hl).1, hφ y hl hy]
      by_cases hl : IsLong n d
      · exact key d hl hd
      · set y := turn n (reverse n (gluePerm h d)) with hy
        have hgd : kindOf v (dartEquiv n (gluePerm h d)) = .glued :=
          ((stage v h).kind_glue d).trans hd
        have hyk : kindOf v (dartEquiv n y) = .glued := ((stage v h).kind_next _).trans hgd
        have hyl : IsLong n y := by
          obtain ⟨a, -, hr, -⟩ := exists_matched_of_kind h hgd
          simp only [IsLong, hy, dartEquiv_lift]
          refine long_next_of_short _ a hr fun e => hl ?_
          rw [dartEquiv_gluePerm] at e
          exact (long_glueFun h hd).1.1 e
        have hback : turn n (reverse n (gluePerm h y)) = d := by
          have := (stage v h).next_glue_next (gluePerm h d) hgd
          exact this.trans ((stage v h).glue_glue d)
        rw [← hback, key y hyl hyk]
    · simp [truncKind] at hx
    · simp [truncKind] at hx
    · exact absurd hx (hE.third e.1 e.2)
  induction hu with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨hk, rfl⟩
    · exact hrot x
    · exact hglue x hk
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

end IsStageData

end NormalSurfaces.Knottedness

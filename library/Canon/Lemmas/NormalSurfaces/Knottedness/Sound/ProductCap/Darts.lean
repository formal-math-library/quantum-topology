/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.ProductEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.NodeTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Base
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# The darts of a product part

Every dart of prisms over a base is a vertical, a rim of a side or an end dart. This file names
the kinds of darts at the ends and along the rim and follows the rim to its first mark.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

/-! ### The first point of a kind on the way -/

section FirstOnWay

variable {H : Type*} (σ : Perm H) (p : H → Prop)

open scoped Classical in
/-- The first point with a property on the way forward from a point. -/
noncomputable def firstOnWay (x : H) : Option H :=
  if h : ∃ k, p ((σ ^ k : Perm H) x) then some ((σ ^ Nat.find h) x) else none

variable {σ p}

/-- The first point with the property is the one found by counting. -/
private theorem firstOnWay_eq_some {x : H} (k : ℕ) (hk : p ((σ ^ k : Perm H) x))
    (hmin : ∀ i < k, ¬ p ((σ ^ i : Perm H) x)) : firstOnWay σ p x = some ((σ ^ k) x) := by
  classical
  rw [firstOnWay, dif_pos ⟨k, hk⟩, (Nat.find_eq_iff ⟨k, hk⟩).2 ⟨hk, hmin⟩]

/-- A point with the property is the first one on its way. -/
theorem firstOnWay_of_mem {x : H} (hx : p x) : firstOnWay σ p x = some x :=
  firstOnWay_eq_some 0 (by simpa using hx) fun _ h => absurd h (Nat.not_lt_zero _)

/-- Either some point on the way has the property, or none has. -/
theorem firstOnWay_cases (x : H) :
    (∃ k : ℕ, firstOnWay σ p x = some ((σ ^ k) x) ∧ p ((σ ^ k) x) ∧
        ∀ i < k, ¬ p ((σ ^ i : Perm H) x)) ∨
      (firstOnWay σ p x = none ∧ ∀ k : ℕ, ¬ p ((σ ^ k : Perm H) x)) := by
  classical
  by_cases h : ∃ k, p ((σ ^ k : Perm H) x)
  · exact .inl ⟨Nat.find h, dif_pos h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
  · exact .inr ⟨dif_neg h, fun k hk => h ⟨k, hk⟩⟩

/-- A point without the property sees the same first point as the next one. -/
theorem firstOnWay_apply {x : H} (hx : ¬ p x) :
    firstOnWay σ p (σ x) = firstOnWay σ p x := by
  classical
  have hsucc : ∀ k : ℕ, (σ ^ (k + 1) : Perm H) x = (σ ^ k) (σ x) := fun k => by
    rw [pow_succ, Perm.mul_apply]
  rcases firstOnWay_cases (σ := σ) (p := p) (σ x) with ⟨k, e, hk, hmin⟩ | ⟨e, hnone⟩
  · rw [e, ← hsucc]
    refine (firstOnWay_eq_some (k + 1) (by rwa [hsucc]) fun i hi => ?_).symm
    rcases i with _ | i
    · simpa using hx
    · rw [hsucc]
      exact hmin i (by omega)
  · rw [e, firstOnWay, dif_neg]
    rintro ⟨_ | k, hk⟩
    · exact hx (by simpa using hk)
    · exact hnone k (by rwa [← hsucc])

end FirstOnWay

namespace PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {top : Fin C.size → Bool}

/-- A dart at the end with the given height. -/
def IsEndAt (C : PatternedComplex) (V : Finset (Fin C.size)) (top : Fin C.size → Bool)
    (b : Bool) (x : Fin C.size) : Prop :=
  ∃ v ∈ V, x = C.endRim v ∧ top v = b

/-- A vertical at a lake that points as the sides of the rim do. -/
def IsRimVertical (C : PatternedComplex) (V : Finset (Fin C.size))
    (top : Fin C.size → Bool) (c : Bool) (v : Fin C.size) : Prop :=
  v ∈ V ∧ C.kind v = .lake ∧ top v = c

/-- The first mark on the way round the rim. -/
noncomputable def runEnd (C : PatternedComplex) (v : Fin C.size) :
    Option (Fin C.size) :=
  firstOnWay C.boundaryNext (fun x => C.mark x = true) v

/-- A dart of a side in the run that ends at the given mark. -/
def IsRunAt (C : PatternedComplex) (V : Finset (Fin C.size)) (top : Fin C.size → Bool)
    (c : Bool) (L : Option (Fin C.size)) (x : Fin C.size) : Prop :=
  ∃ v, C.IsRimVertical V top c v ∧ C.SameRegion v x ∧ C.runEnd v = L

/-- The dart after an end dart at its tail. -/
theorem rot_endRim {v : Fin C.size} : C.rot (C.endRim v) = C.opposite v :=
  rfl

namespace IsProductPart

variable (h : C.IsProductPart V top)
include h

/-- Every dart is a vertical, a rim of a side or an end dart. -/
theorem exists_form (hall : ∀ u, u ∈ C.productDarts V) (d : Fin C.size) :
    ∃ v ∈ V, d = v ∨ d = C.next v ∨ d = C.endRim v := by
  have hd : d ∈ V ∨ (∃ w ∈ V, C.rot w = d) ∨ ∃ w ∈ V, C.rot (C.rot w) = d := by
    simpa [productDarts, or_assoc] using hall d
  rcases hd with hd | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ⟨d, hd, .inl rfl⟩
  · exact ⟨C.flip w, h.flip_mem w hw, .inr (.inl (C.next_flip w).symm)⟩
  · refine ⟨C.opposite w, h.opposite_mem w hw, .inr (.inr (C.rot.injective ?_))⟩
    rw [C.rot_rot_rot]
    exact (h.next_next_opposite hw).symm

/-- A rim of a side is no end dart. -/
theorem next_ne_endRim {v w : Fin C.size} (hv : v ∈ V) (hw : w ∈ V) :
    C.next v ≠ C.endRim w := fun e => by
  have := congrArg C.next e
  rw [h.next_endRim hw] at this
  exact h.endRim_not_mem _ (h.endNext_mem hw) (this ▸ h.opposite_mem v hv)

/-- The three darts at the tail of a vertical. -/
theorem rot_next {v : Fin C.size} (hv : v ∈ V) :
    C.rot (C.next v) = C.endRim (C.endNext v) := by
  rw [← h.next_endRim hv, next_apply (d := C.endRim v), flip_endRim]

/-- The darts of a side are its two verticals and its two rims. -/
theorem sameRegion_cases {v x : Fin C.size} (hv : v ∈ V) (hx : C.SameRegion v x) :
    x = v ∨ x = C.next v ∨ x = C.opposite v ∨ x = C.next (C.opposite v) := by
  obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih ⟨n, by simp⟩ with e | e | e | e <;> rw [e]
    exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)),
      .inl (h.next_next_opposite hv)]

variable (htop : ∀ v ∈ V, C.kind v = .glued → top (C.glue v) = !top v)
include htop


/-- Across a vertical in the boundary the upper end changes. -/
theorem top_boundaryMate {v : Fin C.size} (hv : v ∈ V) (hk : C.kind v = .lake) :
    top (C.boundaryMate v) = !top v := by
  obtain ⟨x, ⟨hx, ex⟩, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 (show C.kind v ≠ .glued by simp [hk]))
    (P := fun x => x ∈ V ∧ top x = top v) ⟨hv, rfl⟩ fun x ⟨hx, ex⟩ hne => by
      have hf := h.flip_mem x hx
      refine ⟨h.glue_vert _ hf, ?_⟩
      rw [htop _ hf ((C.glue_ne_iff _).1 hne), h.top_flip x hx, Bool.not_not, ex]
  rw [show C.boundaryMate v = C.flip x from hxe.symm, h.top_flip x hx, ex]

end IsProductPart

end PatternedComplex

end NormalSurfaces.Knottedness

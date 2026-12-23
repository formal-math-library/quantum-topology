/-
Stacks of sheets that cross a dart the same way.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Height
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.NoNegative
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Parallel

/-!
# Stacks

Neighbours on a dart that are crossed the same way form stacks, in which the upper gap of each
point is the lower gap of the next. A stack has one point without a point below it in it. A
parallel above passes to the other end of an arc. When every point outside a set has a parallel
above in its stack, every stack meets the set.

## Main definitions

* `PatternedComplex.Pattern.IsStackStep`: the next point of a stack.
* `PatternedComplex.Pattern.MissesStack`: a set avoids all points of a stack.

## Main results

* `PatternedComplex.Pattern.eq_of_bottom`: one bottom.
* `PatternedComplex.Pattern.HasParallelAbove.arc`: parallels pass along arcs.
* `PatternedComplex.Pattern.not_missesStack`: layers of tops meet every stack.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Relation

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)

/-- The second point is the next above the first and is crossed the same way. -/
def IsStackStep (a b : Point P.count) : Prop :=
  s b = s a ∧ P.upperGap s a = P.lowerGap s b

/-- The set has no point of some stack. -/
def MissesStack (A : Point P.count → Prop) : Prop :=
  ∃ x, ∀ y, EqvGen (P.IsStackStep s) x y → ¬ A y

variable {P s}

/-- Seen from the other coorientation a stack is turned over. -/
theorem isStackStep_not {a b : Point P.count} :
    P.IsStackStep (fun q => !s q) a b ↔ P.IsStackStep s b a := by
  simp only [IsStackStep, lowerGap, Bool.not_not, Bool.not_inj_iff]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The turned stack is the same set. -/
theorem eqvGen_isStackStep_not {a b : Point P.count} :
    EqvGen (P.IsStackStep fun q => !s q) a b ↔ EqvGen (P.IsStackStep s) a b := by
  constructor <;> intro h <;> induction h with
  | rel x y h =>
    first
      | exact .symm _ _ (.rel _ _ (isStackStep_not.1 h))
      | exact .symm _ _ (.rel _ _ (isStackStep_not.2 h))
  | refl x => exact .refl x
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A set that misses a stack misses it seen from the other coorientation. -/
theorem missesStack_not {A : Point P.count → Prop} :
    P.MissesStack (fun q => !s q) A ↔ P.MissesStack s A := by
  simp only [MissesStack, eqvGen_isStackStep_not]

/-- Subsets miss as many stacks. -/
theorem MissesStack.mono {A B : Point P.count → Prop} (hB : P.MissesStack s B)
    (h : ∀ q, A q → B q) : P.MissesStack s A :=
  let ⟨x, hx⟩ := hB
  ⟨x, fun y hy hA => hx y hy (h y hA)⟩

/-- A point has one point below it in its stack at most. -/
theorem IsStackStep.unique {a a' b : Point P.count} (h : P.IsStackStep s a b)
    (h' : P.IsStackStep s a' b) : a = a' :=
  eq_of_upperGap (h.2.trans h'.2.symm) (h.1.symm.trans h'.1)

/-- **A stack has one bottom.** -/
theorem eq_of_bottom {x y : Point P.count} (hx : ∀ a, ¬ P.IsStackStep s a x)
    (hy : ∀ a, ¬ P.IsStackStep s a y) (h : EqvGen (P.IsStackStep s) x y) : x = y := by
  have key : ∀ u v, EqvGen (P.IsStackStep s) u v →
      (ReflTransGen (P.IsStackStep s) x u ↔ ReflTransGen (P.IsStackStep s) x v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      refine ⟨fun e => e.tail huv, fun e => ?_⟩
      rcases e.cases_tail with rfl | ⟨w, hw, hwv⟩
      · exact absurd huv (hx u)
      · exact huv.unique hwv ▸ hw
    | refl u => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases ((key x y h).1 .refl).cases_tail with rfl | ⟨w, -, hwy⟩
  · rfl
  · exact absurd hwy (hy w)

/-- Below an outward gap a stack has no point. -/
theorem not_isStackStep_of_isInwardGap {b : Point P.count}
    (h : P.IsInwardGap (fun q => !s q) (P.lowerGap s b)) (a : Point P.count) :
    ¬ P.IsStackStep s a b := by
  rintro ⟨-, he⟩
  obtain ⟨p, q, hp, hq, h₁, h₂⟩ := h
  rw [← he] at hp hq
  cases hsa : s a
  · rw [upperGap_of_down hsa] at hq
    obtain ⟨e₁, e₂⟩ := (P.gapBefore_eq_iff).1 hq
    obtain rfl : q = a := Point.ext_val (e₁.trans rfl) e₂
    simp [hsa] at h₂
  · rw [upperGap_of_up hsa] at hp
    obtain rfl := place_injective hp
    simp [hsa] at h₁

/-- A parallel above that is crossed alike is the next point of the stack. -/
theorem HasParallelAbove.isStackStep {p : Point P.count} (h : P.HasParallelAbove s p)
    (he : s (P.upperMate s p) = s p) : P.IsStackStep s p (P.upperMate s p) :=
  ⟨he, (h.upperGap_upperMate he).1.symm⟩

/-- A parallel above that is crossed oppositely makes an inward gap. -/
theorem HasParallelAbove.isInwardGap {p : Point P.count} (h : P.HasParallelAbove s p)
    (he : s (P.upperMate s p) = !s p) : P.IsInwardGap s (P.upperGap s p) := by
  obtain ⟨hd, -, hq⟩ := h.upperMate
  rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
  · rw [upperGap_of_up hsp]
    refine ⟨p, P.upperMate s p, rfl, (P.gapBefore_eq_iff).2 ⟨hd, ?_⟩, hsp, by simp [he, hsp]⟩
    simp only [Point.place, Fin.val_succ]
    omega
  · rw [upperGap_of_down hsp]
    refine ⟨P.upperMate s p, p, Place.ext_val hd ?_, rfl, by simp [he, hsp], hsp⟩
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc]
    omega

/-- **A parallel above passes to the other end of an arc.** -/
theorem HasParallelAbove.arc {p : Point P.count} (h : P.HasParallelAbove s p) (hN : P.IsNormal)
    (hs : P.IsCoorientation s) : P.HasParallelAbove s (P.arc p) := by
  obtain ⟨q, hd, ht, hq⟩ := h.exists_adjacent
  have hfst : (P.arc q).1 = (P.arc p).1 := hN.fst_arc_eq ht hd
  have hadd := arc_index_add_eq hN.isArcSystem hd hfst
  refine ⟨P.arc q, fun e => ?_, ?_, ?_⟩
  · obtain rfl := P.arc.injective e
    rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩ <;> omega
  · rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
    · refine Or.inl ?_
      rw [upperGap_of_down (show s (P.arc p) = false by simp [hs.arc, hsp])]
      refine Place.ext_val hfst ?_
      simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc]
      omega
    · refine Or.inr ?_
      rw [upperGap_of_up (show s (P.arc p) = true by simp [hs.arc, hsp]), P.gapBefore_eq_iff]
      refine ⟨hfst, ?_⟩
      simp only [Point.place, Fin.val_succ]
      omega
  · rw [← curveType_eq (P.sameCurve_arc q), ← curveType_eq (P.sameCurve_arc p), ht]

/-- **When every point outside a set has the next point of its stack parallel, every stack meets
the set.** -/
theorem not_missesStack {A : Point P.count → Prop}
    (hA : ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p) :
    ¬ P.MissesStack s A := by
  rintro ⟨x, hx⟩
  suffices ∀ n p, P.roomAbove s p = n → ¬ EqvGen (P.IsStackStep s) x p from
    this _ x rfl (.refl x)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp
    obtain ⟨hpar, he⟩ := hA p (hx p hp)
    exact ih _ (hn ▸ (hpar.upperGap_upperMate he).2) _ rfl
      (.trans _ _ _ hp (.rel _ _ (hpar.isStackStep he)))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

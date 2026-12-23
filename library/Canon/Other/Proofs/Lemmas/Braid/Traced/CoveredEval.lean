import Canon.Other.Proofs.Lemmas.Braid.Traced.Covered
import Canon.Other.Proofs.Lemmas.Braid.Traced.Invariance

/-!
# Words that keep every closed strand reaching an open end

Minima and crossings keep covering. A maximum does so on the first strands of a linked braid, and
then leaves a linked braid, so a word whose maxima come first keeps covering there.

## Main definitions

* `Canon.SlicedTangle.IsCapsFirst`: the maxima of a word come before all other slices.

## Main statements

* `Canon.TracedBraid.isCovered_eval_whisker`: such a word keeps a linked braid covered.
-/

namespace Canon

namespace SlicedTangle

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- A maximum. -/
def Generator.IsCap (g : Generator κ Coupon) : Prop := ∃ a, g = .cap a

/-- The maxima of a word come before all its other slices. -/
def IsCapsFirst : List (Slice κ Coupon) → Prop
  | [] => True
  | y :: w => (y.gen.IsCap ∧ IsCapsFirst w) ∨ ∀ z ∈ y :: w, ¬z.gen.IsCap

end SlicedTangle

namespace TracedBraid

open BraidGroup SlicedTangle

variable {x : Σ n, BraidGroup n} {s t : List (TangleEnd Unit)}

theorem ups_tgt (y : Slice Unit (NoCoupon Unit)) (hy : ups y.src = downs y.src) :
    ups y.tgt = downs y.tgt := by
  have := balanced_gen y.gen
  simp only [Slice.src, Slice.tgt, ups_append, downs_append] at hy ⊢
  omega

theorem IsCovered.evalSlice (y : Slice Unit (NoCoupon Unit)) (hy : ¬y.gen.IsCap)
    (hs : ups y.src = downs y.src) (hn : downs y.src ≤ x.1) (h : IsCovered (downs y.src) x) :
    IsCovered (downs y.tgt) (evalSlice y x) := by
  obtain ⟨l, g, r⟩ := y
  cases g with
  | coupon box => exact box.elim
  | cap a => exact absurd ⟨a, rfl⟩ hy
  | cup a =>
    obtain ⟨_, a⟩ := a
    simp [Slice.src, Generator.src] at hs hn h
    cases a <;>
      simpa [TracedBraid.evalSlice, Slice.tgt, Generator.tgt, TangleEnd.flip, downCount, upCount,
        add_comm, add_left_comm] using
        h.cup (i := downs l) (j := ups l) (by omega) (by omega) hn
  | crossing a b o =>
    simp [Slice.src, Generator.src] at hs hn h
    simpa [TracedBraid.evalSlice, Slice.src, Slice.tgt, Generator.src, Generator.tgt, add_comm,
      add_left_comm] using
      h.crossing (i := downs l) (j := ups l) (a := a.2) (b := b.2) o (by omega) (by omega) hn

theorem IsCovered.eval {w : List (Slice Unit (NoCoupon Unit))} (hw : IsPath s w t)
    (hc : ∀ y ∈ w, ¬y.gen.IsCap) (hs : ups s = downs s) (hn : downs s ≤ x.1)
    (h : IsCovered (downs s) x) : IsCovered (downs t) (eval w x) := by
  induction w generalizing s x with
  | nil => cases (show s = t from hw); exact h
  | cons y w ih =>
    obtain ⟨rfl, hw⟩ := hw
    exact ih hw (fun z hz => hc z (List.mem_cons_of_mem _ hz)) (ups_tgt y hs)
      ((isOp_slice y hs).le hn) (h.evalSlice y (hc y List.mem_cons_self) hs hn)

/-- A word whose maxima come first keeps a braid covered if its strands are linked. -/
theorem isCovered_eval_whisker {w : List (Slice Unit (NoCoupon Unit))} (hw : IsPath s w t)
    (hc : IsCapsFirst w) (P : List (TangleEnd Unit)) (hs : ups s = downs s)
    (hP : ups P = downs P) (hn : downs (s ++ P) ≤ x.1)
    (hl : IsLinked (downs s) (downs (s ++ P)) x) (h : IsCovered (downs (s ++ P)) x) :
    IsCovered (downs (t ++ P)) (eval (w.map (Slice.whisker · [] P)) x) := by
  induction w generalizing s x with
  | nil => cases (show s = t from hw); exact h
  | cons y w ih =>
    rcases hc with ⟨⟨a, ha⟩, hc⟩ | hc
    · obtain ⟨rfl, hw⟩ := hw
      obtain ⟨l, g, r⟩ := y
      subst ha
      have e := downCount_add_upCount a.2
      simp [Slice.src, Generator.src, TangleEnd.flip] at hs hn hl h
      have h₁ := h.cap (i := downs l) (j := ups l) (by omega) (by omega) (by omega)
        (hl.direct (by omega) (by omega))
      have h₂ := hl.cap (i := downs l) (j := ups l) (by omega) (by omega) (by omega) (by omega)
      refine ih hw hc (ups_tgt _ ?_) ?_ ?_ ?_
      · simpa [Slice.src, Generator.src, TangleEnd.flip] using hs
      all_goals obtain ⟨_, _ | _⟩ := a
      all_goals simp [evalSlice, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip, TracedBraid.cap, downCount, upCount, add_comm, add_left_comm] at hn h₁ h₂ ⊢
      all_goals omega
    · have hw' := hw.whisker [] P
      simp only [List.nil_append] at hw'
      refine h.eval hw' ?_ (by simp; omega) hn
      intro z hz
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
      exact hc z hz'

end TracedBraid

end Canon

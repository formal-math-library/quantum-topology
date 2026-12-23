/-
Verticals of a product part of a cut between two points.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# Verticals between two points

A segment between two points of a cut that is a vertical of a product part is a strip with the
segment across it, so it is a parallel gap.

## Main results

* `Pattern.isParallelGap_of_seg_mem`: verticals between two points are parallel gaps.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset

variable {C : PatternedComplex} {P : C.Pattern} {V : Finset (Fin (C.cut P).size)}

/-- A vertical between two points is a strip, and so is the vertical across it. -/
theorem isStrip_of_seg_mem (hV : (C.cut P).IsProductSet V) {x : Place P.count}
    (hx : cutEquiv P (.seg x) ∈ V) (h₀ : 0 < (x.2 : ℕ)) (h₁ : (x.2 : ℕ) < P.count x.1) :
    P.IsStrip x ∧ cutEquiv P (.seg (P.stripMate x)) ∈ V := by
  obtain ⟨p, hp⟩ : ∃ p : Point P.count, p.place = x :=
    ⟨⟨x.1, ⟨x.2 - 1, by omega⟩⟩, Place.ext_val rfl (by simp [Point.place]; omega)⟩
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : Point P.count, q.1 = x.1 ∧ (q.2 : ℕ) = x.2 :=
    ⟨⟨x.1, ⟨x.2, h₁⟩⟩, rfl, rfl⟩
  have hq : P.gapBefore q = x := P.gapBefore_eq_iff.2 ⟨hq₁, hq₂⟩
  have hback : P.cutNext (.along (P.arc p)) = .seg x := by rw [cutNext, P.arc_arc, hp]
  have h₂ : (C.cut P).next ((C.cut P).next (cutEquiv P (.seg x))) =
      cutEquiv P (.seg (P.arc q).place) := by
    rw [cut_next, P.cutNext_seg_eq_along hq₁ hq₂, cut_next]
    rfl
  have h₃ : P.cutNext (.seg (P.arc q).place) = .along (P.arc p) := by
    have h := hV.rim _ hx
    rw [h₂, cut_next, cut_next, (cutEquiv P).injective.eq_iff, ← hback] at h
    exact (cutEquiv P).injective ((C.cut P).next.injective
      (by rw [cut_next, cut_next]; exact congrArg _ h))
  by_cases hlt : ((P.arc q).place.2 : ℕ) < P.count (P.arc q).1
  swap
  · rw [P.cutNext_seg_eq_seg (x := (P.arc q).place) (y := ⟨C.next (P.arc q).1, 0⟩)
      (le_antisymm (Nat.lt_succ_iff.1 (P.arc q).place.2.2) (Nat.le_of_not_lt hlt)) rfl rfl] at h₃
    cases h₃
  rw [P.cutNext_seg_eq_along (x := (P.arc q).place) (q := ⟨(P.arc q).1, ⟨_, hlt⟩⟩) rfl rfl] at h₃
  injection h₃ with h₃
  refine ⟨⟨p, q, hp, hq, (congrArg Sigma.fst h₃ :), ?_⟩, ?_⟩
  · exact congrArg (fun z : Point P.count => (z.2 : ℕ)) h₃
  · rw [stripMate_eq hq, ← h₂]
    exact hV.next_next_mem _ hx

/-- **A vertical between two points is a parallel gap.** -/
theorem isParallelGap_of_seg_mem (hV : (C.cut P).IsProductSet V) {x : Place P.count}
    (hx : cutEquiv P (.seg x) ∈ V) (h₀ : 0 < (x.2 : ℕ)) (h₁ : (x.2 : ℕ) < P.count x.1) :
    P.IsParallelGap x := by
  let Q : Place P.count → Prop := fun z =>
    cutEquiv P (.seg z) ∈ V ∧ 0 < (z.2 : ℕ) ∧ (z.2 : ℕ) < P.count z.1
  have hflip : ∀ z, Q z → Q (P.flipGap z) := fun z ⟨h, h', h''⟩ => by
    refine ⟨by rw [← cut_flip_seg]; exact hV.flip_mem _ h, ?_⟩
    simp only [Pattern.flipGap, reverseGap, P.count_flip]
    omega
  have hmate : ∀ z, Q z → Q (P.stripMate z) := fun z ⟨h, h', h''⟩ => by
    obtain ⟨hs, hm⟩ := isStrip_of_seg_mem hV h h' h''
    obtain ⟨p, q, hp, hq, -, -⟩ := hs.stripMate.1
    have hq' := P.gapBefore_eq_iff.1 hq
    have hp' := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
    simp only [Point.place, Fin.val_succ] at hp'
    refine ⟨hm, by omega, ?_⟩
    have := q.2.2
    have : P.count q.1 = P.count (P.stripMate z).1 := by rw [hq'.1]
    omega
  have key : ∀ y z, P.gapChainSetoid y z → (Q y ↔ Q z) := by
    intro y z h
    induction h with
    | rel y z h =>
      rcases h with rfl | ⟨hs, rfl⟩
      · exact ⟨hflip y, fun h => P.flipGap_flipGap y ▸ hflip _ h⟩
      · exact ⟨hmate y, fun h => hs.stripMate.2 ▸ hmate _ h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact fun y hy =>
    have hQ := (key x y hy).1 ⟨hx, h₀, h₁⟩
    (isStrip_of_seg_mem hV hQ.1 hQ.2.1 hQ.2.2).1

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

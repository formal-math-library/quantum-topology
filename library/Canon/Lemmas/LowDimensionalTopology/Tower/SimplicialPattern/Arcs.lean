/-
Disjoint arcs in a complex whose regions are triangles.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Mathlib.Data.Fintype.Fin

/-!
# Arcs in triangles

In a complex whose regions have three darts, arcs that join different darts of a region and are
disjoint lie round its corners.  They are given by the number of arcs round the tail of every
dart in its region, the two numbers at the ends of a dart adding up to the number of its points.

## Main definitions

* `PatternedComplex.triangleArc`: the arcs with given numbers round the corners.

## Main results

* `PatternedComplex.isArcSystem_triangleArc`: they are disjoint and join different darts.
* `PatternedComplex.triangleArc_reversePoint`: numbers that agree across the gluing give arcs
  that do.
* `PatternedComplex.exists_eq_triangleArc`: there are no other such arcs.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {count r : Fin C.size → ℕ}
  (h3 : ∀ d, C.next (C.next (C.next d)) = d) (hr : ∀ d, count d = r d + r (C.next d))
include h3 hr

/-- The other end of an arc round a corner of a triangle. -/
def triangleArcFun (p : Point count) : Point count :=
  if h : p.2.1 < r p.1 then
    ⟨C.next (C.next p.1), ⟨count (C.next (C.next p.1)) - 1 - p.2.1, by
      have h₁ := hr (C.next (C.next p.1)); rw [h3] at h₁; omega⟩⟩
  else ⟨C.next p.1, ⟨count p.1 - 1 - p.2.1, by
      have h₁ := hr p.1; have h₂ := hr (C.next p.1); have := p.2.2; omega⟩⟩

/-- An arc round a corner is seen alike from both its ends. -/
theorem triangleArcFun_triangleArcFun (p : Point count) :
    triangleArcFun h3 hr (triangleArcFun h3 hr p) = p := by
  obtain ⟨d, i⟩ := p
  have h₀ := hr d
  have h₂ := hr (C.next (C.next d))
  rw [h3] at h₂
  have hi := i.2
  by_cases h : i.1 < r d
  · have e : triangleArcFun h3 hr ⟨d, i⟩ =
        ⟨C.next (C.next d), ⟨count (C.next (C.next d)) - 1 - i.1, by omega⟩⟩ := dif_pos h
    rw [e, triangleArcFun, dif_neg (by simp only; omega)]
    exact Point.ext_val (h3 d) (by simp only; omega)
  · have e : triangleArcFun h3 hr ⟨d, i⟩ = ⟨C.next d, ⟨count d - 1 - i.1, by
        have := hr (C.next d); omega⟩⟩ := dif_neg h
    rw [e, triangleArcFun, dif_pos (by simp only; omega)]
    exact Point.ext_val (h3 d) (by simp only [h3]; omega)

/-- The arcs round the corners of triangles with given numbers. -/
def triangleArc : Perm (Point count) :=
  Involutive.toPerm _ (triangleArcFun_triangleArcFun h3 hr)

/-- An arc round the tail of a dart. -/
theorem triangleArc_of_lt {p : Point count} (h : p.2.1 < r p.1) :
    (triangleArc h3 hr p).1 = C.next (C.next p.1) ∧
      (triangleArc h3 hr p).2.1 = count (C.next (C.next p.1)) - 1 - p.2.1 := by
  rw [show triangleArc h3 hr p = ⟨C.next (C.next p.1), ⟨_, _⟩⟩ from dif_pos h]
  exact ⟨rfl, rfl⟩

/-- An arc round the head of a dart. -/
theorem triangleArc_of_le {p : Point count} (h : r p.1 ≤ p.2.1) :
    (triangleArc h3 hr p).1 = C.next p.1 ∧
      (triangleArc h3 hr p).2.1 = count p.1 - 1 - p.2.1 := by
  rw [show triangleArc h3 hr p = ⟨C.next p.1, ⟨_, _⟩⟩ from dif_neg (not_lt.2 h)]
  exact ⟨rfl, rfl⟩

variable (hne : ∀ d, C.next d ≠ d)
include hne

omit hr in
/-- The darts of a triangle are at the distances zero, one and two. -/
theorem dartDist_next (d : Fin C.size) :
    dartDist d (C.next d) = 1 ∧ dartDist d (C.next (C.next d)) = 2 ∧
      ∀ e, C.SameRegion d e → e = d ∨ e = C.next d ∨ e = C.next (C.next d) := by
  have hp : minimalPeriod C.next d = 3 := minimalPeriod_eq_prime (h3 d) (hne d)
  have key : ∀ k < 3, dartDist d (C.next^[k] d) = k := fun k hk => by
    have hs : C.SameRegion d (C.next^[k] d) := ⟨k, by simp [← Perm.coe_pow]⟩
    obtain ⟨hlt, he⟩ := dartDist_spec hs
    exact iterate_injOn_Iio_minimalPeriod hlt (show k < minimalPeriod C.next d by omega) he
  refine ⟨key 1 (by omega), key 2 (by omega), fun e he => ?_⟩
  obtain ⟨hlt, h⟩ := dartDist_spec he
  rw [hp] at hlt
  generalize dartDist d e = k at hlt h
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]

/-- **The arcs round the corners are disjoint and join different darts.** -/
theorem isArcSystem_triangleArc : IsArcSystem (triangleArc h3 hr) where
  arc_arc := triangleArcFun_triangleArcFun h3 hr
  sameRegion p := by
    rcases lt_or_ge p.2.1 (r p.1) with h | h
    · rw [(triangleArc_of_lt h3 hr h).1]; exact ⟨2, rfl⟩
    · rw [(triangleArc_of_le h3 hr h).1]; exact ⟨1, rfl⟩
  dart_ne p := by
    rcases lt_or_ge p.2.1 (r p.1) with h | h
    · rw [(triangleArc_of_lt h3 hr h).1]
      exact fun e => hne p.1 (by conv_rhs => rw [← h3 p.1, e])
    · rw [(triangleArc_of_le h3 hr h).1]
      exact hne p.1
  between p q hb := by
    obtain ⟨d, i⟩ := p
    obtain ⟨hd1, hd2, hd⟩ := dartDist_next h3 hne d
    have hsame : C.SameRegion d q.1 := hb.sameRegion
    have o1 : rimOffset count d 1 = count d + 1 := by simp [rimOffset]
    have o2 : rimOffset count d 2 = count d + 1 + (count (C.next d) + 1) := by
      simp [rimOffset, Finset.sum_range_succ]
    have h₀ := hr d
    have h₁ := hr (C.next d)
    have h₂ := hr (C.next (C.next d))
    rw [h3] at h₂
    have harc : ∀ x : Point count, C.SameRegion d x.1 →
        C.SameRegion d (triangleArc h3 hr x).1 := fun x hx => by
      refine hx.trans ?_
      rcases lt_or_ge x.2.1 (r x.1) with h | h
      · rw [(triangleArc_of_lt h3 hr h).1]; exact ⟨2, rfl⟩
      · rw [(triangleArc_of_le h3 hr h).1]; exact ⟨1, rfl⟩
    have posd : ∀ x : Point count, x.1 = d → rimPos d x = x.2.1 + 1 := fun x e => by
      simp only [rimPos, e, dartDist_self, rimOffset_zero, Nat.zero_add]
    have pos1 : ∀ x : Point count, x.1 = C.next d →
        rimPos d x = count d + 1 + (x.2.1 + 1) := fun x e => by
      simp only [rimPos, e, hd1, o1]
    have pos2 : ∀ x : Point count, x.1 = C.next (C.next d) →
        rimPos d x = count d + 1 + (count (C.next d) + 1) + (x.2.1 + 1) := fun x e => by
      simp only [rimPos, e, hd2, o2]
    have hp₀ : C.SameRegion d (⟨d, i⟩ : Point count).1 := Perm.SameCycle.refl _ _
    rw [between_place_iff hp₀ (harc _ hp₀) hsame] at hb
    rw [between_place_iff hp₀ (harc _ hp₀) (harc _ hsame)]
    have hp : rimPos d (⟨d, i⟩ : Point count) = i.1 + 1 := posd _ rfl
    have hi := i.2
    have hap : i.1 < r d ∧ rimPos d (triangleArc h3 hr ⟨d, i⟩) =
          count d + 1 + (count (C.next d) + 1) + (count (C.next (C.next d)) - 1 - i.1 + 1) ∨
        r d ≤ i.1 ∧ rimPos d (triangleArc h3 hr ⟨d, i⟩) =
          count d + 1 + (count d - 1 - i.1 + 1) := by
      rcases lt_or_ge i.1 (r d) with h | h
      · obtain ⟨e, v⟩ := triangleArc_of_lt h3 hr (p := ⟨d, i⟩) h
        exact Or.inl ⟨h, by rw [pos2 _ e, v]⟩
      · obtain ⟨e, v⟩ := triangleArc_of_le h3 hr (p := ⟨d, i⟩) h
        exact Or.inr ⟨h, by rw [pos1 _ e, v]⟩
    obtain ⟨d', j⟩ := q
    have hj := j.2
    rcases hd _ hsame with e | e | e <;> simp only at e <;> subst e
    · have hq := posd ⟨d', j⟩ rfl
      simp only at hq
      rcases lt_or_ge j.1 (r d') with k | k
      · obtain ⟨eb, vb⟩ := triangleArc_of_lt h3 hr (p := ⟨d', j⟩) k
        rw [pos2 _ eb, vb]
        dsimp only
        omega
      · obtain ⟨eb, vb⟩ := triangleArc_of_le h3 hr (p := ⟨d', j⟩) k
        rw [pos1 _ eb, vb]
        dsimp only
        omega
    · have hq := pos1 ⟨_, j⟩ rfl
      simp only at hq
      rcases lt_or_ge j.1 (r (C.next d)) with k | k
      · obtain ⟨eb, vb⟩ := triangleArc_of_lt h3 hr (p := ⟨C.next d, j⟩) k
        simp only [h3] at eb vb
        rw [posd _ eb, vb]
        omega
      · obtain ⟨eb, vb⟩ := triangleArc_of_le h3 hr (p := ⟨C.next d, j⟩) k
        rw [pos2 _ eb, vb]
        dsimp only
        omega
    · have hq := pos2 ⟨_, j⟩ rfl
      simp only at hq
      rcases lt_or_ge j.1 (r (C.next (C.next d))) with k | k
      · obtain ⟨eb, vb⟩ := triangleArc_of_lt h3 hr (p := ⟨C.next (C.next d), j⟩) k
        simp only [h3] at eb vb
        rw [pos1 _ eb, vb]
        omega
      · obtain ⟨eb, vb⟩ := triangleArc_of_le h3 hr (p := ⟨C.next (C.next d), j⟩) k
        simp only [h3] at eb
        rw [posd _ eb, vb]
        dsimp only
        omega

omit hne in
/-- **Numbers that agree across the gluing give arcs that do.** -/
theorem triangleArc_reversePoint (hc : ∀ d, count (C.glue d) = count d)
    (hglue : ∀ d, C.kind d = .glued → r (C.glue d) = r (C.next d)) (p : Point count) :
    triangleArc h3 hr (reversePoint C.glue C.glue_glue hc p) =
      reversePoint C.glue C.glue_glue hc (triangleArc h3 hr p) := by
  obtain ⟨d, i⟩ := p
  have hkind : C.kind (C.next d) = C.kind d ∧ C.kind (C.next (C.next d)) = C.kind d := by
    simp only [next_apply, C.kind_next, and_self]
  by_cases hk : C.kind d = .glued
  · have hne' : ∀ e, C.kind e = .glued → C.glue e ≠ e := fun e he => (C.glue_ne_iff e).2 he
    have hfst : ∀ x : Point count, (reversePoint C.glue C.glue_glue hc x).1 = C.glue x.1 :=
      fun x => fst_reversePoint _ _ _ x
    have hval : ∀ x : Point count, C.kind x.1 = .glued →
        (reversePoint C.glue C.glue_glue hc x).2.1 = count x.1 - 1 - x.2.1 :=
      fun x hx => val_reversePoint _ _ (hne' _ hx)
    have hnext : ∀ e, C.kind e = .glued → C.next (C.glue (C.next e)) = C.glue e := fun e he => by
      simp only [next_apply, C.next_glue_next _ he]
    have g₁ : C.next (C.glue d) = C.glue (C.next (C.next d)) := by
      conv_lhs => rw [← h3 d]
      exact hnext _ (hkind.2.trans hk)
    have g₂ : C.next (C.next (C.glue d)) = C.glue (C.next d) := by
      rw [g₁, hnext _ (hkind.1.trans hk)]
    have h₀ := hr d
    have h₂ := hr (C.next (C.next d))
    rw [h3] at h₂
    have hi := i.2
    have hR := hglue d hk
    rcases lt_or_ge i.1 (r d) with h | h
    · obtain ⟨e₁, v₁⟩ := triangleArc_of_lt h3 hr (p := ⟨d, i⟩) h
      simp only at e₁ v₁
      obtain ⟨e₂, v₂⟩ := triangleArc_of_le h3 hr
        (p := reversePoint C.glue C.glue_glue hc ⟨d, i⟩)
        (by
          have e := congrArg r (hfst ⟨d, i⟩)
          have := hval ⟨d, i⟩ hk
          simp only at e this
          omega)
      refine Point.ext_val (by rw [e₂, hfst, hfst, e₁, g₁]) ?_
      rw [v₂, hval _ hk, hfst, hval _ (by rw [e₁]; exact hkind.2.trans hk), v₁, e₁, hc]
      simp only
      omega
    · obtain ⟨e₁, v₁⟩ := triangleArc_of_le h3 hr (p := ⟨d, i⟩) h
      simp only at e₁ v₁
      obtain ⟨e₂, v₂⟩ := triangleArc_of_lt h3 hr
        (p := reversePoint C.glue C.glue_glue hc ⟨d, i⟩)
        (by
          have e := congrArg r (hfst ⟨d, i⟩)
          have := hval ⟨d, i⟩ hk
          simp only at e this
          omega)
      refine Point.ext_val (by rw [e₂, hfst, hfst, e₁, g₂]) ?_
      rw [v₂, hval _ hk, hfst, hval _ (by rw [e₁]; exact hkind.1.trans hk), v₁, e₁]
      simp only [g₂, hc]
  · rw [reversePoint_apply_of_eq (C.glue_eq_self hk),
      reversePoint_apply_of_eq (C.glue_eq_self ?_)]
    rcases lt_or_ge i.1 (r d) with h | h
    · rw [(triangleArc_of_lt h3 hr (p := ⟨d, i⟩) h).1, hkind.2]; exact hk
    · rw [(triangleArc_of_le h3 hr (p := ⟨d, i⟩) h).1, hkind.1]; exact hk

omit hr in
/-- **Disjoint arcs that join different darts of triangles lie round their corners.** -/
theorem exists_eq_triangleArc {a : Perm (Point count)} (ha : IsArcSystem a) :
    ∃ (s : Fin C.size → ℕ) (hs : ∀ d, count d = s d + s (C.next d)), a = triangleArc h3 hs := by
  classical
  let s : Fin C.size → ℕ := fun d => arcNumber a d (C.next (C.next d))
  have hcases : ∀ p : Point count, (a p).1 = C.next (C.next p.1) ∨ (a p).1 = C.next p.1 :=
    fun p => by
    rcases (dartDist_next h3 hne p.1).2.2 _ (ha.sameRegion p) with e | e | e
    exacts [absurd e (ha.dart_ne p), Or.inr e, Or.inl e]
  have hne2 : ∀ d, C.next (C.next d) ≠ C.next d := fun d e => hne _ e
  have hcomm : ∀ d e, arcNumber a d e = arcNumber a e d := fun d e => by
    refine Finset.card_bij (fun i hi => ⟨(a ⟨d, i⟩).2.1, by
        have h := (Finset.mem_filter.1 hi).2
        simpa only [h] using (a ⟨d, i⟩).2.2⟩) (fun i hi => ?_) (fun i hi j hj e' => ?_)
      fun m hm => ?_
    · have h : (a ⟨d, i⟩).1 = e := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [show (⟨e, _⟩ : Point count) = a ⟨d, i⟩ from Point.ext_val h.symm rfl, ha.arc_arc]
    · have h₁ : (a ⟨d, i⟩).1 = e := (Finset.mem_filter.1 hi).2
      have h₂ : (a ⟨d, j⟩).1 = e := (Finset.mem_filter.1 hj).2
      exact eq_of_heq (Sigma.mk.inj (a.injective (Point.ext_val (h₁.trans h₂.symm)
        (Fin.ext_iff.1 e')))).2
    · have h : (a ⟨e, m⟩).1 = d := (Finset.mem_filter.1 hm).2
      have e' : a ⟨e, m⟩ = ⟨d, ⟨(a ⟨e, m⟩).2.1, h ▸ (a ⟨e, m⟩).2.2⟩⟩ := Point.ext_val h rfl
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← e', ha.arc_arc]⟩,
        Fin.ext (congrArg (fun x : Point count => x.2.1)
        (show a ⟨d, _⟩ = ⟨e, m⟩ by rw [← e', ha.arc_arc]))⟩
  have hs : ∀ d, count d = s d + s (C.next d) := fun d => by
    show _ = _ + arcNumber a (C.next d) (C.next (C.next (C.next d)))
    rw [h3, hcomm (C.next d) d]
    show count d = arcNumber a d _ + arcNumber a d _
    rw [arcNumber, arcNumber, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun i _ e e' => hne2 d (e.symm.trans e')), ← Finset.filter_or,
      Finset.filter_true_of_mem fun i _ => hcases ⟨d, i⟩, Finset.card_univ, Fintype.card_fin]
  refine ⟨s, hs, Equiv.ext fun p => ha.eq_of_arcNumber (isArcSystem_triangleArc h3 hs hne) p
    fun e _ f => ?_⟩
  have hT : ∀ x : Point count, (triangleArc h3 hs x).1 = C.next (C.next x.1) ↔
      x.2.1 < s x.1 := fun x => ⟨fun h => not_le.1 fun h' =>
        hne2 x.1 (h.symm.trans (triangleArc_of_le h3 hs h').1), fun h =>
        (triangleArc_of_lt h3 hs h).1⟩
  have hfilt : arcNumber (triangleArc h3 hs) e (C.next (C.next e)) = s e := by
    rw [arcNumber]
    calc _ = (Finset.univ.filter fun i : Fin (count e) => i.1 < s e).card :=
          congrArg Finset.card (Finset.filter_congr fun i _ => hT ⟨e, i⟩)
      _ = s e := by
          rw [Fin.card_filter_val_lt]; have := hs e; omega
  by_cases h₂ : f = C.next (C.next e)
  · subst h₂; exact hfilt.symm
  by_cases h₁ : f = C.next e
  · subst h₁
    have key : ∀ {b : Perm (Point count)}, IsArcSystem b →
        arcNumber b e (C.next (C.next e)) + arcNumber b e (C.next e) = count e := fun {b} hb => by
      rw [arcNumber, arcNumber, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.2 fun i _ e₁ e₂ => hne2 e (e₁.symm.trans e₂)), ← Finset.filter_or,
        Finset.filter_true_of_mem fun i _ => ?_, Finset.card_univ, Fintype.card_fin]
      rcases (dartDist_next h3 hne e).2.2 _ (hb.sameRegion ⟨e, i⟩) with e' | e' | e'
      exacts [absurd e' (hb.dart_ne ⟨e, i⟩), Or.inr e', Or.inl e']
    have k₁ := key ha
    have k₂ := key (isArcSystem_triangleArc h3 hs hne)
    have hse : arcNumber a e (C.next (C.next e)) = s e := rfl
    omega
  have zero : ∀ {b : Perm (Point count)}, IsArcSystem b → arcNumber b e f = 0 := fun {b} hb => by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ e' => ?_)
    rcases (dartDist_next h3 hne e).2.2 _ (hb.sameRegion ⟨e, i⟩) with e'' | e'' | e''
    exacts [hb.dart_ne ⟨e, i⟩ e'', h₁ (e'.symm.trans e''), h₂ (e'.symm.trans e'')]
  rw [zero ha, zero (isArcSystem_triangleArc h3 hs hne)]

end NormalSurfaces.Knottedness.PatternedComplex

/-
Heights of parallel sheets in a part of a patterned complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeGaps

/-!
# Sheets from a height

A sheet height of a pattern is a height on all gaps, seen alike from both sides of the edges, along
which the arcs in glued regions are parentheses and whose sublevels in the lakes are connected. The
surface is then a stack of sheets, one for each level. In a glued region a gap above a level carries
the value at the point where the rim first falls to the level, and these values are seen alike from
the two glued regions.

## Main definitions

* `PatternedComplex.Pattern.IsSheetHeight`.
* `PatternedComplex.Pattern.sheetLevel`, `PatternedComplex.Pattern.highGap`.
* `PatternedComplex.Pattern.fallValue`: the value at the fall of a gap.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} (Q : C.Pattern)

/-- A height of parallel sheets: seen alike from both sides of each edge, with arcs between gaps of
equal height in lakes and parentheses in glued regions, none at caps, a valley along each bridge,
and connected sublevels in the lakes. -/
structure IsSheetHeight (g : Place Q.count → ℤ) : Prop where
  /-- A height along the rims. -/
  height : IsHeight g
  /-- No gap is below the base. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- The two sides of an edge see one height. -/
  flip : ∀ x, g (Q.reverseGap C.flip Q.count_flip x) = g x
  /-- Glued regions see one height. -/
  glue : ∀ x : Place Q.count, C.kind x.1 = .glued →
    g (Q.reverseGap C.glue Q.count_glue x) = g x
  /-- Arcs in lakes join gaps of one height. -/
  lake_arc : ∀ p, C.kind p.1 = .lake → g (Q.arc p).place = g p.before
  /-- Arcs in glued regions are parentheses. -/
  glued_arc : ∀ p, C.kind p.1 = .glued → Q.arc p = height.arcFun p
  /-- Caps are at the base. -/
  cap : ∀ x : Place Q.count, C.kind x.1 = .cap → g x = 0
  /-- Along a bridge the height goes down to the base and up again. -/
  bridge : ∀ d, (∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued) →
    ∃ i : ℕ, i ≤ Q.count d ∧ ∀ j : Fin (Q.count d + 1), g ⟨d, j⟩ = |(j : ℤ) - i|
  /-- Sublevels in the lakes are connected, by steps across edges, round faces and along rims. -/
  low : ∀ (k : ℤ) (x y : Place Q.count), C.kind x.1 = .lake → C.kind y.1 = .lake → g x ≤ k →
    g y ≤ k → Relation.EqvGen (fun a b : Place Q.count => C.kind a.1 = .lake ∧
      C.kind b.1 = .lake ∧ g a ≤ k ∧ g b ≤ k ∧
        (b = Q.mateGap a ∨ b = Q.nextGap a ∨ b = succPlace Q.count a)) x y

/-- The gap before a point seen from the other side is after it there. -/
theorem flipGap_before (p : Point Q.count) : Q.flipGap p.before = (Q.flipPoint p).place := by
  refine Place.ext_val (Q.fst_flipPoint p).symm ?_
  have := p.2.2
  have := Q.val_flipPoint p
  show Q.count p.1 - p.2.1 = _
  simp only [Point.place, Fin.val_succ]
  omega

/-- The gap before a point seen from the glued region is after it there. -/
theorem glueGap_before {p : Point Q.count} (hp : C.kind p.1 = .glued) :
    Q.glueGap p.before = (Q.gluePoint p).place := by
  refine Place.ext_val (Q.fst_gluePoint p).symm ?_
  have := p.2.2
  have := Q.val_gluePoint hp
  show Q.count p.1 - p.2.1 = _
  simp only [Point.place, Fin.val_succ]
  omega

/-- The gap seen from the glued region is the next place, seen from there. -/
theorem glueGap_eq_reversePlace {x : Place Q.count} (hx : C.kind x.1 = .glued) :
    Q.glueGap x = reversePlace Q.count_glue (succPlace Q.count x) := by
  by_cases hlt : x.2.1 < Q.count x.1
  · rw [succPlace, dif_pos hlt, reversePlace_of_ne_zero (Nat.add_one_ne_zero _)]
    refine Place.ext_val rfl ?_
    show Q.count x.1 - x.2.1 = Q.count x.1 + 1 - (x.2.1 + 1)
    omega
  · rw [succPlace, dif_neg hlt, reversePlace_of_eq_zero rfl]
    refine Place.ext_val ?_ (show Q.count x.1 - x.2.1 = 0 by omega)
    show C.glue x.1 = C.next (C.glue (C.next x.1))
    exact (C.next_glue_next _ hx).symm

variable {Q}

/-- The level of the sheet at a point: the lower of its two heights. -/
def sheetLevel (g : Place Q.count → ℤ) (p : Point Q.count) : ℤ :=
  min (g p.before) (g p.place)

/-- The higher of the two gaps at a point. -/
def highGap (g : Place Q.count → ℤ) (p : Point Q.count) : Place Q.count :=
  if g p.before < g p.place then p.place else p.before

open scoped Classical in
/-- The value at the point where the rim first falls from a gap to a level, zero when none. -/
noncomputable def fallValue (g : Place Q.count → ℤ) (j : ℤ) (Γ : Point Q.count → ZMod 2)
    (x : Place Q.count) : ZMod 2 :=
  if hq : ∃ q, IsHeight.IsFall g x j q then Γ hq.choose else 0

namespace IsSheetHeight

variable {g : Place Q.count → ℤ} (h : Q.IsSheetHeight g)
include h

/-- An arc joins gaps of the same two heights. -/
theorem apply_arc (p : Point Q.count) :
    g (Q.arc p).place = g p.before ∧ g (Q.arc p).before = g p.place := by
  cases hk : C.kind p.1 with
  | glued => rw [h.glued_arc p hk]; exact h.height.apply_arc_place p
  | cap => exact absurd p.2.2 (by simp [Q.count_eq_zero_of_cap _ hk])
  | lake =>
    refine ⟨h.lake_arc p hk, ?_⟩
    have := h.lake_arc (Q.arc p) ((C.kind_eq_of_sameRegion (Q.sameRegion_arc p)).trans hk)
    rwa [Q.arc_arc, eq_comm] at this

/-- The flipped point has the two heights exchanged. -/
theorem apply_flipPoint (p : Point Q.count) :
    g (Q.flipPoint p).place = g p.before ∧ g (Q.flipPoint p).before = g p.place := by
  refine ⟨Q.flipGap_before p ▸ h.flip p.before, ?_⟩
  have := h.flip (Q.flipPoint p).before
  rw [show Q.reverseGap C.flip Q.count_flip (Q.flipPoint p).before = _ from
    Q.flipGap_before _, Q.flipPoint_flipPoint] at this
  exact this.symm

/-- A glued point seen from the other region has the two heights exchanged. -/
theorem apply_gluePoint {p : Point Q.count} (hp : C.kind p.1 = .glued) :
    g (Q.gluePoint p).place = g p.before ∧ g (Q.gluePoint p).before = g p.place := by
  have hp' : C.kind (Q.gluePoint p).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hp]
  refine ⟨Q.glueGap_before hp ▸ h.glue p.before hp, ?_⟩
  have := h.glue (Q.gluePoint p).before hp'
  rw [show Q.reverseGap C.glue Q.count_glue (Q.gluePoint p).before = _ from
    Q.glueGap_before hp', Q.gluePoint_gluePoint] at this
  exact this.symm

/-- The level of a point is seen from the end of its arc and from all its sides. -/
theorem sheetLevel_eq (p : Point Q.count) :
    sheetLevel g (Q.arc p) = sheetLevel g p ∧ sheetLevel g (Q.flipPoint p) = sheetLevel g p ∧
      sheetLevel g (Q.gluePoint p) = sheetLevel g p := by
  obtain ⟨a₁, a₂⟩ := h.apply_arc p
  obtain ⟨f₁, f₂⟩ := h.apply_flipPoint p
  refine ⟨by rw [sheetLevel, a₁, a₂, min_comm]; rfl, by rw [sheetLevel, f₁, f₂, min_comm]; rfl, ?_⟩
  by_cases hp : C.kind p.1 = .glued
  · obtain ⟨g₁, g₂⟩ := h.apply_gluePoint hp
    rw [sheetLevel, g₁, g₂, min_comm]
    rfl
  · rw [Q.gluePoint_eq_self hp]

/-- The higher gap of a point is seen from the other side of its edge. -/
theorem flipGap_highGap (p : Point Q.count) :
    Q.flipGap (highGap g p) = highGap g (Q.flipPoint p) := by
  obtain ⟨f₁, f₂⟩ := h.apply_flipPoint p
  have := h.height.step p
  simp only [highGap, f₁, f₂]
  split_ifs <;> try omega
  · rw [← Q.flipPoint_flipPoint p, ← Q.flipGap_before, Q.flipGap_flipGap, Q.flipPoint_flipPoint]
  · exact Q.flipGap_before p

/-- The higher gap of a glued point is seen from the other region. -/
theorem glueGap_highGap {p : Point Q.count} (hp : C.kind p.1 = .glued) :
    Q.glueGap (highGap g p) = highGap g (Q.gluePoint p) := by
  obtain ⟨g₁, g₂⟩ := h.apply_gluePoint hp
  have hp' : C.kind (Q.gluePoint p).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hp]
  have := h.height.step p
  simp only [highGap, g₁, g₂]
  split_ifs <;> try omega
  · rw [← Q.gluePoint_gluePoint p, ← Q.glueGap_before hp', Q.glueGap_glueGap,
      Q.gluePoint_gluePoint]
  · exact Q.glueGap_before hp

variable {j : ℤ} {Γ : Point Q.count → ZMod 2}

omit h in
/-- The value at a known fall. -/
theorem fallValue_eq {x : Place Q.count} {q : Point Q.count} (hq : IsHeight.IsFall g x j q) :
    fallValue g j Γ x = Γ q := by
  have he : ∃ q, IsHeight.IsFall g x j q := ⟨q, hq⟩
  rw [fallValue, dif_pos he, IsHeight.isFall_unique he.choose_spec hq]

omit h in
/-- A gap that is not above the level has no value. -/
theorem fallValue_of_le {x : Place Q.count} (hx : g x ≤ j) : fallValue g j Γ x = 0 := by
  refine dif_neg fun ⟨q, n, _, habove, _⟩ => ?_
  have := habove 0 (Nat.zero_le _)
  simp at this
  omega

omit h in
/-- Gaps above the level next along a rim have one value. -/
theorem fallValue_succPlace {x : Place Q.count} (hx : j < g x)
    (hs : j < g (succPlace Q.count x)) :
    fallValue g j Γ (succPlace Q.count x) = fallValue g j Γ x := by
  have iff : ∀ q, IsHeight.IsFall g (succPlace Q.count x) j q ↔ IsHeight.IsFall g x j q := by
    refine fun q => ⟨IsHeight.IsFall.prepend (m := 1) rfl fun i hi => ?_, ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      exacts [hx, hs]
    · rintro ⟨_ | n, hn, habove, hle⟩
      · rw [show x = q.before from hn, succPlace_before] at hs
        omega
      · exact ⟨n, hn, fun i hi => habove (i + 1) (by omega), hle⟩
  by_cases he : ∃ q, IsHeight.IsFall g x j q
  · obtain ⟨q, hq⟩ := he
    rw [fallValue_eq hq, fallValue_eq ((iff q).2 hq)]
  · rw [fallValue, fallValue, dif_neg he, dif_neg fun ⟨q, hq⟩ => he ⟨q, (iff q).1 hq⟩]

/-- The two gaps at a corner have one value. -/
theorem fallValue_corner (d : Fin C.size) :
    fallValue g j Γ ⟨C.next d, 0⟩ = fallValue g j Γ ⟨d, Fin.last _⟩ := by
  have e : succPlace Q.count ⟨d, Fin.last _⟩ = ⟨C.next d, 0⟩ := dif_neg (by simp)
  rcases le_or_gt (g ⟨d, Fin.last _⟩) j with hle | hlt
  · rw [fallValue_of_le hle, fallValue_of_le (by rw [h.height.corner]; exact hle)]
  · rw [← e, fallValue_succPlace hlt (by rw [e, h.height.corner]; exact hlt)]

omit h in
/-- What is kept from gaps above a level to the next is kept up to the fall. -/
theorem eq_before_of_isFall {β : Type*} {v : Place Q.count → β}
    (hv : ∀ x, j < g x → j < g (succPlace Q.count x) → C.kind x.1 = .glued →
      v (succPlace Q.count x) = v x)
    {x : Place Q.count} {q : Point Q.count} (hx : C.kind x.1 = .glued)
    (hq : IsHeight.IsFall g x j q) : v q.before = v x := by
  obtain ⟨n, hn, habove, -⟩ := hq
  rw [← hn]
  clear hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ := habove (n + 1) le_rfl
    rw [iterate_succ_apply'] at h₁ ⊢
    rw [hv _ (habove n (by omega)) h₁
      ((C.kind_eq_of_sameRegion (sameRegion_iterate_succPlace x n)).trans hx),
      ih fun i hi => habove i (by omega)]

variable (hΓ : ∀ p, Γ (Q.arc p) = Γ p)
include hΓ

/-- The values beside a glued point: that of the point at the level, none otherwise. -/
theorem fallValue_add {p : Point Q.count} (hp : C.kind p.1 = .glued) :
    fallValue g j Γ p.before + fallValue g j Γ p.place =
      if sheetLevel g p = j then Γ p else 0 := by
  have hstep := h.height.step p
  have hlev : sheetLevel g p = min (g p.before) (g p.place) := rfl
  by_cases hl : sheetLevel g p = j
  · rw [if_pos hl]
    by_cases hu : IsHeight.IsUp g p
    · have hv := h.height.of_isUp hu
      have hb : g p.before = j := by omega
      obtain ⟨q, hq⟩ := h.height.exists_isFall_of_isUp hu
      rw [fallValue_of_le hb.le, zero_add]
      rw [← hΓ p, h.glued_arc p hp, h.height.arcFun_of_isUp hu hq]
      exact fallValue_eq (hb ▸ hq)
    · have hv := h.height.of_not_isUp hu
      rw [fallValue_of_le (x := p.place) (by omega), add_zero]
      refine fallValue_eq ⟨0, rfl, fun i hi => ?_, by omega⟩
      rw [Nat.le_zero.1 hi, iterate_zero, id]
      omega
  · rw [if_neg hl]
    rcases le_or_gt (g p.before) j with hle | hlt
    · rw [fallValue_of_le hle, fallValue_of_le (x := p.place) (by omega), add_zero]
    · have e := fallValue_succPlace (Γ := Γ) hlt (by rw [succPlace_before]; omega)
      rw [succPlace_before] at e
      rw [e, CharTwo.add_self_eq_zero]

variable (hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p)
include hΓg

/-- **Glued regions see one value.** -/
theorem fallValue_glueGap {x : Place Q.count} (hx : C.kind x.1 = .glued) :
    fallValue g j Γ (Q.glueGap x) = fallValue g j Γ x := by
  have hkg : ∀ {y : Place Q.count}, C.kind y.1 = .glued → C.kind (Q.glueGap y).1 = .glued :=
    fun hy => (C.kind_glue _).trans hy
  have key : ∀ {y : Place Q.count}, C.kind y.1 = .glued → ∀ {q},
      IsHeight.IsFall g y j q → fallValue g j Γ (Q.glueGap y) = Γ q := by
    intro y hy q hq
    have hkq : C.kind q.1 = .glued :=
      (C.kind_eq_of_sameRegion (IsHeight.IsFall.sameRegion hq)).trans hy
    obtain ⟨hv₁, hv₂, -⟩ := h.height.apply_fall hq
    rw [← eq_before_of_isFall (v := fun z => fallValue g j Γ (Q.glueGap z)) (fun z hz hsz hkz => ?_)
      hy hq]
    · show fallValue g j Γ (Q.glueGap q.before) = _
      have := h.fallValue_add (j := j) hΓ (p := Q.gluePoint q)
        (by rw [fst_gluePoint, C.kind_glue, hkq])
      rw [fallValue_of_le (x := (Q.gluePoint q).before) (by rw [(h.apply_gluePoint hkq).2]; omega),
        zero_add, if_pos (by rw [(h.sheetLevel_eq q).2.2, sheetLevel]; omega), hΓg] at this
      rw [Q.glueGap_before hkq, this]
    · have hks : C.kind (succPlace Q.count z).1 = .glued :=
        (C.kind_eq_of_sameRegion (sameRegion_succPlace z)).trans hkz
      have e : succPlace Q.count (Q.glueGap (succPlace Q.count z)) = Q.glueGap z := by
        rw [Q.glueGap_eq_reversePlace hks, succPlace_reversePlace_succPlace hks,
          ← Q.glueGap_eq_reversePlace hkz]
      have h₁ : j < g (Q.glueGap (succPlace Q.count z)) := by
        rw [show g (Q.glueGap _) = _ from h.glue _ hks]; exact hsz
      have h₂ := fallValue_succPlace (Γ := Γ) h₁ (by
        rw [e, show g (Q.glueGap _) = _ from h.glue _ hkz]; exact hz)
      rw [e] at h₂
      exact h₂.symm
  by_cases he : ∃ q, IsHeight.IsFall g x j q
  · obtain ⟨q, hq⟩ := he
    rw [key hx hq, fallValue_eq hq]
  · have h0 : fallValue g j Γ x = 0 := dif_neg he
    by_cases hr : ∃ r, IsHeight.IsFall g (Q.glueGap x) j r
    · obtain ⟨r, hr⟩ := hr
      have := key (hkg hx) hr
      rw [Q.glueGap_glueGap, h0] at this
      rw [fallValue_eq hr, h0, ← this]
    · rw [h0]; exact dif_neg hr

end IsSheetHeight

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

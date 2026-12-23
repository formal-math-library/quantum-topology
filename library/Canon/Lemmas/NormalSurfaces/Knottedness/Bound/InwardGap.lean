/-
Gaps into which both neighbouring sheets point.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Strip

/-!
# Inward gaps of a two-sided surface

A gap between neighbouring points is inward when the dart crosses the surface upwards just below
it and downwards just above it: both sheets turn their upper sides to it. Seen from the other end of
the edge, from the glued region or across a strip it is inward again, so the inward gaps fall into
components along edges and strips. The pattern itself, its arcs never returning, is a carrier with
one curve for each of its curves; weights on it take or repeat single curves.

## Main definitions

* `PatternedComplex.Pattern.IsInwardGap`: both neighbours point into the gap.
* `PatternedComplex.Pattern.inwardSetoid`: one component of inward gaps.
* `PatternedComplex.Pattern.selfCarrier`: a normal pattern as a carrier.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)

/-- The gap lies between two points of one dart, upwards at the first and downwards at the
second. -/
def IsInwardGap (x : Place P.count) : Prop :=
  ∃ p q : Point P.count, p.place = x ∧ P.gapBefore q = x ∧ s p = true ∧ s q = false

/-- One step along a component of inward gaps: round the edge, or across a strip. -/
def IsInwardStep (x y : Place P.count) : Prop :=
  P.IsInwardGap s x ∧ (y = P.flipGap x ∨ (C.kind x.1 = .glued ∧ y = P.glueGap x) ∨
    (P.IsStrip x ∧ y = P.stripMate x))

/-- The components of inward gaps. -/
def inwardSetoid : Setoid (Place P.count) :=
  Relation.EqvGen.setoid (P.IsInwardStep s)

variable {P s}

/-- Reversing along a moved dart turns a gap and its two neighbours round. -/
theorem reverseGap_neighbours {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d}
    (hc : ∀ d, P.count (f d) = P.count d) {p q : Point P.count} {x : Place P.count}
    (hp : p.place = x) (hq : P.gapBefore q = x) (hx : f x.1 ≠ x.1) :
    (reversePoint f hf hc q).place = P.reverseGap f hc x ∧
      P.gapBefore (reversePoint f hf hc p) = P.reverseGap f hc x := by
  subst hp
  obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 hq
  simp only [Point.place, Fin.val_succ] at h1 h2 hx ⊢
  have hcq : P.count q.1 = P.count p.1 := congrArg P.count h1
  have hqlt := q.2.2
  have hplt := p.2.2
  constructor
  · refine Place.ext_val ?_ ?_
    · simp only [reverseGap, fst_reversePoint, h1]
    · simp only [reverseGap, Fin.val_succ, val_reversePoint hf hc (show f q.1 ≠ q.1 by rwa [h1])]
      omega
  · refine Place.ext_val ?_ ?_
    · simp only [reverseGap, gapBefore, fst_reversePoint]
    · simp only [reverseGap, gapBefore, Fin.val_castSucc, Fin.val_succ,
        val_reversePoint hf hc hx]
      omega

/-- An inward gap seen from the other end of its edge. -/
theorem IsInwardGap.flipGap (hs : P.IsCoorientation s) {x : Place P.count}
    (h : P.IsInwardGap s x) : P.IsInwardGap s (P.flipGap x) := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := h
  obtain ⟨e1, e2⟩ := reverseGap_neighbours P.count_flip hp hq (C.flip_ne _)
  exact ⟨P.flipPoint q, P.flipPoint p, e1, e2, by rw [hs.flip, h2]; rfl, by rw [hs.flip, h1]; rfl⟩

/-- An inward gap seen from the glued region. -/
theorem IsInwardGap.glueGap (hs : P.IsCoorientation s) {x : Place P.count}
    (h : P.IsInwardGap s x) (hx : C.kind x.1 = .glued) : P.IsInwardGap s (P.glueGap x) := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := h
  obtain ⟨e1, e2⟩ := reverseGap_neighbours P.count_glue hp hq ((C.glue_ne_iff _).2 hx)
  have hkp : C.kind p.1 = .glued := by
    rw [show p.1 = x.1 from congrArg Sigma.fst hp, hx]
  have hkq : C.kind q.1 = .glued := by rw [((P.gapBefore_eq_iff).1 hq).1, hx]
  exact ⟨P.gluePoint q, P.gluePoint p, e1, e2, by rw [hs.glue q hkq, h2]; rfl,
    by rw [hs.glue p hkp, h1]; rfl⟩

/-- An inward gap seen across a strip. -/
theorem IsInwardGap.stripMate (hs : P.IsCoorientation s) {x : Place P.count}
    (h : P.IsInwardGap s x) (hx : P.IsStrip x) : P.IsInwardGap s (P.stripMate x) := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := h
  obtain ⟨p', q', hp', hq', hd, hn⟩ := hx
  obtain rfl : p' = p := by
    have he : p'.place = p.place := hp'.trans hp.symm
    refine Point.ext_val (congrArg (fun y : Place P.count => y.1) he) ?_
    have := congrArg (fun y : Place P.count => (y.2 : ℕ)) he
    simpa [Point.place] using this
  obtain rfl : q' = q := by
    obtain ⟨a, b⟩ := (P.gapBefore_eq_iff).1 hq
    obtain ⟨c, d⟩ := (P.gapBefore_eq_iff).1 hq'
    exact Point.ext_val (c.trans a.symm) (d.trans b.symm)
  refine ⟨P.arc q', P.arc p', (stripMate_eq hq').symm, ?_, by rw [hs.arc, h2]; rfl,
    by rw [hs.arc, h1]; rfl⟩
  rw [stripMate_eq hq']
  refine Place.ext_val hd.symm ?_
  simp only [gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ]
  omega

/-- All gaps of a component are inward if one is. -/
theorem IsInwardGap.of_inwardSetoid (hs : P.IsCoorientation s) {x y : Place P.count}
    (hxy : P.inwardSetoid s x y) : P.IsInwardGap s x ↔ P.IsInwardGap s y := by
  induction hxy with
  | rel x y h =>
    obtain ⟨hx, rfl | ⟨hk, rfl⟩ | ⟨hst, rfl⟩⟩ := h
    · exact iff_of_true hx (hx.flipGap hs)
    · exact iff_of_true hx (hx.glueGap hs hk)
    · exact iff_of_true hx (hx.stripMate hs hst)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (P)

/-- A pattern whose arcs join different darts, as a carrier with each of its curves. -/
def selfCarrier (h : IsArcSystem P.arc) : C.Carrier where
  count := P.count
  count_flip := P.count_flip
  count_eq_zero_of_cap := P.count_eq_zero_of_cap
  arc := P.arc
  isArcSystem := h

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

/-
Strips between neighbouring arcs of a surface, and the gaps of parallel cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Strips and parallel gaps

A gap between two neighbouring points of an edge is a strip in a region when the arcs at the two
points end at neighbouring points of one edge again, so that the piece of the region between the
arcs is a quadrilateral. A gap is parallel when all gaps of its cell of the cut complex are strips:
that cell then lies between two parallel discs of the surface. The parallel gaps, identified along
strips, flips and the gluing, make up the parallelity bundle between the sheets of the surface.

## Main definitions

* `PatternedComplex.Pattern.IsStrip`, `PatternedComplex.Pattern.stripMate`: the strips.
* `PatternedComplex.Pattern.IsParallelGap`: the gaps of parallel cells.
* `PatternedComplex.Pattern.IsBundleStep`, `PatternedComplex.Pattern.bundleSetoid`: the gaps of
  one component of the bundle.

## Main results

* `IsStrip.stripMate`, `IsStrip.glueGap`: strips are carried along arcs and along the gluing.
* `IsParallelGap.flipGap`, `IsParallelGap.stripMate`: parallel gaps make whole cells.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} (P : C.Pattern)

/-- The gap lies between two neighbouring points whose arcs end at neighbouring points of one
edge. -/
def IsStrip (x : Place P.count) : Prop :=
  ∃ p q : Point P.count, p.place = x ∧ P.gapBefore q = x ∧
    (P.arc q).1 = (P.arc p).1 ∧ (P.arc q).2.1 + 1 = (P.arc p).2.1

/-- The gap across a strip: just after the other end of the arc at the point that follows. -/
def stripMate (x : Place P.count) : Place P.count :=
  if h : x.2.1 < P.count x.1 then (P.arc ⟨x.1, ⟨x.2.1, h⟩⟩).place else x

/-- The gap seen from the other region of its cell. -/
def flipGap (x : Place P.count) : Place P.count :=
  P.reverseGap C.flip P.count_flip x

/-- The gap seen from the glued region. -/
def glueGap (x : Place P.count) : Place P.count :=
  P.reverseGap C.glue P.count_glue x

/-- The flip of a gap lies on the flipped dart. -/
@[simp]
theorem fst_flipGap (x : Place P.count) : (P.flipGap x).1 = C.flip x.1 :=
  rfl

/-- The glued gap lies on the glued dart. -/
@[simp]
theorem fst_glueGap (x : Place P.count) : (P.glueGap x).1 = C.glue x.1 :=
  rfl

/-- Two flips give the gap back. -/
theorem flipGap_flipGap (x : Place P.count) : P.flipGap (P.flipGap x) = x :=
  P.reverseGap_reverseGap C.flip_flip P.count_flip x

/-- Two gluings give the gap back. -/
theorem glueGap_glueGap (x : Place P.count) : P.glueGap (P.glueGap x) = x :=
  P.reverseGap_reverseGap C.glue_glue P.count_glue x

/-- Seen from the other region the gap after a point is the gap before its flip. -/
theorem flipGap_place {p : Point P.count} :
    P.flipGap p.place = P.gapBefore (P.flipPoint p) := by
  have := p.2.2
  refine Place.ext_val (by simp [gapBefore, Point.place]) ?_
  simp only [flipGap, reverseGap, gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ,
    val_flipPoint]
  omega

/-- Seen from the other region the gap before a point is the gap after its flip. -/
theorem flipGap_gapBefore (p : Point P.count) :
    P.flipGap (P.gapBefore p) = (P.flipPoint p).place := by
  rw [← P.flipGap_flipGap (P.flipPoint p).place, flipGap_place, P.flipPoint_flipPoint]

/-- Seen from the glued region the gap before a point is the gap after its partner. -/
theorem glueGap_gapBefore {p : Point P.count} (h : C.kind p.1 = .glued) :
    P.glueGap (P.gapBefore p) = (P.gluePoint p).place := by
  refine Place.ext_val (P.fst_gluePoint p).symm ?_
  have := p.2.2
  simp only [glueGap, reverseGap, gapBefore, Point.place, Fin.val_succ, Fin.val_castSucc,
    P.val_gluePoint h]
  omega

/-- The gap before a point, spelt out. -/
theorem gapBefore_eq_iff {q : Point P.count} {x : Place P.count} :
    P.gapBefore q = x ↔ q.1 = x.1 ∧ q.2.1 = x.2.1 :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Place.ext_val h.1 h.2⟩

variable {P}

/-- Across a strip lies the gap after the arc at its second point. -/
theorem stripMate_eq {x : Place P.count} {q : Point P.count} (hq : P.gapBefore q = x) :
    P.stripMate x = (P.arc q).place := by
  subst hq
  have h : ((P.gapBefore q).2 : ℕ) < P.count (P.gapBefore q).1 := q.2.2
  rw [stripMate, dif_pos h]
  rfl

/-- Across a strip lies a strip, and across it the first again. -/
theorem IsStrip.stripMate {x : Place P.count} (h : P.IsStrip x) :
    P.IsStrip (P.stripMate x) ∧ P.stripMate (P.stripMate x) = x := by
  obtain ⟨p, q, hp, hq, hd, hn⟩ := h
  rw [stripMate_eq hq]
  have h₁ : P.gapBefore (P.arc p) = (P.arc q).place :=
    Place.ext_val hd.symm (by
      simp only [gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ]; omega)
  refine ⟨⟨P.arc q, P.arc p, rfl, h₁, ?_, ?_⟩, ?_⟩
  · rw [P.arc_arc, P.arc_arc, ((P.gapBefore_eq_iff).1 hq).1]
    exact congrArg Sigma.fst hp
  · rw [P.arc_arc, P.arc_arc]
    have := ((P.gapBefore_eq_iff).1 hq).2
    have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
    simp only [Point.place, Fin.val_succ] at this
    omega
  · rw [stripMate_eq h₁, P.arc_arc, hp]

/-- The glued gap of a strip in a glued region is a strip. -/
theorem IsStrip.glueGap {x : Place P.count} (h : P.IsStrip x) (hk : C.kind x.1 = .glued) :
    P.IsStrip (P.glueGap x) := by
  obtain ⟨p, q, hp, hq, hd, hn⟩ := h
  have hq' := (P.gapBefore_eq_iff).1 hq
  have hp₁ : p.1 = x.1 := congrArg Sigma.fst hp
  have hp₂ : p.2.1 + 1 = x.2.1 := by
    have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
    simpa [Point.place] using this
  have hkp : C.kind p.1 = .glued := by rw [hp₁, hk]
  have hkq : C.kind q.1 = .glued := by rw [hq'.1, hk]
  have hkap : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hkp
  have hkaq : C.kind (P.arc q).1 = .glued := (P.kind_arc q).trans hkq
  refine ⟨P.gluePoint q, P.gluePoint p, ?_, (P.gapBefore_eq_iff).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Place.ext_val (by simp [Point.place, hq'.1]) ?_
    have := q.2.2
    have : P.count q.1 = P.count x.1 := by rw [hq'.1]
    simp only [Point.place, Pattern.glueGap, reverseGap, Fin.val_succ, P.val_gluePoint hkq]
    omega
  · simp [hp₁]
  · have := p.2.2
    have : P.count p.1 = P.count x.1 := by rw [hp₁]
    simp only [Pattern.glueGap, reverseGap, P.val_gluePoint hkp]
    omega
  · rw [P.arc_gluePoint, P.arc_gluePoint, fst_gluePoint, fst_gluePoint, hd]
  · rw [P.arc_gluePoint, P.arc_gluePoint, P.val_gluePoint hkap, P.val_gluePoint hkaq]
    have := (P.arc p).2.2
    have : P.count (P.arc q).1 = P.count (P.arc p).1 := by rw [hd]
    omega

variable (P)

/-- The gaps of one cell of the cut complex, as far as strips lead. -/
def gapChainSetoid : Setoid (Place P.count) :=
  Relation.EqvGen.setoid fun x y => y = P.flipGap x ∨ (P.IsStrip x ∧ y = P.stripMate x)

/-- All gaps of the cell are strips: the cell lies between two parallel discs. -/
def IsParallelGap (x : Place P.count) : Prop :=
  ∀ y, P.gapChainSetoid x y → P.IsStrip y

/-- Neighbours in the bundle: across an edge within a cell, across a strip, or across the gluing
of two parallel cells. -/
def IsBundleStep (x y : Place P.count) : Prop :=
  P.IsParallelGap x ∧ P.IsParallelGap y ∧
    (y = P.flipGap x ∨ y = P.stripMate x ∨ (C.kind x.1 = .glued ∧ y = P.glueGap x))

/-- The gaps of one component of the parallelity bundle. -/
def bundleSetoid : Setoid (Place P.count) :=
  Relation.EqvGen.setoid P.IsBundleStep

variable {P}

/-- A parallel gap is a strip. -/
theorem IsParallelGap.isStrip {x : Place P.count} (h : P.IsParallelGap x) : P.IsStrip x :=
  h x (P.gapChainSetoid.refl' x)

/-- The gaps of one cell are parallel together. -/
theorem IsParallelGap.of_chain {x y : Place P.count} (h : P.IsParallelGap x)
    (hxy : P.gapChainSetoid x y) : P.IsParallelGap y :=
  fun z hz => h z (P.gapChainSetoid.trans' hxy hz)

/-- The flipped gap of a parallel gap is parallel. -/
theorem IsParallelGap.flipGap {x : Place P.count} (h : P.IsParallelGap x) :
    P.IsParallelGap (P.flipGap x) :=
  h.of_chain (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-- The gap across a parallel strip is parallel. -/
theorem IsParallelGap.stripMate {x : Place P.count} (h : P.IsParallelGap x) :
    P.IsParallelGap (P.stripMate x) :=
  h.of_chain (Relation.EqvGen.rel _ _ (Or.inr ⟨h.isStrip, rfl⟩))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

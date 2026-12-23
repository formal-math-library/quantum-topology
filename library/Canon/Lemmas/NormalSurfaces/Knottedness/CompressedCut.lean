/-
The cut complex evaluated from a compressed surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Strip
import Canon.Lemmas.NormalSurfaces.Knottedness.Table

/-!
# Evaluating a cut from bundles of arcs

A surface with very many points is handed over as the numbers of points on the darts and a list of
bundles: runs of points on one dart whose arcs lead in reversed order to a run on another dart.
The darts of the cut complex are then named by short codes, and its maps, kinds and marks, and
the strips, are computed on codes from the table of the complex alone.

## Main definitions

* `Knottedness.CompressedPattern`: the table, the numbers of points and the bundles.
* `Knottedness.CutCode` and the maps `CompressedPattern.nextCode`, `flipCode`, `glueCode`,
  `kindCode`, `markCode`, `isStripCode` on codes.
* `PatternedComplex.Pattern.IsCompressedBy`: a surface is described by such data.

## Main results

* `IsCompressedBy.nextCode_code` and the like: the maps on codes are those of the cut complex.
* `IsCompressedBy.isStripCode_iff`: the test of strips.
-/

namespace NormalSurfaces.Knottedness

/-- A run of arcs: from `width` points on `dart` starting at `first` to as many on `dart'`
starting at `first'`, in reversed order. -/
abbrev ArcBundle : Type := ℕ × ℕ × ℕ × ℕ × ℕ

namespace ArcBundle

variable (b : ArcBundle)

/-- The dart of the first run. -/
def dart : ℕ := b.1

/-- The first point of the first run. -/
def first : ℕ := b.2.1

/-- The dart of the second run. -/
def dart' : ℕ := b.2.2.1

/-- The first point of the second run. -/
def first' : ℕ := b.2.2.2.1

/-- The number of arcs. -/
def width : ℕ := b.2.2.2.2

/-- Whether a point lies on the first run. -/
def covers (d i : ℕ) : Bool :=
  decide (b.dart = d) && decide (b.first ≤ i) && decide (i < b.first + b.width)

end ArcBundle

/-- A surface given by its numbers of points and its bundles, with the table of its complex. -/
abbrev CompressedPattern : Type := DartTable × List ℕ × List ArcBundle

/-- Codes of darts of a cut complex: `0` for segments, `1` for arcs seen in the old region and `2`
for arcs seen in the new lake, with the old dart and the number on it. -/
abbrev CutCode : Type := Fin 3 × ℕ × ℕ

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The table of the complex. -/
def table : DartTable := m.1

/-- The number of points on a dart. -/
def countAt (d : ℕ) : ℕ := m.2.1.getD d 0

/-- The other end of the arc at a point, read from the bundles. -/
def arcAt (d i : ℕ) : ℕ × ℕ :=
  ((m.2.2.find? fun b => b.covers d i).map
    fun b => (b.dart', b.first' + b.width - 1 - (i - b.first))).getD (d, i)

/-- The next dart along a rim of the cut complex. -/
def nextCode (a : CutCode) : CutCode :=
  if a.1 = 0 then
    if a.2.2 < m.countAt a.2.1 then (1, a.2.1, a.2.2) else (0, m.table.nextAt a.2.1, 0)
  else if a.1 = 1 then
    (0, (m.arcAt a.2.1 a.2.2).1, (m.arcAt a.2.1 a.2.2).2 + 1)
  else
    (2, m.arcAt (m.table.flipAt a.2.1) (m.countAt a.2.1 - 1 - a.2.2))

/-- The same edge of a cell of the cut complex from the other end. -/
def flipCode (a : CutCode) : CutCode :=
  if a.1 = 0 then (0, m.table.flipAt a.2.1, m.countAt a.2.1 - a.2.2)
  else if a.1 = 1 then (2, a.2) else (1, a.2)

/-- The next dart at a tail of the cut complex. -/
def rotCode (a : CutCode) : CutCode :=
  m.nextCode (m.flipCode a)

/-- The dart in the glued region. -/
def glueCode (a : CutCode) : CutCode :=
  if a.1 = 0 then
    if m.table.kindAt a.2.1 = 0 then (0, m.table.glueAt a.2.1, m.countAt a.2.1 - a.2.2) else a
  else if a.1 = 1 then
    if m.table.kindAt a.2.1 = 0 then
      (1, m.table.glueAt (m.arcAt a.2.1 a.2.2).1,
        m.countAt (m.arcAt a.2.1 a.2.2).1 - 1 - (m.arcAt a.2.1 a.2.2).2)
    else a
  else a

/-- The code of the kind of a dart of the cut complex. -/
def kindCode (a : CutCode) : Fin 3 :=
  if a.1 = 2 then 1 else m.table.kindAt a.2.1

/-- The mark of a dart of the cut complex. -/
def markCode (a : CutCode) : Bool :=
  if a.1 = 0 then m.table.markAt a.2.1 else decide (m.table.kindAt a.2.1 = 1)

/-- Whether the gap `i` of the dart `d` is a strip. -/
def isStripCode (d i : ℕ) : Bool :=
  decide (0 < i) && decide (i < m.countAt d) &&
    decide ((m.arcAt d i).1 = (m.arcAt d (i - 1)).1) &&
    decide ((m.arcAt d i).2 + 1 = (m.arcAt d (i - 1)).2)

end CompressedPattern

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- The code of a dart of the cut complex. -/
def code : P.CutDart → CutCode
  | .seg x => (0, x.1, x.2)
  | .along p => (1, p.1, p.2)
  | .beside p => (2, p.1, p.2)

/-- Different darts have different codes. -/
theorem code_injective : Function.Injective P.code := by
  rintro (x | p | p) (y | q | q) h <;> simp only [code, Prod.mk.injEq] at h <;>
    first
      | exact congrArg CutDart.seg (Place.ext_val (Fin.ext h.2.1) h.2.2)
      | exact congrArg CutDart.along (Point.ext_val (Fin.ext h.2.1) h.2.2)
      | exact congrArg CutDart.beside (Point.ext_val (Fin.ext h.2.1) h.2.2)
      | exact absurd h.1 (by decide)

/-- The surface is the one that the data describe. -/
structure IsCompressedBy (m : CompressedPattern) : Prop where
  /-- The table is that of the complex. -/
  table_eq : m.table = C.table
  /-- The numbers of points are those of the surface. -/
  count_eq : ∀ d : Fin C.size, m.countAt d = P.count d
  /-- Every point is on a bundle. -/
  covered : ∀ p : Point P.count, ∃ b ∈ m.2.2, b.covers p.1 p.2 = true
  /-- The arcs of a bundle lead where it says. -/
  arc_eq : ∀ b ∈ m.2.2, ∀ p : Point P.count, b.covers p.1 p.2 = true →
    ((P.arc p).1 : ℕ) = b.dart' ∧
      ((P.arc p).2 : ℕ) = b.first' + b.width - 1 - (p.2 - b.first)

namespace IsCompressedBy

variable {P} {m : CompressedPattern} (h : P.IsCompressedBy m)
include h

/-- The bundles give the other ends of arcs. -/
theorem arcAt_eq (p : Point P.count) :
    m.arcAt p.1 p.2 = (((P.arc p).1 : ℕ), ((P.arc p).2 : ℕ)) := by
  obtain ⟨b, hb, hc⟩ := h.covered p
  have hs : (m.2.2.find? fun b => b.covers p.1 p.2).isSome := by
    rw [List.find?_isSome]
    exact ⟨b, hb, hc⟩
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hs
  have h₁ := List.find?_some hb'
  have h₂ := h.arc_eq b' (List.mem_of_find?_eq_some hb') p h₁
  simp [CompressedPattern.arcAt, hb', h₂.1, h₂.2]

/-- The flipped dart of the table. -/
theorem flipAt_eq (d : Fin C.size) : m.table.flipAt d = C.flip d := by
  rw [h.table_eq, flipAt_table]

/-- The glued dart of the table. -/
theorem glueAt_eq (d : Fin C.size) : m.table.glueAt d = C.glue d := by
  rw [h.table_eq, glueAt_table]

/-- A dart is of a glued region when its code says so. -/
theorem kindAt_eq_zero_iff (d : Fin C.size) : m.table.kindAt d = 0 ↔ C.kind d = .glued := by
  rw [h.table_eq, kindAt_table]
  cases C.kind d <;> decide

/-- A dart is of a lake when its code says so. -/
theorem kindAt_eq_one_iff (d : Fin C.size) : m.table.kindAt d = 1 ↔ C.kind d = .lake := by
  rw [h.table_eq, kindAt_table]
  cases C.kind d <;> decide

/-- The maps on codes follow the rims of the cut complex. -/
theorem nextCode_code (u : P.CutDart) : m.nextCode (P.code u) = P.code (P.cutNext u) := by
  rcases u with x | p | p
  · simp only [CompressedPattern.nextCode, code, ↓reduceIte, h.count_eq, cutNext]
    by_cases hx : x.2.1 < P.count x.1
    · simp [hx]
    · simp [hx, h.table_eq]
  · simp only [CompressedPattern.nextCode, code, cutNext, h.arcAt_eq]
    simp [Point.place]
  · have e : m.arcAt (m.table.flipAt p.1) (m.countAt p.1 - 1 - p.2) =
        (((P.arc (P.flipPoint p)).1 : ℕ), ((P.arc (P.flipPoint p)).2 : ℕ)) := by
      rw [← h.arcAt_eq, P.val_flipPoint, P.fst_flipPoint, h.flipAt_eq, h.count_eq]
    simp only [CompressedPattern.nextCode, code, cutNext]
    simp [e]

/-- The flip on codes is that of the cut complex. -/
theorem flipCode_code (u : P.CutDart) : m.flipCode (P.code u) = P.code (P.cutFlip u) := by
  rcases u with x | p | p
  · simp [CompressedPattern.flipCode, code, cutFlip, h.count_eq, h.flipAt_eq]
  · simp [CompressedPattern.flipCode, code, cutFlip]
  · simp [CompressedPattern.flipCode, code, cutFlip]

/-- The rotation on codes is that of the cut complex. -/
theorem rotCode_code (u : P.CutDart) :
    m.rotCode (P.code u) = P.code (P.cutNext (P.cutFlip u)) := by
  rw [CompressedPattern.rotCode, h.flipCode_code, h.nextCode_code]

/-- The gluing on codes is that of the cut complex. -/
theorem glueCode_code (u : P.CutDart) : m.glueCode (P.code u) = P.code (P.cutGlue u) := by
  rcases u with x | p | p
  · simp only [CompressedPattern.glueCode, code, ↓reduceIte, h.kindAt_eq_zero_iff, cutGlue]
    by_cases hk : C.kind x.1 = .glued
    · simp [hk, h.count_eq, h.glueAt_eq]
    · simp [hk]
  · simp only [CompressedPattern.glueCode, code, h.arcAt_eq, h.kindAt_eq_zero_iff, cutGlue]
    by_cases hk : C.kind p.1 = .glued
    · have hv := P.val_gluePoint (p := P.arc p) ((P.kind_arc p).trans hk)
      simp [hk, h.count_eq, h.glueAt_eq, hv]
    · simp [hk]
  · simp [CompressedPattern.glueCode, code, cutGlue]

/-- The kinds on codes are those of the cut complex. -/
theorem kindCode_code (u : P.CutDart) : m.kindCode (P.code u) = (P.cutKind u).code := by
  rcases u with x | p | p
  · simp [CompressedPattern.kindCode, code, cutKind, h.table_eq]
  · simp [CompressedPattern.kindCode, code, cutKind, h.table_eq]
  · simp [CompressedPattern.kindCode, code, cutKind, RegionKind.code]

/-- The marks on codes are those of the cut complex. -/
theorem markCode_code (u : P.CutDart) : m.markCode (P.code u) = P.cutMark u := by
  rcases u with x | p | p
  · simp [CompressedPattern.markCode, code, cutMark, h.table_eq]
  · simp [CompressedPattern.markCode, code, cutMark, h.kindAt_eq_one_iff]
  · simp [CompressedPattern.markCode, code, cutMark, h.kindAt_eq_one_iff]

/-- The test of strips on codes. -/
theorem isStripCode_iff (x : Place P.count) :
    m.isStripCode x.1 x.2 = true ↔ P.IsStrip x := by
  simp only [CompressedPattern.isStripCode, Bool.and_eq_true, decide_eq_true_eq, h.count_eq]
  constructor
  · rintro ⟨⟨⟨h0, hlt⟩, hd⟩, hn⟩
    obtain ⟨p, hp⟩ : ∃ p : Point P.count, p.place = x := by
      refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
      simp only [Point.place, Fin.val_succ]
      omega
    let q : Point P.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
    have hp₁ : p.1 = x.1 := congrArg Sigma.fst hp
    have hp₂ : p.2.1 + 1 = x.2.1 := by
      have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
      simpa [Point.place] using this
    have e : (x.2 : ℕ) - 1 = p.2.1 := by omega
    have ep : m.arcAt x.1 p.2 = (((P.arc p).1 : ℕ), ((P.arc p).2 : ℕ)) := by
      rw [← h.arcAt_eq p, show (p.1 : ℕ) = x.1 from congrArg Fin.val hp₁]
    have eq : m.arcAt x.1 x.2 = (((P.arc q).1 : ℕ), ((P.arc q).2 : ℕ)) := h.arcAt_eq q
    rw [e, ep, eq] at hd hn
    exact ⟨p, q, hp, (P.gapBefore_eq_iff).2 ⟨rfl, rfl⟩, Fin.ext hd, hn⟩
  · rintro ⟨p, q, hp, hq, hd, hn⟩
    subst hp
    have hq' := (P.gapBefore_eq_iff).1 hq
    have hq₁ : q.1 = p.1 := hq'.1
    have hq₂ : q.2.1 = p.2.1 + 1 := by simpa [Point.place] using hq'.2
    have := q.2.2
    have : P.count q.1 = P.count p.1 := by rw [hq₁]
    have ep := h.arcAt_eq p
    have eq : m.arcAt p.1 (p.2.1 + 1) = (((P.arc q).1 : ℕ), ((P.arc q).2 : ℕ)) := by
      rw [← h.arcAt_eq q, ← hq₂, show (p.1 : ℕ) = q.1 from congrArg Fin.val hq₁.symm]
    simp only [Point.place, Fin.val_succ, Nat.add_sub_cancel, ep, eq]
    exact ⟨⟨⟨Nat.succ_pos _, by omega⟩, congrArg Fin.val hd⟩, hn⟩

end IsCompressedBy

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness

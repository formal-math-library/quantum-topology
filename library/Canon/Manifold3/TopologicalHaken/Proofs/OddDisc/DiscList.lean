/-
The search for an odd spanning disc on lists of tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList
import Canon.Lemmas.NormalSurface.Gluing.EdgeSearch
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Lemmas.NormalSurfaces.Haken.CoverList
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.BoundaryList

/-!
# The search for odd discs

A list `ts` holds tetrahedra as increasing lists of four labels below `N`, and a list `l` holds
seven coordinates for each: the four corners, then the pairs of the least corner with the second,
the third and the last.  The search asks for values of the edges mod two that add up on the sides
and for bounded coordinates that match, have one kind of quadrilateral in each tetrahedron, Euler
number one, an odd number of points on the edges dual to the values, and are no sum of two.

## Main definitions

* `NormalSurfaces.Haken.isOddDiscList`, `NormalSurfaces.Haken.hasOddDiscList`.

## Main results

* `NormalSurfaces.Haken.primrec_hasOddDiscList`: the search is primitive recursive.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable (N : ℕ) (ts : List (List ℕ)) (s l : List ℕ)

/-- The label `v` is in the member `i`. -/
def hasLabel (i v : ℕ) : Bool := decide ((ts.getD i []).idxOf v < (ts.getD i []).length)

/-- Some member has the two labels. -/
def hasEdge (u v : ℕ) : Bool := anyBelow ts.length fun i => hasLabel ts i u && hasLabel ts i v

/-- The number of members with three labels. -/
def coverCount (u v w : ℕ) : ℕ :=
  sumBelow ts.length fun i =>
    bif hasLabel ts i u && (hasLabel ts i v && hasLabel ts i w) then 1 else 0

/-- The corners that the part `j` cuts off. -/
def partCorners (j : ℕ) : List ℕ := [[0], [1], [2], [3], [0, 1], [0, 2], [0, 3]].getD j []

/-- The label `v` is cut off by the part `j` of the member `i`. -/
def inPart (i j v : ℕ) : Bool := (partCorners j).any fun p => cornerLabel ts i p == v

/-- The coordinate of the part `j` of the member `i`. -/
def discEntry (i j : ℕ) : ℕ := l.getD (7 * i + j) 0

/-- The discs of the member `i` between two of its labels. -/
def crossCount (i u v : ℕ) : ℕ :=
  sumBelow 7 fun j => bif inPart ts i j u == inPart ts i j v then 0 else discEntry l i j

/-- The arcs of the member `i` round the label `a` on the face with the labels `a`, `b`, `d`. -/
def cornerCount (i a b d : ℕ) : ℕ :=
  sumBelow 7 fun j =>
    bif inPart ts i j b == inPart ts i j d && !(inPart ts i j a == inPart ts i j b) then
      discEntry l i j else 0

/-- At the corners `p`, `q`, `r` of the member `i` the arcs agree with those of the member `k`. -/
def isMatchedAt (i k p q r : ℕ) : Bool :=
  (p == q || (p == r || q == r)) ||
    (!(hasLabel ts k (cornerLabel ts i p) &&
        (hasLabel ts k (cornerLabel ts i q) && hasLabel ts k (cornerLabel ts i r))) ||
      cornerCount ts l i (cornerLabel ts i p) (cornerLabel ts i q) (cornerLabel ts i r) ==
        cornerCount ts l k (cornerLabel ts i p) (cornerLabel ts i q) (cornerLabel ts i r))

/-- The coordinates match across the faces. -/
def isMatchedList : Bool :=
  allBelow ts.length fun i => allBelow ts.length fun k => allBelow 4 fun p => allBelow 4 fun q =>
    allBelow 4 fun r => isMatchedAt ts l i k p q r

/-- Each member has one kind of quadrilateral. -/
def isQuadList : Bool :=
  allBelow ts.length fun i => allBelow 3 fun j => allBelow 3 fun k =>
    j == k || (discEntry l i (4 + j) == 0 || discEntry l i (4 + k) == 0)

/-- The coordinates are admissible. -/
def isAdmissibleList : Bool := isMatchedList ts l && isQuadList ts l

/-- The points on an edge. -/
def pointCount (u v : ℕ) : ℕ :=
  ((List.range ts.length).map fun i =>
    bif hasLabel ts i u && hasLabel ts i v then crossCount ts l i u v else 0).foldr max 0

/-- The sum over the edges. -/
def edgeSum (f : ℕ → ℕ → ℕ) : ℕ :=
  sumBelow N fun u => sumBelow N fun v => bif decide (u < v) && hasEdge ts u v then f u v else 0

/-- The triangles at an edge. -/
def triangleCount (u v : ℕ) : ℕ :=
  sumBelow N fun w =>
    bif !(w == u) && (!(w == v) && decide (0 < coverCount ts u v w)) then 1 else 0

/-- The total, over the sides at an edge `u < v`, of the value from the least label of the side to
`u`. If `u` is that label, this is the value of the pair `(u, u)`, which is even when the values add
up on the side: see `capTotal_eq`. -/
def capTotal (u v : ℕ) : ℕ :=
  sumBelow N fun w =>
    bif !(w == u) && (!(w == v) && coverCount ts u v w == 1) then edgeBit N s (min u w) u else 0

/-- The total of all coordinates. -/
def discTotal : ℕ := sumBelow (7 * ts.length) fun k => l.getD k 0

/-- The Euler number is one: twice the points and twice the discs exceed twice the arcs by two. -/
def isEulerOne : Bool :=
  2 * edgeSum N ts (pointCount ts l) + 2 * discTotal ts l ==
    edgeSum N ts (fun u v => pointCount ts l u v * triangleCount N ts u v) + 2

/-- The points on the edges of odd total are odd in number. -/
def hasOddCap : Bool :=
  edgeSum N ts (fun u v => bif capTotal N ts s u v % 2 == 1 then pointCount ts l u v else 0) % 2
    == 1

/-- What is left of the coordinates when `a` is taken away. -/
def restList (a : List ℕ) : List ℕ :=
  (List.range (7 * ts.length)).map fun k => l.getD k 0 - a.getD k 0

/-- The coordinates `a` are no proper summand. -/
def isTrivialSummand (a : List ℕ) : Bool :=
  !(allBelow (7 * ts.length) fun k => decide (a.getD k 0 ≤ l.getD k 0)) ||
    (!(isAdmissibleList ts a && isAdmissibleList ts (restList ts l a)) ||
      ((allBelow (7 * ts.length) fun k => a.getD k 0 == 0) ||
        allBelow (7 * ts.length) fun k => (restList ts l a).getD k 0 == 0))

/-- The coordinates are no sum of two. -/
def hasNoSplitting : Bool :=
  (boxList (7 * ts.length) (discTotal ts l)).all (isTrivialSummand ts l)

/-- The coordinates are those of a connected disc which is odd on the values. -/
def isOddDiscList : Bool :=
  isAdmissibleList ts l && (isEulerOne N ts l && (hasOddCap N ts s l && hasNoSplitting ts l))

/-- The values add up on every side. -/
def isSideBits : Bool :=
  allBelow N fun a => allBelow N fun b => allBelow N fun d =>
    !(decide (a < b) && (decide (b < d) && coverCount ts a b d == 1)) ||
      isSideCocycle N s [a, b, d]

/-- The coordinates leave no point on the given edges. -/
def isOffList (z : List (ℕ × ℕ)) : Bool :=
  z.all fun p => !(decide (p.1 < N) && decide (p.2 < N)) ||
    (p.1 == p.2 || pointCount ts l p.1 p.2 == 0)

/-- Some values add up on the sides and some bounded coordinates give a disc odd on them that
leaves the given edges free. -/
def hasOddDiscList (z : List (ℕ × ℕ)) : Bool :=
  (boxList (N * N) 1).any fun s => isSideBits N ts s &&
    (boxList (7 * ts.length) (2 ^ (7 * ts.length))).any fun l =>
      isOddDiscList N ts s l && isOffList N ts l z

section Values

variable {N : ℕ} {ts : List (List ℕ)} {s : List ℕ} {u v w : ℕ}

/-- The value of a pair `(u, u)` is even when the values add up on a side that begins with `u`. -/
theorem edgeBit_self (h : isSideCocycle N s [u, v, w] = true) : edgeBit N s u u = 0 := by
  have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 ((allBelow_iff _ _).1 h 0 (by decide)) 0
    (by decide)) 0 (by decide)
  simp only [List.getD_cons_zero, beq_iff_eq] at this
  rw [edgeBit]
  omega

/-- When the values add up on the sides, only the sides with a label below `u` count at an edge
`u < v`: on the others the value is that of the pair `(u, u)`, which is even. -/
theorem capTotal_eq (hs : isSideBits N ts s = true) (huv : u < v) (hv : v < N) :
    capTotal N ts s u v = sumBelow N fun w =>
      bif decide (w < u) && coverCount ts u v w == 1 then edgeBit N s w u else 0 := by
  have hside : ∀ a < N, ∀ b < N, ∀ d < N, a < b → b < d → coverCount ts a b d = 1 →
      edgeBit N s a a = 0 := fun a ha b hb d hd hab hbd hc => by
    have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 ((allBelow_iff _ _).1 hs a ha) b hb) d hd
    exact edgeBit_self (by simpa [hab, hbd, hc] using this)
  have hswap : ∀ w, coverCount ts u w v = coverCount ts u v w := fun w => by
    simp only [coverCount, Bool.and_comm (hasLabel ts _ w)]
  rw [capTotal, sumBelow_eq, sumBelow_eq]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw := Finset.mem_range.1 hw
  by_cases hc : coverCount ts u v w = 1
  · rcases lt_trichotomy w u with h | rfl | h
    · simp [h, beq_eq_false_iff_ne.2 h.ne, beq_eq_false_iff_ne.2 (h.trans huv).ne, h.le]
    · simp
    · rcases lt_trichotomy w v with h' | rfl | h'
      · simp [hc, h.le, h.not_gt, hside u (huv.trans hv) w hw v hv h h' ((hswap w).trans hc)]
      · simp [h.not_gt]
      · simp [hc, h.le, h.not_gt, hside u (huv.trans hv) v hv w hw huv h' hc]
  · simp [beq_eq_false_iff_ne.2 hc]

end Values

section Primrec

variable {N : ℕ} {ts : List (List ℕ)} {s l : List ℕ}
variable {α : Type*} [Primcodable α] {fN i j k u v w : α → ℕ} {fts : α → List (List ℕ)}
  {fs fl : α → List ℕ}

/-- Membership of a label is primitive recursive. -/
theorem primrec_hasLabel (hts : Primrec fts) (hi : Primrec i) (hv : Primrec v) :
    Primrec fun x => hasLabel (fts x) (i x) (v x) :=
  have hl : Primrec fun x => (fts x).getD (i x) [] := (Primrec.list_getD []).comp hts hi
  (Primrec.nat_lt.comp (Primrec.list_idxOf.comp hv hl) (Primrec.list_length.comp hl)).decide

/-- Having an edge is primitive recursive. -/
theorem primrec_hasEdge (hts : Primrec fts) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => hasEdge (fts x) (u x) (v x) :=
  primrec_anyBelow (Primrec.list_length.comp hts)
    (Primrec.and.comp (primrec_hasLabel (hts.comp Primrec.fst) Primrec.snd (hu.comp Primrec.fst))
      (primrec_hasLabel (hts.comp Primrec.fst) Primrec.snd (hv.comp Primrec.fst))).to₂

/-- Counting the members at three labels is primitive recursive. -/
theorem primrec_coverCount (hts : Primrec fts) (hu : Primrec u) (hv : Primrec v)
    (hw : Primrec w) : Primrec fun x => coverCount (fts x) (u x) (v x) (w x) :=
  have h : ∀ {f : α → ℕ}, Primrec f →
      Primrec fun q : α × ℕ => hasLabel (fts q.1) q.2 (f q.1) := fun hf =>
    primrec_hasLabel (hts.comp Primrec.fst) Primrec.snd (hf.comp Primrec.fst)
  primrec_sumBelow (Primrec.list_length.comp hts) (Primrec.cond
    (Primrec.and.comp (h hu) (Primrec.and.comp (h hv) (h hw))) (Primrec.const 1)
    (Primrec.const 0)).to₂

/-- Being cut off is primitive recursive. -/
theorem primrec_inPart (hts : Primrec fts) (hi : Primrec i) (hj : Primrec j) (hv : Primrec v) :
    Primrec fun x => inPart (fts x) (i x) (j x) (v x) :=
  have hp : Primrec fun x => partCorners (j x) :=
    (Primrec.list_getD []).comp (Primrec.const _) hj
  primrec_list_any hp (Primrec.beq.comp
    (primrec_cornerLabel (hts.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)
    (hv.comp Primrec.fst)).to₂

/-- Reading a coordinate is primitive recursive. -/
theorem primrec_discEntry (hl : Primrec fl) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => discEntry (fl x) (i x) (j x) :=
  (Primrec.list_getD 0).comp hl
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) hi) hj)

/-- The discs between two labels are primitive recursive. -/
theorem primrec_crossCount (hts : Primrec fts) (hl : Primrec fl) (hi : Primrec i) (hu : Primrec u)
    (hv : Primrec v) : Primrec fun x => crossCount (fts x) (fl x) (i x) (u x) (v x) :=
  have h : ∀ {f : α → ℕ}, Primrec f →
      Primrec fun q : α × ℕ => inPart (fts q.1) (i q.1) q.2 (f q.1) := fun hf =>
    primrec_inPart (hts.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd (hf.comp Primrec.fst)
  primrec_sumBelow (Primrec.const 7) (Primrec.cond (Primrec.beq.comp (h hu) (h hv))
    (Primrec.const 0)
    (primrec_discEntry (hl.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)).to₂

/-- The arcs round a label are primitive recursive. -/
theorem primrec_cornerCount (hts : Primrec fts) (hl : Primrec fl) (hi : Primrec i) (hu : Primrec u)
    (hv : Primrec v) (hw : Primrec w) :
    Primrec fun x => cornerCount (fts x) (fl x) (i x) (u x) (v x) (w x) :=
  have h : ∀ {f : α → ℕ}, Primrec f →
      Primrec fun q : α × ℕ => inPart (fts q.1) (i q.1) q.2 (f q.1) := fun hf =>
    primrec_inPart (hts.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd (hf.comp Primrec.fst)
  primrec_sumBelow (Primrec.const 7) (Primrec.cond
    (Primrec.and.comp (Primrec.beq.comp (h hv) (h hw))
      (Primrec.not.comp (Primrec.beq.comp (h hu) (h hv))))
    (primrec_discEntry (hl.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)
    (Primrec.const 0)).to₂

/-- Matching at corners is primitive recursive. -/
theorem primrec_isMatchedAt (hts : Primrec fts) (hl : Primrec fl) (hi : Primrec i) (hk : Primrec k)
    (hu : Primrec u) (hv : Primrec v) (hw : Primrec w) :
    Primrec fun x => isMatchedAt (fts x) (fl x) (i x) (k x) (u x) (v x) (w x) :=
  have ha := primrec_cornerLabel hts hi hu
  have hb := primrec_cornerLabel hts hi hv
  have hd := primrec_cornerLabel hts hi hw
  Primrec.or.comp (Primrec.or.comp (Primrec.beq.comp hu hv)
      (Primrec.or.comp (Primrec.beq.comp hu hw) (Primrec.beq.comp hv hw)))
    (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (primrec_hasLabel hts hk ha)
        (Primrec.and.comp (primrec_hasLabel hts hk hb) (primrec_hasLabel hts hk hd))))
      (Primrec.beq.comp (primrec_cornerCount hts hl hi ha hb hd)
        (primrec_cornerCount hts hl hk ha hb hd)))

/-- Matching is primitive recursive. -/
theorem primrec_isMatchedList (hts : Primrec fts) (hl : Primrec fl) :
    Primrec fun x => isMatchedList (fts x) (fl x) := by
  have hn := Primrec.list_length.comp hts
  have h : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => isMatchedAt (fts q.1.1.1.1.1)
      (fl q.1.1.1.1.1) q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2 :=
    have h0 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    primrec_isMatchedAt (hts.comp (Primrec.fst.comp h0)) (hl.comp (Primrec.fst.comp h0))
      (Primrec.snd.comp h0) (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact primrec_allBelow hn (primrec_allBelow (hn.comp Primrec.fst) (primrec_allBelow
    (Primrec.const 4) (primrec_allBelow (Primrec.const 4) (primrec_allBelow (Primrec.const 4)
      h.to₂).to₂).to₂).to₂).to₂

/-- Having one kind of quadrilateral is primitive recursive. -/
theorem primrec_isQuadList (hts : Primrec fts) (hl : Primrec fl) :
    Primrec fun x => isQuadList (fts x) (fl x) := by
  have hl' : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => fl q.1.1.1 :=
    hl.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have h4 : ∀ {f : ((α × ℕ) × ℕ) × ℕ → ℕ}, Primrec f →
      Primrec fun q => discEntry (fl q.1.1.1) q.1.1.2 (4 + f q) := fun hf =>
    primrec_discEntry hl' hi (Primrec.nat_add.comp (Primrec.const 4) hf)
  exact primrec_allBelow (Primrec.list_length.comp hts) (primrec_allBelow (Primrec.const 3)
    (primrec_allBelow (Primrec.const 3) (Primrec.or.comp
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.or.comp (Primrec.beq.comp (h4 (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
        (Primrec.beq.comp (h4 Primrec.snd) (Primrec.const 0)))).to₂).to₂).to₂

/-- Admissibility is primitive recursive. -/
theorem primrec_isAdmissibleList (hts : Primrec fts) (hl : Primrec fl) :
    Primrec fun x => isAdmissibleList (fts x) (fl x) :=
  Primrec.and.comp (primrec_isMatchedList hts hl) (primrec_isQuadList hts hl)

/-- The points on an edge are primitive recursive. -/
theorem primrec_pointCount (hts : Primrec fts) (hl : Primrec fl) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => pointCount (fts x) (fl x) (u x) (v x) :=
  have h : Primrec fun q : α × ℕ => bif hasLabel (fts q.1) q.2 (u q.1) &&
      hasLabel (fts q.1) q.2 (v q.1) then crossCount (fts q.1) (fl q.1) q.2 (u q.1) (v q.1)
      else 0 :=
    Primrec.cond
      (Primrec.and.comp (primrec_hasLabel (hts.comp Primrec.fst) Primrec.snd (hu.comp Primrec.fst))
        (primrec_hasLabel (hts.comp Primrec.fst) Primrec.snd (hv.comp Primrec.fst)))
      (primrec_crossCount (hts.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd
        (hu.comp Primrec.fst) (hv.comp Primrec.fst))
      (Primrec.const 0)
  Primrec.list_foldr
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hts)) h.to₂)
    (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- A sum over the edges of a primitive recursive function is primitive recursive. -/
theorem primrec_edgeSum {f : α → ℕ → ℕ → ℕ} (hN : Primrec fN) (hts : Primrec fts)
    (hf : Primrec fun q : (α × ℕ) × ℕ => f q.1.1 q.1.2 q.2) :
    Primrec fun x => edgeSum (fN x) (fts x) (f x) :=
  primrec_sumBelow hN (primrec_sumBelow (hN.comp Primrec.fst) (Primrec.cond
    (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
      (primrec_hasEdge (hts.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
        Primrec.snd))
    hf (Primrec.const 0)).to₂).to₂

/-- The triangles at an edge are primitive recursive. -/
theorem primrec_triangleCount (hN : Primrec fN) (hts : Primrec fts) (hu : Primrec u)
    (hv : Primrec v) : Primrec fun x => triangleCount (fN x) (fts x) (u x) (v x) :=
  primrec_sumBelow hN (Primrec.cond
    (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hu.comp Primrec.fst)))
      (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hv.comp Primrec.fst)))
        (Primrec.nat_lt.comp (Primrec.const 0) (primrec_coverCount (hts.comp Primrec.fst)
          (hu.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd)).decide))
    (Primrec.const 1) (Primrec.const 0)).to₂

/-- The total at an edge is primitive recursive. -/
theorem primrec_capTotal (hN : Primrec fN) (hts : Primrec fts) (hs : Primrec fs) (hu : Primrec u)
    (hv : Primrec v) : Primrec fun x => capTotal (fN x) (fts x) (fs x) (u x) (v x) :=
  primrec_sumBelow hN (Primrec.cond
    (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hu.comp Primrec.fst)))
      (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hv.comp Primrec.fst)))
        (Primrec.beq.comp (primrec_coverCount (hts.comp Primrec.fst) (hu.comp Primrec.fst)
          (hv.comp Primrec.fst) Primrec.snd) (Primrec.const 1))))
    (primrec_edgeBit (hN.comp Primrec.fst) (hs.comp Primrec.fst)
      (Primrec.nat_min.comp (hu.comp Primrec.fst) Primrec.snd) (hu.comp Primrec.fst))
    (Primrec.const 0)).to₂

/-- The total of the coordinates is primitive recursive. -/
theorem primrec_discTotal (hts : Primrec fts) (hl : Primrec fl) :
    Primrec fun x => discTotal (fts x) (fl x) :=
  primrec_sumBelow (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.list_length.comp hts))
    ((Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd).to₂

/-- Having Euler number one is primitive recursive. -/
theorem primrec_isEulerOne (hN : Primrec fN) (hts : Primrec fts) (hl : Primrec fl) :
    Primrec fun x => isEulerOne (fN x) (fts x) (fl x) :=
  have h0 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hp : Primrec fun q : (α × ℕ) × ℕ => pointCount (fts q.1.1) (fl q.1.1) q.1.2 q.2 :=
    primrec_pointCount (hts.comp h0) (hl.comp h0) (Primrec.snd.comp Primrec.fst) Primrec.snd
  Primrec.beq.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_edgeSum hN hts hp))
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_discTotal hts hl)))
    (Primrec.nat_add.comp (primrec_edgeSum hN hts (Primrec.nat_mul.comp hp
      (primrec_triangleCount (hN.comp h0) (hts.comp h0) (Primrec.snd.comp Primrec.fst)
        Primrec.snd))) (Primrec.const 2))

/-- Oddness on the values is primitive recursive. -/
theorem primrec_hasOddCap (hN : Primrec fN) (hts : Primrec fts) (hs : Primrec fs)
    (hl : Primrec fl) : Primrec fun x => hasOddCap (fN x) (fts x) (fs x) (fl x) :=
  have h0 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hb := Primrec.beq.comp (Primrec.nat_mod.comp
    (primrec_capTotal (hN.comp h0) (hts.comp h0) (hs.comp h0) (Primrec.snd.comp Primrec.fst)
      Primrec.snd) (Primrec.const 2)) (Primrec.const 1)
  Primrec.beq.comp (Primrec.nat_mod.comp (primrec_edgeSum hN hts (Primrec.cond hb
    (primrec_pointCount (hts.comp h0) (hl.comp h0) (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 0))) (Primrec.const 2)) (Primrec.const 1)

/-- The rest is primitive recursive. -/
theorem primrec_restList {fa : α → List ℕ} (hts : Primrec fts) (hl : Primrec fl)
    (ha : Primrec fa) : Primrec fun x => restList (fts x) (fl x) (fa x) :=
  Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.list_length.comp hts)))
    (Primrec.nat_sub.comp ((Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (ha.comp Primrec.fst) Primrec.snd)).to₂

/-- Being no proper summand is primitive recursive. -/
theorem primrec_isTrivialSummand {fa : α → List ℕ} (hts : Primrec fts) (hl : Primrec fl)
    (ha : Primrec fa) : Primrec fun x => isTrivialSummand (fts x) (fl x) (fa x) :=
  have hn := Primrec.nat_mul.comp (Primrec.const 7) (Primrec.list_length.comp hts)
  have hr := primrec_restList hts hl ha
  have hle : Primrec fun x => allBelow (7 * (fts x).length) fun k =>
      decide ((fa x).getD k 0 ≤ (fl x).getD k 0) :=
    primrec_allBelow hn (Primrec.nat_le.comp
      ((Primrec.list_getD 0).comp (ha.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd)).decide.to₂
  have hz : ∀ {g : α → List ℕ}, Primrec g →
      Primrec fun x => allBelow (7 * (fts x).length) fun k => (g x).getD k 0 == 0 := fun hg =>
    primrec_allBelow hn (Primrec.beq.comp
      ((Primrec.list_getD 0).comp (hg.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).to₂
  Primrec.or.comp (Primrec.not.comp hle) (Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (primrec_isAdmissibleList hts ha)
      (primrec_isAdmissibleList hts hr)))
    (Primrec.or.comp (hz ha) (hz hr)))

/-- Being no sum is primitive recursive. -/
theorem primrec_hasNoSplitting (hts : Primrec fts) (hl : Primrec fl) :
    Primrec fun x => hasNoSplitting (fts x) (fl x) :=
  primrec_list_all
    (primrec_boxList.comp (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.list_length.comp hts))
      (primrec_discTotal hts hl))
    (primrec_isTrivialSummand (hts.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd).to₂

/-- The test of one disc is primitive recursive. -/
theorem primrec_isOddDiscList (hN : Primrec fN) (hts : Primrec fts) (hs : Primrec fs)
    (hl : Primrec fl) : Primrec fun x => isOddDiscList (fN x) (fts x) (fs x) (fl x) :=
  Primrec.and.comp (primrec_isAdmissibleList hts hl)
    (Primrec.and.comp (primrec_isEulerOne hN hts hl)
      (Primrec.and.comp (primrec_hasOddCap hN hts hs hl) (primrec_hasNoSplitting hts hl)))

/-- Adding up on the sides is primitive recursive. -/
theorem primrec_isSideBits (hN : Primrec fN) (hts : Primrec fts) (hs : Primrec fs) :
    Primrec fun x => isSideBits (fN x) (fts x) (fs x) := by
  have h0 : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hd : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
  have hbody := Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (Primrec.nat_lt.comp ha hb).decide
      (Primrec.and.comp (Primrec.nat_lt.comp hb hd).decide
        (Primrec.beq.comp (primrec_coverCount (hts.comp h0) ha hb hd) (Primrec.const 1)))))
    (primrec_isSideCocycle (hN.comp h0) (hs.comp h0) (Primrec.list_cons.comp ha
      (Primrec.list_cons.comp hb (Primrec.list_cons.comp hd (Primrec.const [])))))
  exact primrec_allBelow hN (primrec_allBelow (hN.comp Primrec.fst)
    (primrec_allBelow (hN.comp (Primrec.fst.comp Primrec.fst)) hbody.to₂).to₂).to₂

/-- A power of two is primitive recursive. -/
theorem primrec_two_pow {f : α → ℕ} (hf : Primrec f) : Primrec fun x => 2 ^ f x :=
  (Primrec.nat_rec' hf (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)).to₂).of_eq fun x => by
    induction f x with
    | zero => rfl
    | succ k ih => exact (congrArg (fun r => r * 2) ih).trans (pow_succ 2 k).symm

/-- Leaving edges free is primitive recursive. -/
theorem primrec_isOffList {fz : α → List (ℕ × ℕ)} (hN : Primrec fN) (hts : Primrec fts)
    (hl : Primrec fl) (hz : Primrec fz) :
    Primrec fun x => isOffList (fN x) (fts x) (fl x) (fz x) :=
  have hu : Primrec fun q : α × (ℕ × ℕ) => q.2.1 := Primrec.fst.comp Primrec.snd
  have hv : Primrec fun q : α × (ℕ × ℕ) => q.2.2 := Primrec.snd.comp Primrec.snd
  have hn : Primrec fun q : α × (ℕ × ℕ) => fN q.1 := hN.comp Primrec.fst
  (Primrec.not.comp (primrec_list_any hz (Primrec.not.comp (Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (Primrec.nat_lt.comp hu hn).decide
      (Primrec.nat_lt.comp hv hn).decide))
    (Primrec.or.comp (Primrec.beq.comp hu hv) (Primrec.beq.comp
      (primrec_pointCount (hts.comp Primrec.fst) (hl.comp Primrec.fst) hu hv)
      (Primrec.const 0))))).to₂)).of_eq fun x => by
    simp [isOffList, List.any_eq_not_all_not]

/-- **The search for an odd disc is primitive recursive.** -/
theorem primrec_hasOddDiscList {fz : α → List (ℕ × ℕ)} (hN : Primrec fN) (hts : Primrec fts)
    (hz : Primrec fz) : Primrec fun x => hasOddDiscList (fN x) (fts x) (fz x) := by
  have hn := Primrec.nat_mul.comp (Primrec.const 7) (Primrec.list_length.comp hts)
  have h1 : Primrec fun q : α × List ℕ => isSideBits (fN q.1) (fts q.1) q.2 :=
    primrec_isSideBits (hN.comp Primrec.fst) (hts.comp Primrec.fst) Primrec.snd
  have h2 : Primrec fun q : α × List ℕ =>
      (boxList (7 * (fts q.1).length) (2 ^ (7 * (fts q.1).length))).any fun l =>
        isOddDiscList (fN q.1) (fts q.1) q.2 l && isOffList (fN q.1) (fts q.1) l (fz q.1) :=
    have h0 : Primrec fun q : (α × List ℕ) × List ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
    primrec_list_any ((primrec_boxList.comp hn (primrec_two_pow hn)).comp Primrec.fst)
      (Primrec.and.comp (primrec_isOddDiscList (hN.comp h0)
        (hts.comp h0) (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (primrec_isOffList (hN.comp h0) (hts.comp h0) Primrec.snd (hz.comp h0))).to₂
  exact primrec_list_any (primrec_boxList.comp (Primrec.nat_mul.comp hN hN) (Primrec.const 1))
    (Primrec.and.comp h1 h2).to₂

end Primrec

end NormalSurfaces.Haken

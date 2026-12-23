/-
Slides at the curves of a pants pattern and the offsets of the normal form.
-/
import Canon.Lemmas.Skein.ClosedDomain.SlideChain
import Canon.Lemmas.Surface.PantsPattern.RunShift
import Canon.Lemmas.Surface.PantsPattern.NormalForm

/-!
# Slides at the curves of a pants pattern and the offsets of the normal form

The triangulation of a pants pattern `Q` has one vertex on every pants curve and cuts every
pair of pants into five triangles.  A system of corner numbers `x` on it gives, in every pair
of pants `p`, numbers of points on the three front arcs and on the three back arcs
(`Surface.PantsPattern.frontEdge`, `Surface.PantsPattern.backEdge`): a colouring of the pair of
pants in the sense of the file `NormalForm`.  If at no port of `p` all five corners carry an
arc, the colouring is taut, hence the normal form of some offsets `O p : Fin 3 → ℤ`
(`Surface.PantsPattern.IsOffset`).

This file carries the slide of the normal form over to the pattern.  The strand nearest to the
vertex on a curve `c` which crosses the first end of the loop on `c` runs around `r` corners of
the pair of pants of the colour `false` on `c` and around `r'` corners of the one of the colour
`true`; these corners are a run which can be slid across the vertex (`Surface.IsSlideRun`),
and the slide raises the two offsets at the ports on `c` by one and changes nothing else.  So
slides move the offsets at the two ports of each curve together, and three things follow for
corner numbers whose numbers on the loops are positive and satisfy the triangle inequalities:

* taut corner numbers are carried by slides into the cone, where the offsets are nonnegative;
* for corner numbers of the mixed cone (no arc around the corner `1` of any hole triangle)
  the twists of the resulting corner numbers in the cone are given by the corner numbers of
  the front triangles of the pairs of pants of the colour `false` and of the back triangles of
  those of the colour `true`;
* the total number of points is at least the number of points on the loops plus four times
  the total twist of the resulting corner numbers, with equality in the mixed cone.

## Main definitions

* `Surface.PantsPattern.frontEdge`, `Surface.PantsPattern.backEdge`,
  `Surface.PantsPattern.loopSplit`: the colouring of a pair of pants by edge numbers.
* `Surface.PantsPattern.IsOffset`: offsets of edge numbers.
* `Surface.PantsPattern.twistSum`: the total twist of corner numbers.

## Main statements

* `Surface.PantsPattern.isTautColouring_of_cornerNumbers`,
  `Surface.PantsPattern.exists_isOffset`: taut corner numbers have offsets.
* `Surface.PantsPattern.IsOffset.forall_nonneg_iff`,
  `Surface.PantsPattern.IsOffset.forall_le_neg_iff`: the cone and its mirror image, in offsets.
* `Surface.PantsPattern.isSlideRun_vertexCorner_runLength`: the run of the slide at a curve.
* `Surface.PantsPattern.IsOffset.exists_isSlideStep`: the slide at a curve raises the two
  offsets at the curve by one.
* `Surface.PantsPattern.IsOffset.exists_reflTransGen_isSlideStep_nonneg`: edge numbers with
  offsets are carried into the cone by slides.
* `Surface.PantsPattern.exists_reflTransGen_isSlideStep_cone`,
  `Surface.PantsPattern.exists_reflTransGen_isSlideStep_cone_of_mixedCone`: the three
  consequences above.
* `Surface.PantsPattern.twistSum_eq_of_forall_sub_eq`: corner numbers with the same twist at
  every curve have the same total twist.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- The numbers of the edge numbers `k` on the front arcs of the pair of pants `p`:
`frontEdge k p j` is the number on the front arc from the port `j` to the port `j + 1`. -/
def frontEdge (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (p : P) (j : Fin 3) : ℤ :=
  k (inr (p, j, false))

/-- The numbers of the edge numbers `k` on the back arcs of the pair of pants `p`:
`backEdge k p j` is the number on the back arc from the port `j` to the port `j + 1`. -/
def backEdge (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (p : P) (j : Fin 3) : ℤ :=
  k (inr (p, j, true))

/-- The numbers `β j` of the colouring of the pair of pants `p` by the edge numbers `k`: half
of `n j + n (j + 2) - n (j + 1)`, where `n j` is the number of `k` on the loop on the curve at
the port `j`.  For numbers `n j` with an even sum they add up to `n j` at the ports `j` and
`j + 1`, and under the triangle inequalities they are nonnegative. -/
def loopSplit (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (p : P) (j : Fin 3) : ℤ :=
  (k (inl (Q.curve p j)) + k (inl (Q.curve p (j + 2))) - k (inl (Q.curve p (j + 1)))) / 2

variable {Q} {k : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- The edge numbers of a pair of pants through the corner numbers of its hole triangles and
of its front and back triangles. -/
private theorem arc_eq (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1)) (p : P) (i : Fin 3) :
    k (inl (Q.curve p i)) = x (p, inr i) 1 + x (p, inr i) 2 ∧
    frontEdge k p i = x (p, inr i) 0 + x (p, inr i) (if Q.colour p then 2 else 1) ∧
    backEdge k p i = x (p, inr i) 0 + x (p, inr i) (if Q.colour p then 1 else 2) ∧
    frontEdge k p i = x (p, inl false) (if Q.colour p then Fin.rev i else i) +
      x (p, inl false) ((if Q.colour p then Fin.rev i else i) + 1) ∧
    backEdge k p i = x (p, inl true) (if Q.colour p then i else Fin.rev i) +
      x (p, inl true) ((if Q.colour p then i else Fin.rev i) + 1) := by
  have h0 := hx (p, inr i) 0
  have h1 := hx (p, inr i) 1
  have h2 := hx (p, inr i) 2
  have h3 := hx (p, inl false) i
  have h4 := hx (p, inl false) (Fin.rev i)
  have h5 := hx (p, inl true) i
  have h6 := hx (p, inl true) (Fin.rev i)
  simp only [side, Fin.rev_rev] at h0 h1 h2 h3 h4 h5 h6
  cases hcol : Q.colour p <;> simp [hcol, frontEdge, backEdge] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
    refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> omega


section Corners

variable (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1)) (p : P) (j : Fin 3)
include hx

/-- For edge numbers which are sums of corner numbers, the numbers `loopSplit` at a port and at
the next one add up to the number on the loop at the port. -/
theorem loopSplit_add : Q.loopSplit k p j + Q.loopSplit k p (j + 1) = k (inl (Q.curve p j)) := by
  have h0 := arc_eq hx p 0
  have h1 := arc_eq hx p 1
  have h2 := arc_eq hx p 2
  simp only [frontEdge, backEdge] at h0 h1 h2
  cases hcol : Q.colour p <;> fin_cases j <;>
    simp [hcol, loopSplit] at h0 h1 h2 ⊢ <;> omega

/-- The first hole corner of the colouring of a pair of pants by edge numbers is twice the
corner number of the hole triangle between the loop and the front arc: at the corner `1` in a
pair of pants of the colour `false`, at the corner `2` in one of the colour `true`. -/
theorem holeCorner_frontEdge_backEdge :
    holeCorner (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j =
      2 * x (p, inr j) (if Q.colour p then 2 else 1) := by
  have h := (arc_eq hx p j).2
  rw [holeCorner, loopSplit_add hx, (arc_eq hx p j).1, h.1, h.2.1]
  cases Q.colour p <;> simp <;> ring

/-- The second hole corner of the colouring of a pair of pants by edge numbers is twice the
corner number of the hole triangle between the back arc and the loop: at the corner `2` in a
pair of pants of the colour `false`, at the corner `1` in one of the colour `true`. -/
theorem holeCorner_backEdge_frontEdge :
    holeCorner (Q.loopSplit k p) (backEdge k p) (frontEdge k p) j =
      2 * x (p, inr j) (if Q.colour p then 1 else 2) := by
  have h := (arc_eq hx p j).2
  rw [holeCorner, loopSplit_add hx, (arc_eq hx p j).1, h.1, h.2.1]
  cases Q.colour p <;> simp <;> ring

/-- The far corner of the colouring of a pair of pants by edge numbers is twice the corner
number at the apex of the hole triangle of the port before. -/
theorem farCorner_frontEdge_backEdge :
    farCorner (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j = 2 * x (p, inr (j + 2)) 0 := by
  have h := (arc_eq hx p (j + 2)).2
  have e : Q.loopSplit k p (j + 2) + Q.loopSplit k p j = k (inl (Q.curve p (j + 2))) := by
    have := loopSplit_add hx p (j + 2)
    rwa [add_two_add_one] at this
  rw [farCorner, e, (arc_eq hx p (j + 2)).1, h.1, h.2.1]
  cases Q.colour p <;> simp <;> ring

/-- The front corner of the colouring of a pair of pants by edge numbers is twice the corner
number of the front triangle at the port. -/
theorem frontCorner_frontEdge :
    frontCorner (frontEdge k p) j = 2 * x (p, inl false) (if Q.colour p then -j else j) := by
  have h0 := (arc_eq hx p 0).2.2.2.1
  have h1 := (arc_eq hx p 1).2.2.2.1
  have h2 := (arc_eq hx p 2).2.2.2.1
  have e1 : (-1 : Fin 3) = 2 := by decide
  have e2 : (-2 : Fin 3) = 1 := by decide
  cases hcol : Q.colour p <;> fin_cases j <;>
    simp [hcol, frontCorner, e1, e2] at h0 h1 h2 ⊢ <;> omega

/-- The back corner of the colouring of a pair of pants by edge numbers is twice the corner
number of the back triangle at the port. -/
theorem frontCorner_backEdge :
    frontCorner (backEdge k p) j = 2 * x (p, inl true) (if Q.colour p then j else -j) := by
  have h0 := (arc_eq hx p 0).2.2.2.2
  have h1 := (arc_eq hx p 1).2.2.2.2
  have h2 := (arc_eq hx p 2).2.2.2.2
  have e1 : (-1 : Fin 3) = 2 := by decide
  have e2 : (-2 : Fin 3) = 1 := by decide
  cases hcol : Q.colour p <;> fin_cases j <;>
    simp [hcol, frontCorner, e1, e2] at h0 h1 h2 ⊢ <;> omega

/-- **Corner numbers give taut colourings.**  If the edge numbers `k` are sums of corner
numbers `x` and at every port of the pair of pants `p` one of its five corners carries no arc,
then the numbers of `k` on the front and back arcs of `p` are a taut colouring of the pair of
pants. -/
theorem isTautColouring_of_cornerNumbers
    (htaut : ∀ j, ∃ i : Fin 5, x (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0) :
    IsTautColouring (Q.loopSplit k p) (frontEdge k p) (backEdge k p) where
  hole_nonneg j := by rw [holeCorner_frontEdge_backEdge hx]; positivity
  hole_nonneg' j := by rw [holeCorner_backEdge_frontEdge hx]; positivity
  far_nonneg j := by rw [farCorner_frontEdge_backEdge hx]; positivity
  front_nonneg j := by rw [frontCorner_frontEdge hx]; positivity
  back_nonneg j := by rw [frontCorner_backEdge hx]; positivity
  hole_even j := by rw [holeCorner_frontEdge_backEdge hx]; exact even_two_mul _
  front_even j := by rw [frontCorner_frontEdge hx]; exact even_two_mul _
  back_even j := by rw [frontCorner_backEdge hx]; exact even_two_mul _
  taut j := by
    rw [holeCorner_frontEdge_backEdge hx, holeCorner_backEdge_frontEdge hx,
      farCorner_frontEdge_backEdge hx, frontCorner_frontEdge hx, frontCorner_backEdge hx]
    rintro ⟨h0, h1, h2, h3, h4⟩
    obtain ⟨i, hi⟩ := htaut j
    have e : ∀ l : Fin 3, l + 2 = l - 1 := by decide
    rw [e j] at h2
    cases hcol : Q.colour p <;> fin_cases i <;>
      simp [hcol, portCorner, localCorner] at h0 h1 h2 h3 h4 hi <;> omega

/-- For corner numbers in the cone, the number of points on a loop is the corner number of
its hole triangle at the corner between the back arc and the loop. -/
theorem loop_eq_of_cone (hcone : ∀ p j, x (p, inr j) (if Q.colour p then 2 else 1) = 0) :
    k (inl (Q.curve p j)) = x (p, inr j) (if Q.colour p then 1 else 2) := by
  have h1 := (arc_eq hx p j).1
  have h2 := hcone p j
  cases hcol : Q.colour p <;> simp [hcol] at h1 h2 ⊢ <;> omega

end Corners

/-! ### Offsets -/

variable (Q) in
/-- The edge numbers `k` have the *offsets* `O`: in every pair of pants `p` the numbers of `k`
on the front and back arcs are the normal form with the offsets `O p`
(`Surface.PantsPattern.frontNumber`, `Surface.PantsPattern.backNumber`). -/
def IsOffset (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (O : P → Fin 3 → ℤ) : Prop :=
  ∀ p, frontEdge k p = frontNumber (Q.loopSplit k p) (O p) ∧
    backEdge k p = backNumber (Q.loopSplit k p) (O p)

/-- Under the triangle inequalities for the numbers on the loops of a pair of pants, the
numbers `loopSplit` are nonnegative. -/
theorem loopSplit_nonneg
    (htri : ∀ p j, k (inl (Q.curve p j)) ≤
      k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
    (p : P) (j : Fin 3) : 0 ≤ Q.loopSplit k p j := by
  have h := htri p (j + 1)
  rw [add_one_add_one, add_one_add_two] at h
  exact Int.ediv_nonneg (by linarith) (by norm_num)

section Offsets

variable (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1)) (hpos : ∀ c, 0 < k (inl c))
  (htri : ∀ p j, k (inl (Q.curve p j)) ≤ k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
include hx hpos htri

/-- **Taut corner numbers have offsets.**  Let the edge numbers `k` be sums of corner numbers
`x`, positive on the loops and with the triangle inequalities in every pair of pants.  If at
every port of every pair of pants one of the five corners carries no arc, then `k` has
offsets. -/
theorem exists_isOffset
    (htaut : ∀ p j, ∃ i : Fin 5, x (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0) :
    ∃ O, Q.IsOffset k O := by
  choose O hO using fun p =>
    (isTautColouring_of_cornerNumbers hx p (htaut p)).exists_frontNumber_backNumber
      (loopSplit_nonneg htri p) (fun j => by rw [loopSplit_add hx]; exact hpos _)
  exact ⟨O, hO⟩

variable {O : P → Fin 3 → ℤ} (hO : Q.IsOffset k O) (p : P)
include hO

/-- **The cone, in offsets.**  The corner numbers vanish at the corners of the hole triangles
of a pair of pants between the loop and the front arc exactly when the offsets of the pair of
pants are nonnegative. -/
theorem IsOffset.forall_nonneg_iff :
    (∀ j, x (p, inr j) (if Q.colour p then 2 else 1) = 0) ↔ ∀ j, 0 ≤ O p j := by
  rw [← forall_holeCorner_frontNumber_eq_zero_iff (O p) (loopSplit_nonneg htri p)
    (fun j => by rw [loopSplit_add hx]; exact hpos _), ← (hO p).1, ← (hO p).2]
  simp only [holeCorner_frontEdge_backEdge hx]
  constructor <;> intro h j <;> have := h j <;> omega

/-- **The mirror image of the cone, in offsets.**  The corner numbers vanish at the corners of
the hole triangles of a pair of pants between the back arc and the loop exactly when its
offsets satisfy `O p j ≤ -loopSplit k p j`. -/
theorem IsOffset.forall_le_neg_iff :
    (∀ j, x (p, inr j) (if Q.colour p then 1 else 2) = 0) ↔ ∀ j, O p j ≤ -Q.loopSplit k p j := by
  rw [← forall_holeCorner_backNumber_eq_zero_iff (O p) (loopSplit_nonneg htri p)
    (fun j => by rw [loopSplit_add hx]; exact hpos _), ← (hO p).1, ← (hO p).2]
  simp only [holeCorner_backEdge_frontEdge hx]
  constructor <;> intro h j <;> have := h j <;> omega

omit hpos in
/-- Nonnegative offsets of a pair of pants are the corner numbers of its front triangle. -/
theorem IsOffset.cornerNumber_eq (h : ∀ j, 0 ≤ O p j) (j : Fin 3) :
    (x (p, inl false) (if Q.colour p then -j else j) : ℤ) = O p j := by
  have h1 := frontCorner_frontEdge hx p j
  rw [(hO p).1, frontCorner_frontNumber (O p) j (loopSplit_nonneg htri p) h] at h1
  omega

omit hpos in
/-- If the offsets of a pair of pants satisfy `O p j ≤ -loopSplit k p j`, the corner numbers
of its back triangle are `-O p j - loopSplit k p j`. -/
theorem IsOffset.cornerNumber_eq_neg (h : ∀ j, O p j ≤ -Q.loopSplit k p j) (j : Fin 3) :
    (x (p, inl true) (if Q.colour p then j else -j) : ℤ) = -O p j - Q.loopSplit k p j := by
  have h1 := frontCorner_backEdge hx p j
  have h2 : ∀ j, 0 ≤ mirrorOffset (Q.loopSplit k p) (O p) j := fun j => by
    have := h j
    unfold mirrorOffset
    omega
  rw [(hO p).2, backNumber, frontCorner_frontNumber _ j (loopSplit_nonneg htri p) h2,
    mirrorOffset] at h1
  omega

end Offsets

/-! ### The run of a slide -/

section Run

variable (β a a' : Fin 3 → ℤ) (j : Fin 3)

/-- The number of corners at the port `j` around which the strand nearest to the vertex runs
after it has crossed the first end of the boundary curve: the first hole corner, the front
corner, the far corner and the back corner, as long as they carry arcs. -/
def runLength : ℕ :=
  if 0 < holeCorner β a a' j then
    if 0 < frontCorner a j then
      if 0 < farCorner β a a' j then if 0 < frontCorner a' j then 4 else 3 else 2
    else 1
  else 0

/-- Twice the numbers of arcs around the five corners at the port `j`, in their order from the
first end of the boundary curve to the second one: the index `i` runs from `0` to `4` (larger
indices give the last corner). -/
def labelCorner (i : ℕ) : ℤ :=
  if i = 0 then holeCorner β a a' j else if i = 1 then frontCorner a j
  else if i = 2 then farCorner β a a' j else if i = 3 then frontCorner a' j
  else holeCorner β a' a j

/-- The place of the end of an inner edge among the four ends of inner edges at the port `j`,
counted from the first end of the boundary curve: the front edge `j`, the front edge `j - 1`,
the back edge `j - 1`, the back edge `j`. -/
def spokeRank (l : Fin 3) (b : Bool) : ℕ :=
  if l = j then (if b then 4 else 1) else if b then 3 else 2

/-- The change of the number of points on the front (`b = false`) or back (`b = true`) edge
`l` under the slide at the port `j` of a strand which runs around the first `r` corners: `-1`
on the edges whose end at the port is among the first `r`, `1` on the other edges with an end
at the port, `0` on the edges `j + 1`, which have no end at the port. -/
def labelShift (r : ℕ) (l : Fin 3) (b : Bool) : ℤ :=
  if l = j + 1 then 0 else if spokeRank j l b ≤ r then -1 else 1

/-- The strand nearest to the vertex runs around at most four corners. -/
theorem runLength_le : runLength β a a' j ≤ 4 := by
  unfold runLength
  split_ifs <;> norm_num

variable {β a a' j}

/-- The corners around which the strand nearest to the vertex runs carry arcs. -/
theorem labelCorner_pos {i : ℕ} (hi : i < runLength β a a' j) :
    0 < labelCorner β a a' j i := by
  unfold runLength at hi
  unfold labelCorner
  split_ifs at hi <;> interval_cases i <;> simp_all

/-- For a taut colouring, the corner which follows the corners around which the strand nearest
to the vertex runs carries no arc. -/
theorem IsTautColouring.labelCorner_runLength (h : IsTautColouring β a a') :
    labelCorner β a a' j (runLength β a a' j) = 0 := by
  have h0 := h.hole_nonneg j
  have h1 := h.front_nonneg j
  have h2 := h.far_nonneg j
  have h3 := h.back_nonneg j
  have h4 := h.hole_nonneg' j
  have ht := h.taut j
  unfold runLength labelCorner
  split_ifs <;> first | omega | simp_all

variable (β a a' j)

/-- The front numbers after the slide at the port `j`, through the number of corners around
which the strand runs. -/
theorem slideFront_eq (i : Fin 3) :
    slideFront β a a' j i = a i + labelShift j (runLength β a a' j) i false := by
  have e : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  have e1 : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 ∧ j + 2 ≠ j + 1 := by decide
  obtain ⟨n1, n2, n3, n4⟩ := e1 j
  unfold slideFront labelShift spokeRank runLength
  rcases e i j with rfl | rfl | rfl <;> simp [n1, n2, n3, n4] <;> split_ifs <;> simp_all

/-- The back numbers after the slide at the port `j`, through the number of corners around
which the strand runs. -/
theorem slideBack_eq (i : Fin 3) :
    slideBack β a a' j i = a' i + labelShift j (runLength β a a' j) i true := by
  have e : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  have e1 : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 ∧ j + 2 ≠ j + 1 := by decide
  obtain ⟨n1, n2, n3, n4⟩ := e1 j
  unfold slideBack labelShift spokeRank runLength
  rcases e i j with rfl | rfl | rfl <;> simp [n1, n2, n3, n4] <;> split_ifs <;> simp_all

end Run

/-! ### The slide across the vertex of a curve -/

section Slide

open Classical in
/-- The change of the edge numbers under the slide at a curve which lies at the port `j` of
the pair of pants `p` and at the port `j'` of the pair of pants `p'`, when the strand runs
around `r` corners of `p` and `r'` corners of `p'`: the changes `labelShift` on the arcs of `p`
and of `p'`, nothing on the loops and on the arcs of the other pairs of pants. -/
noncomputable def offsetShift (p : P) (j : Fin 3) (r : ℕ) (p' : P) (j' : Fin 3) (r' : ℕ) :
    Γ ⊕ P × Fin 3 × Bool → ℤ
  | .inl _ => 0
  | .inr (q, l, b) =>
      if q = p then labelShift j r l b else if q = p' then labelShift j' r' l b else 0

/-- The change on the arcs of the pair of pants of the colour `false` under the slide of the
run which starts `r'` corners before the index `0` and has the length `r' + r`. -/
private theorem elim_arcEnd_false :
    ∀ r < 5, ∀ r' < 5, ∀ (j l : Fin 3) (b : Bool),
      (arcEnd false j (l, b)).elim 0
          (fun i => endShift (-((r' : ℕ) : ZMod 10)) (r' + r) ((i : ℕ) + 1)) =
        labelShift j r l b := by
  decide

/-- The change on the arcs of the pair of pants of the colour `true` under the slide of the
run which starts `r'` corners before the index `0` and has the length `r' + r`. -/
private theorem elim_arcEnd_true :
    ∀ r < 5, ∀ r' < 5, ∀ (j l : Fin 3) (b : Bool),
      (arcEnd true j (l, b)).elim 0
          (fun i => endShift (-((r' : ℕ) : ZMod 10)) (r' + r) ((i : ℕ) + 6)) =
        labelShift j r' l b := by
  decide

/-- The run which starts `r'` corners before the index `0` and has the length `r' + r` crosses
the first end of the loop and not the second one. -/
private theorem endShift_zero_add_endShift_five :
    ∀ r < 5, ∀ r' < 5, endShift (-((r' : ℕ) : ZMod 10)) (r' + r) 0 +
      endShift (-((r' : ℕ) : ZMod 10)) (r' + r) 5 = 0 := by
  decide

variable {p p' : P} {j j' : Fin 3}

/-- **The change of the edge numbers under the slide at a curve.**  Let `p` be a pair of pants
of the colour `false` and `p'` one of the colour `true`.  The change of the edge numbers under
the slide of the run which starts `r'` corners before the first corner of `p` at the vertex and
has the length `r' + r` is `offsetShift`. -/
theorem runShift_neg_natCast (hp : Q.colour p = false) (hp' : Q.colour p' = true) {r r' : ℕ}
    (hr : r ≤ 4) (hr' : r' ≤ 4) :
    Q.runShift p j p' j' (-((r' : ℕ) : ZMod 10)) (r' + r) = offsetShift p j r p' j' r' := by
  funext e
  rcases e with c | ⟨q, l, b⟩
  · simp only [runShift, offsetShift]
    split_ifs
    · exact endShift_zero_add_endShift_five r (by omega) r' (by omega)
    · rfl
  · simp only [runShift, offsetShift, hp, hp']
    by_cases e1 : q = p
    · rw [if_pos e1, if_pos e1]
      exact elim_arcEnd_false r (by omega) r' (by omega) j l b
    · rw [if_neg e1, if_neg e1]
      by_cases e2 : q = p'
      · rw [if_pos e2, if_pos e2]
        exact elim_arcEnd_true r (by omega) r' (by omega) j' l b
      · rw [if_neg e2, if_neg e2]

/-- **The shift of the slide at a curve.**  Let a curve lie at the port `j` of the pair of
pants `p` of the colour `false` and at the port `j'` of the pair of pants `p'` of the colour
`true`.  The slide of the run which starts `r'` corners before the first corner of `p` at the
vertex and has the length `r' + r` changes the number of points on every edge by
`offsetShift`: the sum of the shifts of the two ends of the edge. -/
theorem slideShift_add_partner_offsetShift (hp : Q.colour p = false)
    (hp' : Q.colour p' = true) (h : Q.curve p' j' = Q.curve p j) {r r' : ℕ} (hr : r ≤ 4)
    (hr' : r' ≤ 4) (f : P × (Bool ⊕ Fin 3)) (l : Fin 3) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' (-(r' : ZMod 10))) (r' + r) (f, l) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' (-(r' : ZMod 10))) (r' + r) (partner Q.side f l) =
      offsetShift p j r p' j' r' (Q.side f l) := by
  have hc : Q.colour p' = !Q.colour p := by
    rw [hp, hp']
    rfl
  rw [← runShift_neg_natCast hp hp' hr hr']
  exact slideShift_add_partner hc h _ _ f l

end Slide

/-! ### The corners at a port, in the labels of the pair of pants -/

section Label

variable (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1))
include hx

/-- The numbers of arcs around the five corners of the colouring of a pair of pants by edge
numbers are the corner numbers at the five corners of the pair of pants at the port
(`Surface.PantsPattern.portCorner`), in the same order in a pair of pants of the colour
`false` and in the opposite order in one of the colour `true`. -/
theorem labelCorner_frontEdge_backEdge (q : P) (l₀ : Fin 3) (i : Fin 5) :
    labelCorner (Q.loopSplit k q) (frontEdge k q) (backEdge k q) l₀ i =
      2 * x (Q.portCorner q l₀ (if Q.colour q then Fin.rev i else i)).1
        (Q.portCorner q l₀ (if Q.colour q then Fin.rev i else i)).2 := by
  have e : ∀ l : Fin 3, l + 2 = l - 1 := by decide
  have h0 := holeCorner_frontEdge_backEdge hx q l₀
  have h1 := frontCorner_frontEdge hx q l₀
  have h2 := farCorner_frontEdge_backEdge hx q l₀
  have h3 := frontCorner_backEdge hx q l₀
  have h4 := holeCorner_backEdge_frontEdge hx q l₀
  rw [e l₀] at h2
  cases hcol : Q.colour q <;> fin_cases i <;>
    simp [hcol, labelCorner, portCorner, localCorner] at h0 h1 h2 h3 h4 ⊢ <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

end Label

/-! ### The run of the slide at a curve -/

section Step

variable {p p' : P} {j j' : Fin 3}

/-- The indices of the corners of a run which starts `r'` corners before the index `0`. -/
private theorem neg_natCast_add_natCast :
    ∀ r' < 5, ∀ r < 5, ∀ i < r' + r,
      (i < r' ∧ -((r' : ℕ) : ZMod 10) + ((i : ℕ) : ZMod 10) =
          -(((r' - 1 - i : ℕ) : ZMod 10) + 1)) ∨
        (r' ≤ i ∧ -((r' : ℕ) : ZMod 10) + ((i : ℕ) : ZMod 10) = ((i - r' : ℕ) : ZMod 10)) := by
  decide

variable (Q) in
/-- The corners of the second pair of pants at a vertex, counted backwards from the first
corner of the first pair of pants. -/
theorem vertexCorner_neg_natCast_add_one (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (i : Fin 5) :
    Q.vertexCorner p j p' j' (-(((i : ℕ) : ZMod 10) + 1)) = Q.portCorner p' j' (Fin.rev i) := by
  fin_cases i <;> rfl

/-- **The run of the slide at a curve.**  Let the edge numbers `k` be sums of corner numbers
`x`, positive on the loops, and let a curve lie at the port `j` of the pair of pants `p` of the
colour `false` and at the port `j'` of the pair of pants `p'` of the colour `true`, both with
taut colourings by `k`.  The corners around which the strand nearest to the vertex runs on the
two sides of the first end of the loop, first those of `p'` and then those of `p`, are a run
which can be slid across the vertex. -/
theorem isSlideRun_vertexCorner_runLength
    (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1)) (hpos : ∀ c, 0 < k (inl c))
    (hp : Q.colour p = false) (hp' : Q.colour p' = true) (h : Q.curve p' j' = Q.curve p j)
    (ht : IsTautColouring (Q.loopSplit k p) (frontEdge k p) (backEdge k p))
    (ht' : IsTautColouring (Q.loopSplit k p') (frontEdge k p') (backEdge k p')) :
    IsSlideRun (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
      (Q.vertexCorner p j p' j'
        (-((runLength (Q.loopSplit k p') (frontEdge k p') (backEdge k p') j' : ℕ) : ZMod 10)))
      (runLength (Q.loopSplit k p') (frontEdge k p') (backEdge k p') j' +
        runLength (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j) := by
  have hc : Q.colour p' = !Q.colour p := by rw [hp, hp']; rfl
  have hpp : p ≠ p' := by
    rintro rfl
    rw [hp] at hp'
    exact absurd hp' (by decide)
  set r := runLength (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j with hr
  set r' := runLength (Q.loopSplit k p') (frontEdge k p') (backEdge k p') j' with hr'
  have hr4 : r ≤ 4 := runLength_le _ _ _ _
  have hr4' : r' ≤ 4 := runLength_le _ _ _ _
  -- the corner numbers at the corners of the two pairs of pants
  have cp : ∀ i : Fin 5, 2 * (x (Q.vertexCorner p j p' j' ((i : ℕ) : ZMod 10)).1
      (Q.vertexCorner p j p' j' ((i : ℕ) : ZMod 10)).2 : ℤ) =
      labelCorner (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j i := by
    intro i
    rw [labelCorner_frontEdge_backEdge hx, hp, vertexCorner_natCast]
    simp
  have cp' : ∀ i : Fin 5, 2 * (x (Q.vertexCorner p j p' j' (-(((i : ℕ) : ZMod 10) + 1))).1
      (Q.vertexCorner p j p' j' (-(((i : ℕ) : ZMod 10) + 1))).2 : ℤ) =
      labelCorner (Q.loopSplit k p') (frontEdge k p') (backEdge k p') j' i := by
    intro i
    rw [labelCorner_frontEdge_backEdge hx, hp', vertexCorner_neg_natCast_add_one]
    simp
  have hpos' : ∀ i < r' + r, 0 < x (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) + i)).1
      (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) + i)).2 := by
    intro i hi
    rcases neg_natCast_add_natCast r' (by omega) r (by omega) i hi with ⟨h1, e⟩ | ⟨h1, e⟩
    · rw [e]
      have h2 := cp' ⟨r' - 1 - i, by omega⟩
      have h3 := labelCorner_pos (β := Q.loopSplit k p') (a := frontEdge k p')
        (a' := backEdge k p') (j := j') (i := r' - 1 - i) (by omega)
      simp only at h2
      omega
    · rw [e]
      have h2 := cp ⟨i - r', by omega⟩
      have h3 := labelCorner_pos (β := Q.loopSplit k p) (a := frontEdge k p)
        (a' := backEdge k p) (j := j) (i := i - r') (by omega)
      simp only at h2
      omega
  have e1 : -((r' : ℕ) : ZMod 10) - 1 = -(((r' : ℕ) : ZMod 10) + 1) := by ring
  have e2 : -((r' : ℕ) : ZMod 10) + ((r' + r : ℕ) : ZMod 10) = ((r : ℕ) : ZMod 10) := by
    push_cast
    ring
  have hzl : x (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) - 1)).1
      (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) - 1)).2 = 0 := by
    rw [e1]
    have h2 := cp' ⟨r', by omega⟩
    have h3 : labelCorner (Q.loopSplit k p') (frontEdge k p') (backEdge k p') j' r' = 0 :=
      ht'.labelCorner_runLength
    simp only at h2
    omega
  rw [isSlideRun_vertexCorner_iff hc h]
  refine ⟨by omega, hpos', hzl, ?_, ?_, ?_⟩
  · rw [e2]
    have h2 := cp ⟨r, by omega⟩
    have h3 : labelCorner (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j r = 0 :=
      ht.labelCorner_runLength
    simp only at h2
    omega
  · -- an arc crosses the first edge end of the run
    have hσ := cornerPerm_vertexCorner hc h (-((r' : ℕ) : ZMod 10) - 1)
    rw [sub_add_cancel, cornerPerm_apply] at hσ
    have hside := (partner_spec (Q.not_isBoundarySide_side
      (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) - 1)).1
      ((Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) - 1)).2 + 2))).2
    rw [hσ] at hside
    have h1 := hx (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) - 1)).1
      ((Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10) - 1)).2 + 2)
    rw [add_two_add_one, ← hside, hzl] at h1
    have h2 := hx (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10))).1
      (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10))).2
    have h3 : 0 < k (Q.side (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10))).1
        (Q.vertexCorner p j p' j' (-((r' : ℕ) : ZMod 10))).2) := by
      rcases Nat.eq_zero_or_pos r' with h0 | h0
      · rw [h0, Nat.cast_zero, neg_zero]
        change 0 < k (Q.side (Q.portCorner p j 0).1 (Q.portCorner p j 0).2)
        rw [Q.side_portCorner_zero]
        exact hpos _
      · have h4 := hpos' 0 (by omega)
        rw [Nat.cast_zero, add_zero] at h4
        omega
    omega
  · -- the strand enters and leaves the run in different pairs of pants
    rw [e2, e1]
    intro he
    have h1 : (Q.vertexCorner p j p' j' ((r : ℕ) : ZMod 10)).1.1 = p := by
      have h2 := Q.vertexCorner_natCast p j p' j' ⟨r, by omega⟩
      simp only at h2
      rw [h2]
      rfl
    have h2 : (Q.vertexCorner p j p' j' (-(((r' : ℕ) : ZMod 10) + 1))).1.1 = p' := by
      have h3 := Q.vertexCorner_neg_natCast_add_one p j p' j' ⟨r', by omega⟩
      simp only at h3
      rw [h3]
      rfl
    rw [he] at h1
    exact hpp (h1.symm.trans h2)

end Step

/-! ### Chains of slides -/

section Chain

variable (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1)) (hpos : ∀ c, 0 < k (inl c))
  (htri : ∀ p j, k (inl (Q.curve p j)) ≤ k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
  {O : P → Fin 3 → ℤ} (hO : Q.IsOffset k O)
include hx hpos htri hO

open Classical in
/-- **The slide at a curve raises the two offsets at this curve by one.**  Let the edge numbers
`k` be sums of corner numbers `x`, positive on the loops and with the triangle inequalities in
every pair of pants, and let `k` have the offsets `O`.  For every curve `c`, corner numbers
`x'` arise from `x` by the slide of a run across the vertex on `c` whose edge numbers agree
with `k` on the loops and have the offsets `O`, raised by one at the two ports on `c`. -/
theorem IsOffset.exists_isSlideStep (c : Γ) :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ),
      IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x x' ∧
      (∀ f l, k' (Q.side f l) = x' f l + x' f (l + 1)) ∧ (∀ c', k' (inl c') = k (inl c')) ∧
      Q.IsOffset k' fun q i => O q i + if Q.curve q i = c then 1 else 0 := by
  obtain ⟨p, j, hp, rfl⟩ := Q.exists_curve_eq c false
  obtain ⟨p', j', hp', h⟩ := Q.exists_curve_eq (Q.curve p j) true
  have hpp : p' ≠ p := by
    rintro rfl
    rw [hp] at hp'
    exact absurd hp' (by decide)
  have hβ : ∀ q l, 0 ≤ Q.loopSplit k q l := fun q => loopSplit_nonneg htri q
  have hn : ∀ q l, 0 < Q.loopSplit k q l + Q.loopSplit k q (l + 1) := fun q l => by
    rw [loopSplit_add hx]
    exact hpos _
  have htaut : ∀ q, IsTautColouring (Q.loopSplit k q) (frontEdge k q) (backEdge k q) := fun q => by
    rw [(hO q).1, (hO q).2]
    exact isTautColouring_frontNumber_backNumber (hβ q) (hn q) (O q)
  have hrun := isSlideRun_vertexCorner_runLength hx hpos hp hp' h (htaut p) (htaut p')
  set r := runLength (Q.loopSplit k p) (frontEdge k p) (backEdge k p) j with hr
  set r' := runLength (Q.loopSplit k p') (frontEdge k p') (backEdge k p') j' with hr'
  have hr4 : r ≤ 4 := runLength_le _ _ _ _
  have hr4' : r' ≤ 4 := runLength_le _ _ _ _
  have hxx : ∀ f l, x f l + x f (l + 1) = x (partner Q.side f l).1 (partner Q.side f l).2 +
      x (partner Q.side f l).1 ((partner Q.side f l).2 + 1) := by
    intro f l
    have h1 := hx f l
    have h2 := hx (partner Q.side f l).1 (partner Q.side f l).2
    rw [(partner_spec (Q.not_isBoundarySide_side f l)).2] at h2
    omega
  obtain ⟨x', hx'⟩ := hrun.exists_cornerNumbers Q.sideLeTwo_side Q.not_isBoundarySide_side hxx
  refine ⟨x', fun e => k e + offsetShift p j r p' j' r' e, ⟨_, _, hrun, hx'⟩, fun f l => ?_,
    fun c' => ?_, fun q => ?_⟩
  · have h1 := hx' f l
    have h2 := slideShift_add_partner_offsetShift hp hp' h hr4 hr4' f l
    have h3 := hx f l
    push_cast at h1
    linarith
  · simp only [offsetShift, add_zero]
  · have hsplit : Q.loopSplit (fun e => k e + offsetShift p j r p' j' r' e) q =
        Q.loopSplit k q := by
      funext l
      simp only [loopSplit, offsetShift, add_zero]
    rw [hsplit]
    by_cases hq : q = p
    · subst hq
      have e : (fun i => O q i + if Q.curve q i = Q.curve q j then 1 else 0) =
          Function.update (O q) j (O q j + 1) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · rw [Function.update_of_ne hi, if_neg (fun e => hi (Q.curve_injective rfl e).2),
            add_zero]
      beta_reduce
      rw [e, frontNumber_update_add_one (O q) j (hβ q) (hn q),
        backNumber_update_add_one (O q) j (hβ q) (hn q), ← (hO q).1, ← (hO q).2]
      constructor
      · funext l
        rw [slideFront_eq]
        simp only [frontEdge, offsetShift, if_true]
        rfl
      · funext l
        rw [slideBack_eq]
        simp only [backEdge, offsetShift, if_true]
        rfl
    · by_cases hq' : q = p'
      · subst hq'
        have e : (fun i => O q i + if Q.curve q i = Q.curve p j then 1 else 0) =
            Function.update (O q) j' (O q j' + 1) := by
          funext i
          by_cases hi : i = j'
          · subst hi
            simp [h]
          · rw [Function.update_of_ne hi,
              if_neg (fun e => hi (Q.curve_injective rfl (e.trans h.symm)).2), add_zero]
        beta_reduce
        rw [e, frontNumber_update_add_one (O q) j' (hβ q) (hn q),
          backNumber_update_add_one (O q) j' (hβ q) (hn q), ← (hO q).1, ← (hO q).2]
        constructor
        · funext l
          rw [slideFront_eq]
          simp only [frontEdge, offsetShift, if_neg hq, if_true]
          rfl
        · funext l
          rw [slideBack_eq]
          simp only [backEdge, offsetShift, if_neg hq, if_true]
          rfl
      · have e : (fun i => O q i + if Q.curve q i = Q.curve p j then 1 else 0) = O q := by
          funext i
          rw [if_neg, add_zero]
          intro e
          cases hcol : Q.colour q
          · exact hq (Q.curve_injective (hcol.trans hp.symm) e).1
          · exact hq' (Q.curve_injective (hcol.trans hp'.symm) (e.trans h.symm)).1
        beta_reduce
        rw [e, ← (hO q).1, ← (hO q).2]
        constructor
        · funext l
          simp only [frontEdge, offsetShift, if_neg hq, if_neg hq', add_zero]
        · funext l
          simp only [backEdge, offsetShift, if_neg hq, if_neg hq', add_zero]

open Classical in
/-- **Chains of slides at the curves.**  Let the edge numbers `k` be sums of corner numbers
`x`, positive on the loops and with the triangle inequalities in every pair of pants, and let
`k` have the offsets `O`.  For every multiset `M` of curves, corner numbers `x'` arise from `x`
by slides of runs across vertices, one after the other, whose edge numbers agree with `k` on
the loops and have the offsets `O`, raised at every port by the multiplicity in `M` of the
curve at this port. -/
theorem IsOffset.exists_reflTransGen_isSlideStep (M : Multiset Γ) :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ),
      Relation.ReflTransGen
        (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) x x' ∧
      (∀ f l, k' (Q.side f l) = x' f l + x' f (l + 1)) ∧ (∀ c, k' (inl c) = k (inl c)) ∧
      Q.IsOffset k' fun q i => O q i + M.count (Q.curve q i) := by
  induction M using Multiset.induction with
  | empty =>
    refine ⟨x, k, Relation.ReflTransGen.refl, hx, fun _ => rfl, ?_⟩
    simpa using hO
  | cons c M ih =>
    obtain ⟨x₁, k₁, hr₁, hx₁, hl₁, hO₁⟩ := ih
    obtain ⟨x₂, k₂, hs₂, hx₂, hl₂, hO₂⟩ := IsOffset.exists_isSlideStep hx₁
      (fun c => by rw [hl₁]; exact hpos c) (fun p j => by simp only [hl₁]; exact htri p j) hO₁ c
    refine ⟨x₂, k₂, hr₁.tail hs₂, hx₂, fun c' => (hl₂ c').trans (hl₁ c'), ?_⟩
    have e : (fun q i => O q i + ((c ::ₘ M).count (Q.curve q i) : ℤ)) =
        fun q i => O q i + (M.count (Q.curve q i) : ℤ) + if Q.curve q i = c then 1 else 0 := by
      funext q i
      rw [Multiset.count_cons]
      push_cast
      ring
    rw [e]
    exact hO₂

/-- **Edge numbers with offsets slide into the cone.**  Let the edge numbers `k` of a pants
pattern with finitely many pairs of pants be sums of corner numbers `x`, positive on the loops
and with the triangle inequalities in every pair of pants, and let `k` have the offsets `O`.
Then corner numbers `x'` arise from `x` by slides of runs across vertices, one after the
other, whose edge numbers agree with `k` on the loops and have nonnegative offsets: the
offsets `O`, raised by the same number at the two ports on each curve. -/
theorem IsOffset.exists_reflTransGen_isSlideStep_nonneg [Finite P] :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ) (d : Γ → ℕ),
      Relation.ReflTransGen
        (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) x x' ∧
      (∀ f l, k' (Q.side f l) = x' f l + x' f (l + 1)) ∧ (∀ c, k' (inl c) = k (inl c)) ∧
      Q.IsOffset k' (fun q i => O q i + d (Q.curve q i)) ∧
      ∀ q i, 0 ≤ O q i + d (Q.curve q i) := by
  classical
  cases nonempty_fintype P
  obtain ⟨x', k', hr, hx', hl, hO'⟩ := IsOffset.exists_reflTransGen_isSlideStep hx hpos htri hO
    (∑ qi : P × Fin 3, Multiset.replicate (-O qi.1 qi.2).toNat (Q.curve qi.1 qi.2))
  refine ⟨x', k', fun c => Multiset.count c
    (∑ qi : P × Fin 3, Multiset.replicate (-O qi.1 qi.2).toNat (Q.curve qi.1 qi.2)),
    hr, hx', hl, hO', fun q i => ?_⟩
  have h1 : (-O q i).toNat ≤ Multiset.count (Q.curve q i)
      (∑ qi : P × Fin 3, Multiset.replicate (-O qi.1 qi.2).toNat (Q.curve qi.1 qi.2)) := by
    rw [Multiset.count_sum']
    refine le_trans ?_ (Finset.single_le_sum (f := fun qi : P × Fin 3 =>
      Multiset.count (Q.curve q i) (Multiset.replicate (-O qi.1 qi.2).toNat
        (Q.curve qi.1 qi.2))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (q, i)))
    rw [Multiset.count_replicate_self]
  beta_reduce
  omega

end Chain

/-! ### The total number of points -/

section Total

/-- The total number of the normal form on the six inner edges of a pair of pants is at least
`4 ∑ o + 2 ∑ β` and at least the negative of this number, with equality in the first bound for
nonnegative offsets and in the second one for offsets `o j ≤ -β j`. -/
theorem sum_frontNumber_add_backNumber_bounds {β : Fin 3 → ℤ} (hβ : ∀ j, 0 ≤ β j)
    (o : Fin 3 → ℤ) :
    4 * ∑ l, o l + 2 * ∑ l, β l ≤ ∑ l, (frontNumber β o l + backNumber β o l) ∧
    -(4 * ∑ l, o l + 2 * ∑ l, β l) ≤ ∑ l, (frontNumber β o l + backNumber β o l) ∧
    ((∀ j, 0 ≤ o j) →
      ∑ l, (frontNumber β o l + backNumber β o l) = 4 * ∑ l, o l + 2 * ∑ l, β l) ∧
    ((∀ j, o j ≤ -β j) →
      ∑ l, (frontNumber β o l + backNumber β o l) = -(4 * ∑ l, o l + 2 * ∑ l, β l)) := by
  have a0 := add_le_frontNumber o 0 hβ
  have a1 := add_le_frontNumber o 1 hβ
  have a2 := add_le_frontNumber o 2 hβ
  have b0 := add_le_backNumber o 0 hβ
  have b1 := add_le_backNumber o 1 hβ
  have b2 := add_le_backNumber o 2 hβ
  have c0 := neg_add_le_frontNumber o 0 hβ
  have c1 := neg_add_le_frontNumber o 1 hβ
  have c2 := neg_add_le_frontNumber o 2 hβ
  have d0 := neg_add_le_backNumber o 0 hβ
  have d1 := neg_add_le_backNumber o 1 hβ
  have d2 := neg_add_le_backNumber o 2 hβ
  simp only [Fin.isValue, Fin.reduceAdd] at a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2
  simp only [Fin.sum_univ_three]
  refine ⟨by omega, by omega, fun ho => ?_, fun ho => ?_⟩
  · have e0 := frontNumber_eq_add o 0 hβ ho
    have e1 := frontNumber_eq_add o 1 hβ ho
    have e2 := frontNumber_eq_add o 2 hβ ho
    have f0 := backNumber_eq_add o 0 hβ ho
    have f1 := backNumber_eq_add o 1 hβ ho
    have f2 := backNumber_eq_add o 2 hβ ho
    simp only [Fin.isValue, Fin.reduceAdd] at e0 e1 e2 f0 f1 f2
    omega
  · have e0 := frontNumber_eq_neg_add o 0 hβ ho
    have e1 := frontNumber_eq_neg_add o 1 hβ ho
    have e2 := frontNumber_eq_neg_add o 2 hβ ho
    have f0 := backNumber_eq_neg_add o 0 hβ ho
    have f1 := backNumber_eq_neg_add o 1 hβ ho
    have f2 := backNumber_eq_neg_add o 2 hβ ho
    simp only [Fin.isValue, Fin.reduceAdd] at e0 e1 e2 f0 f1 f2
    omega

variable [Fintype P] [Fintype Γ]

variable (Q) in
/-- **Every curve lies on one pair of pants of each colour**, at one port: the sum, over the
ports of the pairs of pants of the colour `false`, of a function of the curve at the port is
the same sum for the colour `true`. -/
theorem sum_colour_mul_sum_curve (D : Γ → ℤ) :
    ∑ q, (if Q.colour q then -1 else 1) * ∑ l, D (Q.curve q l) = 0 := by
  classical
  have key : ∀ b : Bool, ∑ qi : P × Fin 3,
      (if Q.colour qi.1 = b then D (Q.curve qi.1 qi.2) else 0) = ∑ c, D c := by
    intro b
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun qi _ => Q.curve qi.1 qi.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha a' ha' h
      rw [Finset.mem_filter] at ha ha'
      exact Prod.ext (Q.curve_injective (ha.2.trans ha'.2.symm) h).1
        (Q.curve_injective (ha.2.trans ha'.2.symm) h).2
    · intro c _
      obtain ⟨p, j, hp, hj⟩ := Q.exists_curve_eq c b
      exact ⟨(p, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, hj⟩
  have h1 := key false
  have h2 := key true
  rw [Fintype.sum_prod_type] at h1 h2
  have e : ∀ q, (if Q.colour q then -1 else 1) * ∑ l, D (Q.curve q l) =
      (∑ l, if Q.colour q = false then D (Q.curve q l) else 0) -
        ∑ l, if Q.colour q = true then D (Q.curve q l) else 0 := by
    intro q
    cases Q.colour q <;> simp
  simp only [e, Finset.sum_sub_distrib]
  rw [h1, h2, sub_self]

variable (Q) in
/-- The *total twist* of corner numbers: the sum of the corner numbers of the front triangles
of the pairs of pants of the colour `false` minus the sum for the colour `true`.  It is the sum
over the curves of the twists at the curves: the corner number of the front triangle at the
port of the curve in its pair of pants of the colour `false` minus the one in its pair of pants
of the colour `true`. -/
def twistSum (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) : ℤ :=
  ∑ q, (if Q.colour q then -1 else 1) * ∑ j, (x (q, inl false) j : ℤ)

end Total

/-! ### Slides into the cone -/

section Cone

variable [Fintype P] [Fintype Γ]

/-- A sum over the three ports, taken in the opposite order. -/
private theorem sum_ite_neg (c : Bool) (f : Fin 3 → ℤ) :
    ∑ l, f (if c then -l else l) = ∑ j, f j := by
  have e1 : (-1 : Fin 3) = 2 := by decide
  have e2 : (-2 : Fin 3) = 1 := by decide
  cases c
  · simp
  · simp only [if_true, Fin.sum_univ_three, neg_zero, e1, e2]
    ring

variable (hx : ∀ f l, k (Q.side f l) = x f l + x f (l + 1)) (hpos : ∀ c, 0 < k (inl c))
  (htri : ∀ p j, k (inl (Q.curve p j)) ≤ k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
include hx hpos htri

omit hpos in
/-- The total number of points of edge numbers with offsets, against the total twist of corner
numbers in the cone whose offsets are those of the edge numbers, raised by the same number at
the two ports on each curve: a lower bound, with equality in the mixed cone. -/
private theorem IsOffset.sum_bounds {O : P → Fin 3 → ℤ} (hO : Q.IsOffset k O) (d : Γ → ℕ)
    {x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} {k' : Γ ⊕ P × Fin 3 × Bool → ℤ}
    (hx' : ∀ f l, k' (Q.side f l) = x' f l + x' f (l + 1)) (hl : ∀ c, k' (inl c) = k (inl c))
    (hO' : Q.IsOffset k' fun q i => O q i + d (Q.curve q i))
    (hnn : ∀ q i, 0 ≤ O q i + d (Q.curve q i)) :
    ∑ c, k (inl c) + 4 * Q.twistSum x' ≤ ∑ e, k e ∧
      ((∀ q, (Q.colour q = false → ∀ i, 0 ≤ O q i) ∧
          (Q.colour q = true → ∀ i, O q i ≤ -Q.loopSplit k q i)) →
        ∑ e, k e = ∑ c, k (inl c) + 4 * Q.twistSum x') := by
  have hβ : ∀ q l, 0 ≤ Q.loopSplit k q l := fun q => loopSplit_nonneg htri q
  have htri' : ∀ p j, k' (inl (Q.curve p j)) ≤
      k' (inl (Q.curve p (j + 1))) + k' (inl (Q.curve p (j + 2))) := fun p j => by
    simp only [hl]
    exact htri p j
  -- the total number of points
  have htot : ∑ e, k e = ∑ c, k (inl c) + ∑ q, ∑ l,
      (frontNumber (Q.loopSplit k q) (O q) l + backNumber (Q.loopSplit k q) (O q) l) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool, ← (hO q).1, ← (hO q).2, add_comm]
    rfl
  -- the total twist through the offsets
  have hΘ : Q.twistSum x' = ∑ q, (if Q.colour q then -1 else 1) * ∑ l, O q l := by
    have h1 : ∀ q, ∑ j, (x' (q, inl false) j : ℤ) =
        ∑ l, O q l + ∑ l, (d (Q.curve q l) : ℤ) := by
      intro q
      rw [← Finset.sum_add_distrib, ← sum_ite_neg (Q.colour q)]
      exact Finset.sum_congr rfl fun l _ =>
        IsOffset.cornerNumber_eq hx' htri' hO' q (fun i => hnn q i) l
    unfold twistSum
    simp only [h1, mul_add, Finset.sum_add_distrib]
    rw [Q.sum_colour_mul_sum_curve fun c => (d c : ℤ), add_zero]
  have hβsum : ∑ q, (if Q.colour q then -1 else 1) * (2 * ∑ l, Q.loopSplit k q l) = 0 := by
    have h1 : ∀ q, 2 * ∑ l, Q.loopSplit k q l = ∑ l, k (inl (Q.curve q l)) := by
      intro q
      have e0 := loopSplit_add hx q 0
      have e1 := loopSplit_add hx q 1
      have e2 := loopSplit_add hx q 2
      simp only [Fin.isValue, Fin.reduceAdd] at e0 e1 e2
      simp only [Fin.sum_univ_three]
      linarith
    simp only [h1]
    exact Q.sum_colour_mul_sum_curve fun c => k (inl c)
  have hmain : ∑ q, (if Q.colour q then -1 else 1) *
      (4 * ∑ l, O q l + 2 * ∑ l, Q.loopSplit k q l) = 4 * Q.twistSum x' := by
    have h1 : ∑ q, (if Q.colour q then -1 else 1) *
        (4 * ∑ l, O q l + 2 * ∑ l, Q.loopSplit k q l) =
        4 * ∑ q, (if Q.colour q then -1 else 1) * ∑ l, O q l +
          ∑ q, (if Q.colour q then -1 else 1) * (2 * ∑ l, Q.loopSplit k q l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [h1, hβsum, add_zero, hΘ]
  rw [htot, ← hmain]
  constructor
  · refine add_le_add_right (Finset.sum_le_sum fun q _ => ?_) _
    obtain ⟨b1, b2, -, -⟩ := sum_frontNumber_add_backNumber_bounds (hβ q) (O q)
    cases Q.colour q
    · simpa using b1
    · simp only [if_true, neg_one_mul]
      exact b2
  · intro hW
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨-, -, b3, b4⟩ := sum_frontNumber_add_backNumber_bounds (hβ q) (O q)
    cases hcol : Q.colour q
    · rw [b3 ((hW q).1 hcol)]
      simp
    · rw [b4 ((hW q).2 hcol)]
      simp

/-- Taut corner numbers slide into the cone: the form for the side labelling of the pattern. -/
private theorem exists_cone_aux
    (htaut : ∀ p j, ∃ i : Fin 5, x (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0) :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ),
      Relation.ReflTransGen
        (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) x x' ∧
      (∀ f l, k' (Q.side f l) = x' f l + x' f (l + 1)) ∧ (∀ c, k' (inl c) = k (inl c)) ∧
      (∀ p j, x' (p, inr j) (if Q.colour p then 2 else 1) = 0) ∧
      (∀ p j, (x' (p, inr j) (if Q.colour p then 1 else 2) : ℤ) = k (inl (Q.curve p j))) ∧
      ∑ c, k (inl c) + 4 * Q.twistSum x' ≤ ∑ e, k e := by
  obtain ⟨O, hO⟩ := exists_isOffset hx hpos htri htaut
  obtain ⟨x', k', d, hr, hx', hl, hO', hnn⟩ :=
    IsOffset.exists_reflTransGen_isSlideStep_nonneg hx hpos htri hO
  have hpos' : ∀ c, 0 < k' (inl c) := fun c => by
    rw [hl]
    exact hpos c
  have htri' : ∀ p j, k' (inl (Q.curve p j)) ≤
      k' (inl (Q.curve p (j + 1))) + k' (inl (Q.curve p (j + 2))) := fun p j => by
    simp only [hl]
    exact htri p j
  have hcone : ∀ p j, x' (p, inr j) (if Q.colour p then 2 else 1) = 0 :=
    fun p => (IsOffset.forall_nonneg_iff hx' hpos' htri' hO' p).2 (hnn p)
  exact ⟨x', k', hr, hx', hl, hcone,
    fun p j => ((hl _).symm.trans (loop_eq_of_cone hx' p j hcone)).symm,
    (IsOffset.sum_bounds hx htri hO d hx' hl hO' hnn).1⟩

/-- Corner numbers of the mixed cone slide into the cone: the form for the side labelling of
the pattern. -/
private theorem exists_cone_of_mixedCone_aux (hW : ∀ p j, x (p, inr j) 1 = 0) :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ),
      Relation.ReflTransGen
        (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) x x' ∧
      (∀ f l, k' (Q.side f l) = x' f l + x' f (l + 1)) ∧ (∀ c, k' (inl c) = k (inl c)) ∧
      (∀ p j, x' (p, inr j) (if Q.colour p then 2 else 1) = 0) ∧
      (∀ p j, (x' (p, inr j) (if Q.colour p then 1 else 2) : ℤ) = k (inl (Q.curve p j))) ∧
      (∀ p p' j j', Q.colour p = false → Q.colour p' = true → Q.curve p j = Q.curve p' j' →
        (x' (p, inl false) j : ℤ) - x' (p', inl false) (-j') =
          x (p, inl false) j + x (p', inl true) j' + Q.loopSplit k p' j') ∧
      ∑ e, k e = ∑ c, k (inl c) + 4 * Q.twistSum x' := by
  have htaut : ∀ p j, ∃ i : Fin 5, x (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0 :=
    fun p j => ⟨0, hW p j⟩
  obtain ⟨O, hO⟩ := exists_isOffset hx hpos htri htaut
  have hWO : ∀ q, (Q.colour q = false → ∀ i, 0 ≤ O q i) ∧
      (Q.colour q = true → ∀ i, O q i ≤ -Q.loopSplit k q i) := by
    intro q
    constructor
    · intro hcol
      refine (IsOffset.forall_nonneg_iff hx hpos htri hO q).1 fun j => ?_
      rw [hcol]
      exact hW q j
    · intro hcol
      refine (IsOffset.forall_le_neg_iff hx hpos htri hO q).1 fun j => ?_
      rw [hcol]
      exact hW q j
  obtain ⟨x', k', d, hr, hx', hl, hO', hnn⟩ :=
    IsOffset.exists_reflTransGen_isSlideStep_nonneg hx hpos htri hO
  have hpos' : ∀ c, 0 < k' (inl c) := fun c => by
    rw [hl]
    exact hpos c
  have htri' : ∀ p j, k' (inl (Q.curve p j)) ≤
      k' (inl (Q.curve p (j + 1))) + k' (inl (Q.curve p (j + 2))) := fun p j => by
    simp only [hl]
    exact htri p j
  have hcone : ∀ p j, x' (p, inr j) (if Q.colour p then 2 else 1) = 0 :=
    fun p => (IsOffset.forall_nonneg_iff hx' hpos' htri' hO' p).2 (hnn p)
  refine ⟨x', k', hr, hx', hl, hcone,
    fun p j => ((hl _).symm.trans (loop_eq_of_cone hx' p j hcone)).symm, ?_,
    (IsOffset.sum_bounds hx htri hO d hx' hl hO' hnn).2 hWO⟩
  intro p p' j j' hp hp' hc
  have t1 := IsOffset.cornerNumber_eq hx' htri' hO' p (hnn p) j
  have t2 := IsOffset.cornerNumber_eq hx' htri' hO' p' (hnn p') j'
  have t3 := IsOffset.cornerNumber_eq hx htri hO p ((hWO p).1 hp) j
  have t4 := IsOffset.cornerNumber_eq_neg hx htri hO p' ((hWO p').2 hp') j'
  rw [hp] at t1 t3
  rw [hp'] at t2 t4
  simp only [if_true, Bool.false_eq_true, if_false] at t1 t2 t3 t4
  rw [hc] at t1
  linarith

omit hx hpos htri in
/-- **The total twist is the sum of the twists at the curves.**  If two systems of corner
numbers have the same twist at every curve, the corner number of the front triangle at the port
of the curve in its pair of pants of the colour `false` minus the one in its pair of pants of
the colour `true`, then they have the same total twist. -/
theorem twistSum_eq_of_forall_sub_eq {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (h : ∀ p p' j j', Q.colour p = false → Q.colour p' = true → Q.curve p j = Q.curve p' j' →
      (x (p, inl false) j : ℤ) - x (p', inl false) (-j') =
        x' (p, inl false) j - x' (p', inl false) (-j')) :
    Q.twistSum x = Q.twistSum x' := by
  choose pc jc hpc hjc using fun c => Q.exists_curve_eq c false
  have key : ∀ q l, (x (q, inl false) (if Q.colour q then -l else l) : ℤ) -
      x' (q, inl false) (if Q.colour q then -l else l) =
      x (pc (Q.curve q l), inl false) (jc (Q.curve q l)) -
        x' (pc (Q.curve q l), inl false) (jc (Q.curve q l)) := by
    intro q l
    cases hcol : Q.colour q
    · obtain ⟨e1, e2⟩ := Q.curve_injective ((hpc (Q.curve q l)).trans hcol.symm)
        (hjc (Q.curve q l))
      simp only [Bool.false_eq_true, if_false]
      rw [e1, e2]
    · have h1 := h (pc (Q.curve q l)) q (jc (Q.curve q l)) l (hpc _) hcol (hjc _)
      simp only [if_true]
      linarith
  have h1 : Q.twistSum x - Q.twistSum x' = ∑ q, (if Q.colour q then -1 else 1) * ∑ l,
      ((x (pc (Q.curve q l), inl false) (jc (Q.curve q l)) : ℤ) -
        x' (pc (Q.curve q l), inl false) (jc (Q.curve q l))) := by
    unfold twistSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      ← sum_ite_neg (Q.colour q) fun j => (x (q, inl false) j : ℤ) - x' (q, inl false) j]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => key q l)
  have h2 := Q.sum_colour_mul_sum_curve fun c =>
    (x (pc c, inl false) (jc c) : ℤ) - x' (pc c, inl false) (jc c)
  linarith

omit hx hpos htri in
/-- **Taut corner numbers slide into the cone.**  Let `side` be the side labelling of a pants
pattern `Q` with finitely many pairs of pants, and let the edge numbers `k` be sums of corner
numbers `x`, positive on the loops and with the triangle inequalities in every pair of pants.
If at every port of every pair of pants one of the five corners carries no arc, then corner
numbers `x'` in the cone arise from `x` by slides of runs across vertices, one after the
other.  Their edge numbers `k'` agree with `k` on the loops, so that the corners of the hole
triangles between the back arcs and the loops carry the numbers of `k` on the loops, and the
total number of points of `k` is at least its number on the loops plus four times the total
twist of `x'`. -/
theorem exists_reflTransGen_isSlideStep_cone
    {side : P × (Bool ⊕ Fin 3) → Fin 3 → Γ ⊕ P × Fin 3 × Bool} (hside : side = Q.side)
    (hs : SideLeTwo side) (hb : ∀ f l, ¬ IsBoundarySide side f l)
    (hx : ∀ f l, k (side f l) = x f l + x f (l + 1)) (hpos : ∀ c, 0 < k (inl c))
    (htri : ∀ p j, k (inl (Q.curve p j)) ≤
      k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
    (htaut : ∀ p j, ∃ i : Fin 5, x (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0) :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ),
      Relation.ReflTransGen (IsSlideStep side (cornerPerm hs hb)) x x' ∧
      (∀ f l, k' (side f l) = x' f l + x' f (l + 1)) ∧ (∀ c, k' (inl c) = k (inl c)) ∧
      (∀ p j, x' (p, inr j) (if Q.colour p then 2 else 1) = 0) ∧
      (∀ p j, (x' (p, inr j) (if Q.colour p then 1 else 2) : ℤ) = k (inl (Q.curve p j))) ∧
      ∑ c, k (inl c) + 4 * Q.twistSum x' ≤ ∑ e, k e := by
  subst hside
  exact exists_cone_aux hx hpos htri htaut

omit hx hpos htri in
/-- **Corner numbers of the mixed cone slide into the cone.**  Let `side` be the side
labelling of a pants pattern `Q` with finitely many pairs of pants, and let the edge numbers
`k` be sums of corner numbers `x`, positive on the loops and with the triangle inequalities in
every pair of pants.  If `x` vanishes at the corner `1` of every hole triangle, then corner
numbers `x'` in the cone arise from `x` by slides of runs across vertices, one after the
other.  Their edge numbers `k'` agree with `k` on the loops; the twist of `x'` at every curve
is the sum of the corner number of `x` in the front triangle of the pair of pants of the colour
`false`, of the corner number of `x` in the back triangle of the pair of pants of the colour
`true`, both at the port of the curve, and of the number `loopSplit` of the latter port; and
the total number of points of `k` is its number on the loops plus four times the total twist of
`x'`. -/
theorem exists_reflTransGen_isSlideStep_cone_of_mixedCone
    {side : P × (Bool ⊕ Fin 3) → Fin 3 → Γ ⊕ P × Fin 3 × Bool} (hside : side = Q.side)
    (hs : SideLeTwo side) (hb : ∀ f l, ¬ IsBoundarySide side f l)
    (hx : ∀ f l, k (side f l) = x f l + x f (l + 1)) (hpos : ∀ c, 0 < k (inl c))
    (htri : ∀ p j, k (inl (Q.curve p j)) ≤
      k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
    (hW : ∀ p j, x (p, inr j) 1 = 0) :
    ∃ (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ),
      Relation.ReflTransGen (IsSlideStep side (cornerPerm hs hb)) x x' ∧
      (∀ f l, k' (side f l) = x' f l + x' f (l + 1)) ∧ (∀ c, k' (inl c) = k (inl c)) ∧
      (∀ p j, x' (p, inr j) (if Q.colour p then 2 else 1) = 0) ∧
      (∀ p j, (x' (p, inr j) (if Q.colour p then 1 else 2) : ℤ) = k (inl (Q.curve p j))) ∧
      (∀ p p' j j', Q.colour p = false → Q.colour p' = true → Q.curve p j = Q.curve p' j' →
        (x' (p, inl false) j : ℤ) - x' (p', inl false) (-j') =
          x (p, inl false) j + x (p', inl true) j' + Q.loopSplit k p' j') ∧
      ∑ e, k e = ∑ c, k (inl c) + 4 * Q.twistSum x' := by
  subst hside
  exact exists_cone_of_mixedCone_aux hx hpos htri hW

end Cone

end PantsPattern

end Surface

import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Plane

/-!
# Tracing a sliced word along a link

A sliced word without coupons is traced along a link by a point of the link for each end of each
of its lines: a strand that takes no part in a slice keeps its point or runs along the link, in
its direction, through no double point of the projection; the two strands of a crossing pass one
double point each, lying over one another as the crossing says; an extremum is an arc through no
double point. Nothing is asked of the places of the points in space.

## Main definitions

* `Canon.Link.Leads`: the link runs from one point to another through no double point.
* `Canon.SlicedTangle.Traced`: a word traced along a link, with its crossings.

## Main results

* `Canon.SlicedTangle.Traced.append`, `Canon.SlicedTangle.Traced.whisker`
-/

noncomputable section

namespace Canon

open Set

namespace Link

variable (L : Link)

/-- No double point of the projection lies at `p`. -/
def IsSimplePoint (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i u, L.curve i u = p → ¬ L.IsDoublePoint (i, u)

/-- The link runs in its direction from `p` to `q`, and between them through no double point of
the projection. -/
def Leads (p q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ i s t, s < t ∧ L.curve i s = p ∧ L.curve i t = q ∧ ∀ u ∈ Ioo s t, ¬ L.IsDoublePoint (i, u)

/-- The link runs from `p` to `q` for `d` true, and from `q` to `p` otherwise. -/
def DirLeads (d : Bool) (p q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  if d then L.Leads p q else L.Leads q p

/-- The point stays, or moves along the link as `DirLeads` says. -/
def Moves (d : Bool) (p q : EuclideanSpace ℝ (Fin 3)) : Prop := p = q ∨ L.DirLeads d p q

/-- The shadows of the branches through `p` and `q`, the first taken along its direction for `d`
true and against it otherwise, the second likewise by `e`, are an anticlockwise pair. -/
def TurnsLeft (d e : Bool) (p q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i u j w, L.curve i u = p → L.curve j w = q →
    if d = e then 0 < planeCross (deriv (L.shadow i) u) (deriv (L.shadow j) w)
    else planeCross (deriv (L.shadow i) u) (deriv (L.shadow j) w) < 0

variable {L}

/-- Two runs that meet at a point without double point make one run. -/
theorem Leads.trans {p q r : EuclideanSpace ℝ (Fin 3)} (h : L.Leads p q) (h' : L.Leads q r)
    (hq : L.IsSimplePoint q) : L.Leads p r := by
  obtain ⟨i, s, t, hst, hs, ht, hfree⟩ := h
  obtain ⟨j, s', t', hst', hs', ht', hfree'⟩ := h'
  obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ (ht.trans hs'.symm)
  refine ⟨i, s, t' + (-k : ℤ), by push_cast; linarith, hs, by rw [curve_add_int, ht'],
    fun u hu => ?_⟩
  rcases lt_trichotomy u t with hlt | rfl | hlt
  · exact hfree u ⟨hu.1, hlt⟩
  · exact hq i u ht
  · rw [← L.isDoublePoint_iff_of_eq_add_int i u k]
    refine hfree' _ ⟨by linarith, ?_⟩
    have := hu.2
    push_cast at this
    linarith

theorem DirLeads.trans {d : Bool} {p q r : EuclideanSpace ℝ (Fin 3)} (h : L.DirLeads d p q)
    (h' : L.DirLeads d q r) (hq : L.IsSimplePoint q) : L.DirLeads d p r := by
  cases d
  · exact Leads.trans h' h hq
  · exact Leads.trans h h' hq

theorem DirLeads.symm {d : Bool} {p q : EuclideanSpace ℝ (Fin 3)} (h : L.DirLeads d p q) :
    L.DirLeads (!d) q p := by
  cases d <;> exact h

theorem Moves.symm {d : Bool} {p q : EuclideanSpace ℝ (Fin 3)} (h : L.Moves d p q) :
    L.Moves (!d) q p :=
  h.imp Eq.symm DirLeads.symm

end Link

namespace SlicedTangle

universe u

variable {κ : Type u} (L : Link)

/-- The points of the strands that take no part in a slice, below and above it. -/
inductive TracedStrands :
    List (TangleEnd κ) → List (EuclideanSpace ℝ (Fin 3)) → List (EuclideanSpace ℝ (Fin 3)) → Prop
  | nil : TracedStrands [] [] []
  | cons {a : TangleEnd κ} {l : List (TangleEnd κ)} {p q : EuclideanSpace ℝ (Fin 3)}
      {P Q : List (EuclideanSpace ℝ (Fin 3))} :
      L.Moves a.2 p q → TracedStrands l P Q → TracedStrands (a :: l) (p :: P) (q :: Q)

/-- The points of an elementary tangle below and above it, and its crossings, the upper point
first. -/
def TracedGenerator : Generator κ (NoCoupon κ) → List (EuclideanSpace ℝ (Fin 3)) →
    List (EuclideanSpace ℝ (Fin 3)) →
      List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → Prop
  | .crossing a b o, P, Q, X => ∃ pa pb qa qb xa xb,
      P = [pa, pb] ∧ Q = [qb, qa] ∧ X = [if o then (xa, xb) else (xb, xa)] ∧
      (L.DirLeads a.2 pa xa ∧ L.DirLeads a.2 xa qa) ∧
      (L.DirLeads b.2 pb xb ∧ L.DirLeads b.2 xb qb) ∧
      groundPoint xa = groundPoint xb ∧
      (if o then xb 2 < xa 2 else xa 2 < xb 2) ∧ L.TurnsLeft a.2 b.2 xa xb
  | .cup a, P, Q, X => ∃ qa qb, P = [] ∧ Q = [qa, qb] ∧ X = [] ∧ qa ≠ qb ∧
      L.DirLeads a.2 qb qa
  | .cap a, P, Q, X => ∃ pa pb, P = [pa, pb] ∧ Q = [] ∧ X = [] ∧ pa ≠ pb ∧
      L.DirLeads a.2 pa pb
  | .coupon box, _, _, _ => box.elim

/-- The points of a slice below and above it, all of them without double point, and its
crossings. -/
def TracedSlice (x : Slice κ (NoCoupon κ)) (P Q : List (EuclideanSpace ℝ (Fin 3)))
    (X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ p ∈ P ++ Q, L.IsSimplePoint p) ∧ ∃ Pl Pm Pr Ql Qm Qr,
    P = Pl ++ (Pm ++ Pr) ∧ Q = Ql ++ (Qm ++ Qr) ∧ TracedStrands L x.left Pl Ql ∧
    TracedStrands L x.right Pr Qr ∧ TracedGenerator L x.gen Pm Qm X

/-- A word traced along the link from the points `P` of its bottom line to the points `Q` of its
top line, with the crossings `X`, the upper point of each first. -/
inductive Traced : List (Slice κ (NoCoupon κ)) → List (EuclideanSpace ℝ (Fin 3)) →
    List (EuclideanSpace ℝ (Fin 3)) →
      List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → Prop
  | nil (P : List (EuclideanSpace ℝ (Fin 3))) : Traced [] P P []
  | cons {x : Slice κ (NoCoupon κ)} {w : List (Slice κ (NoCoupon κ))}
      {P Q R : List (EuclideanSpace ℝ (Fin 3))}
      {X Y : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))} :
      TracedSlice L x P Q X → Traced w Q R Y → Traced (x :: w) P R (X ++ Y)

variable {L}

theorem TracedStrands.length {l : List (TangleEnd κ)} {P Q : List (EuclideanSpace ℝ (Fin 3))}
    (h : TracedStrands L l P Q) : P.length = l.length ∧ Q.length = l.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih]

/-- Points that stay. -/
theorem TracedStrands.refl : ∀ {l : List (TangleEnd κ)} {P : List (EuclideanSpace ℝ (Fin 3))},
    P.length = l.length → TracedStrands L l P P
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => .cons (.inl rfl) (TracedStrands.refl (by simpa using h))

theorem TracedStrands.append {l l' : List (TangleEnd κ)}
    {P Q P' Q' : List (EuclideanSpace ℝ (Fin 3))} (h : TracedStrands L l P Q)
    (h' : TracedStrands L l' P' Q') : TracedStrands L (l ++ l') (P ++ P') (Q ++ Q') := by
  induction h with
  | nil => exact h'
  | cons hm _ ih => exact .cons hm ih

/-- The move of the strand with the number `i`. -/
theorem TracedStrands.getElem {l : List (TangleEnd κ)} {P Q : List (EuclideanSpace ℝ (Fin 3))}
    (h : TracedStrands L l P Q) : ∀ (i : ℕ) (hl : i < l.length) (hP : i < P.length)
      (hQ : i < Q.length), L.Moves (l[i]).2 P[i] Q[i] := by
  induction h with
  | nil => intro i hl; simp at hl
  | cons hm _ ih =>
    rintro (_ | i) hl hP hQ
    · exact hm
    · exact ih i (by simpa using hl) (by simpa using hP) (by simpa using hQ)

variable {w w' : List (Slice κ (NoCoupon κ))} {P Q R : List (EuclideanSpace ℝ (Fin 3))}
  {X Y : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}

/-- One word traced after another. -/
theorem Traced.append (h : Traced L w P Q X) (h' : Traced L w' Q R Y) :
    Traced L (w ++ w') P R (X ++ Y) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih =>
    rw [List.append_assoc]
    exact .cons hx (ih h')

/-- A word traced between strands that keep their points. -/
theorem Traced.whisker (h : Traced L w P Q X) {l r : List (TangleEnd κ)}
    {Pl Pr : List (EuclideanSpace ℝ (Fin 3))} (hl : Pl.length = l.length)
    (hr : Pr.length = r.length) (hsl : ∀ p ∈ Pl, L.IsSimplePoint p)
    (hsr : ∀ p ∈ Pr, L.IsSimplePoint p) :
    Traced L (w.map (Slice.whisker · l r)) (Pl ++ (P ++ Pr)) (Pl ++ (Q ++ Pr)) X := by
  induction h with
  | nil => exact .nil _
  | cons hx _ ih =>
    refine .cons ?_ ih
    obtain ⟨hs, Ql, Qm, Qr, Ql', Qm', Qr', rfl, rfl, hl', hr', hg⟩ := hx
    refine ⟨fun p hp => ?_, Pl ++ Ql, Qm, Qr ++ Pr, Pl ++ Ql', Qm', Qr' ++ Pr, by simp,
      by simp, (TracedStrands.refl hl).append hl', hr'.append (TracedStrands.refl hr), hg⟩
    simp only [List.mem_append] at hp hs
    rcases hp with (h | h | h) | (h | h | h) <;>
      first
        | exact hsl p h
        | exact hsr p h
        | exact hs p (.inl h)
        | exact hs p (.inr h)

end SlicedTangle

end Canon

import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Rotation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic

/-!
# Crossings of all orientations and the pitchfork moves

The four generating and rotated crossings form one family `crossing s t` from `[s, t]` to
`[t, s]`. Bending it by a cup and a cap on either side gives the crossing of the neighbouring
orientation, so a strand slides across a cup or a cap.

## Main results

* `Canon.CategorifiedQuantumGroup.cup_pitchfork`, `cap_pitchfork`: the pitchfork moves.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y : SignedSequence I}
  {a b : (quiver R).DiagramAlgebra k}

variable (k R) in
/-- The crossing from `[s, t]` to `[t, s]`, for all orientations of the two strands. -/
def crossing : SignedIndex I → SignedIndex I → (quiver R).DiagramAlgebra k
  | .pos i, .pos j => (quiver R).slice k [] (crossUp i j) []
  | .neg i, .neg j => (quiver R).slice k [] (crossDown i j) []
  | .pos i, .neg j => crossEF k R i j
  | .neg i, .pos j => crossFE k R i j

lemma crossing_mem (s t : SignedIndex I) :
    crossing k R s t ∈ (quiver R).diagrams k [s, t] [t, s] := by
  cases s with
  | pos i =>
    cases t with
    | pos j => exact generator_mem_diagrams [] (crossUp i j) []
    | neg j =>
      exact mul_mem_diagrams (mul_mem_diagrams
        (generator_mem_diagrams [] (cup (neg j)) [pos i, neg j])
        (generator_mem_diagrams [neg j] (crossUp j i) [neg j]))
        (generator_mem_diagrams [neg j, pos i] (cap (pos j)) [])
  | neg i =>
    cases t with
    | pos j =>
      exact mul_mem_diagrams (mul_mem_diagrams
        (generator_mem_diagrams [neg i, pos j] (cup (pos i)) [])
        (generator_mem_diagrams [neg i] (crossUp j i) [neg i]))
        (generator_mem_diagrams [] (cap (neg i)) [pos j, neg i])
    | neg j => exact generator_mem_diagrams [] (crossDown i j) []

variable (k R) in
/-- A diagram from `[s, t]` to `[t, s]` bent by a cup on its right and a cap on its left. -/
def bendRight (s t : SignedIndex I) (a : (quiver R).DiagramAlgebra k) :
    (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [t.swap, s] (cup t) [] * (quiver R).whisker k [t.swap] [t.swap] a *
    (quiver R).slice k [] (cap t.swap) [s, t.swap]

variable (k R) in
/-- A diagram from `[s, t]` to `[t, s]` bent by a cup on its left and a cap on its right. -/
def bendLeft (s t : SignedIndex I) (a : (quiver R).DiagramAlgebra k) :
    (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [] (cup s.swap) [t, s.swap] * (quiver R).whisker k [s.swap] [s.swap] a *
    (quiver R).slice k [s.swap, t] (cap s) []

/-- A generator slides past a diagram to its right. -/
lemma slide_slice_left {q q' : SignedSequence I} (u m v : SignedSequence I) (g : Generator I)
    (hb : b ∈ (quiver R).diagrams k q q') :
    (presentation R P).Congr lam (u ++ g.source ++ m ++ q ++ v) (u ++ g.target ++ m ++ q' ++ v)
      ((quiver R).slice k u g (m ++ q ++ v) * (quiver R).whisker k (u ++ g.target ++ m) v b)
      ((quiver R).whisker k (u ++ g.source ++ m) v b * (quiver R).slice k u g (m ++ q' ++ v)) := by
  simpa [whisker_slice] using
    slide_strands (R := R) (P := P) (lam := lam) (u := u) (m := m) (v := v)
      (generator_mem_diagrams (R := R) (k := k) [] g []) (by simpa using hb)

/-- A generator slides past a diagram to its left. -/
lemma slide_slice_right {p p' : SignedSequence I} (u m v : SignedSequence I) (g : Generator I)
    (ha : a ∈ (quiver R).diagrams k p p') :
    (presentation R P).Congr lam (u ++ p ++ m ++ g.source ++ v) (u ++ p' ++ m ++ g.target ++ v)
      ((quiver R).whisker k u (m ++ g.source ++ v) a * (quiver R).slice k (u ++ p' ++ m) g v)
      ((quiver R).slice k (u ++ p ++ m) g v * (quiver R).whisker k u (m ++ g.target ++ v) a) := by
  simpa [whisker_slice] using
    slide_strands (R := R) (P := P) (lam := lam) (u := u) (m := m) (v := v) ha
      (generator_mem_diagrams (R := R) (k := k) [] g [])

/-- Two generators on disjoint strands slide past each other. -/
lemma slide_slices (u m v : SignedSequence I) (g h : Generator I) :
    (presentation R P).Congr lam (u ++ g.source ++ m ++ h.source ++ v)
      (u ++ g.target ++ m ++ h.target ++ v)
      ((quiver R).slice k u g (m ++ h.source ++ v) *
        (quiver R).slice k (u ++ g.target ++ m) h v)
      ((quiver R).slice k (u ++ g.source ++ m) h v *
        (quiver R).slice k u g (m ++ h.target ++ v)) := by
  simpa [whisker_slice] using slide_slice_left (R := R) (P := P) (lam := lam) u m v g
    (generator_mem_diagrams (R := R) (k := k) [] h [])

/-- The zigzag to the left of a strand, among other strands. -/
lemma zigzagLeft_whisker (u v : SignedSequence I) (s : SignedIndex I) :
    (presentation R P).Congr lam (u ++ [s] ++ v) (u ++ [s] ++ v)
      ((quiver R).slice k u (cup s) (s :: v) * (quiver R).slice k (u ++ [s]) (cap s.swap) v) 1 := by
  simpa [whisker_slice] using
    (congr_of_localRelation (LocalRelation.zigzagLeft (R := R) (P := P) (lam + R.seqWeight v)
        s)).whisker u v

/-- The zigzag to the right of a strand, among other strands. -/
lemma zigzagRight_whisker (u v : SignedSequence I) (s : SignedIndex I) :
    (presentation R P).Congr lam (u ++ [s] ++ v) (u ++ [s] ++ v)
      ((quiver R).slice k (u ++ [s]) (cup s.swap) v * (quiver R).slice k u (cap s) (s :: v)) 1 := by
  simpa [whisker_slice] using
    (congr_of_localRelation
      (LocalRelation.zigzagRight (R := R) (P := P) (lam + R.seqWeight v) s)).whisker u v

lemma congr_bendRight {s t : SignedIndex I}
    (h : (presentation R P).Congr (lam + R.seqWeight [t.swap]) [s, t] [t, s] a b) :
    (presentation R P).Congr lam [t.swap, s] [s, t.swap] (bendRight k R s t a)
      (bendRight k R s t b) := by
  refine Congr.mul_right (S := presentation R P)
      (y := [t.swap, t, s, t.swap]) (Congr.mul_left (S := presentation R P)
    (y := [t.swap, s, t, t.swap]) ?_ (h.whisker [t.swap] [t.swap])) ?_
  · simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [t.swap, s] (cup t) []
  · simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap t.swap) [s, t.swap]

lemma congr_bendLeft {s t : SignedIndex I}
    (h : (presentation R P).Congr (lam + R.seqWeight [s.swap]) [s, t] [t, s] a b) :
    (presentation R P).Congr lam [t, s.swap] [s.swap, t] (bendLeft k R s t a)
      (bendLeft k R s t b) := by
  refine Congr.mul_right (S := presentation R P)
      (y := [s.swap, t, s, s.swap]) (Congr.mul_left (S := presentation R P)
    (y := [s.swap, s, t, s.swap]) ?_ (h.whisker [s.swap] [s.swap])) ?_
  · simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cup s.swap) [t, s.swap]
  · simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [s.swap, t] (cap s) []

/-- Bending to the left and then to the right gives the diagram back. -/
lemma bendRight_bendLeft (s t : SignedIndex I) (ha : a ∈ (quiver R).diagrams k [s, t] [t, s]) :
    (presentation R P).Congr lam [s, t] [t, s]
      (bendRight k R t s.swap (bendLeft k R s t a)) a := by
  set A := (quiver R).whisker k [s, s.swap] [] a with hA
  have e : bendRight k R t s.swap (bendLeft k R s t a) =
      ((quiver R).slice k [s, t] (cup s.swap) [] *
          (quiver R).slice k [s] (cup s.swap) [t, s.swap, s]) *
        ((quiver R).whisker k [s, s.swap] [s.swap, s] a *
          ((quiver R).slice k [s, s.swap, t] (cap s) [s] *
            (quiver R).slice k [] (cap s) [t, s])) := by
    simp [bendRight, bendLeft, whisker_slice, whisker_whisker, mul_assoc]
  have hAm : A ∈ (quiver R).diagrams k [s, s.swap, s, t] [s, s.swap, t, s] := by
    simpa [hA] using whisker_mem_diagrams [s, s.swap] [] ha
  have h₁ : (presentation R P).Congr lam [s, t] [s, s.swap, s, t, s.swap, s]
      ((quiver R).slice k [s, t] (cup s.swap) [] *
        (quiver R).slice k [s] (cup s.swap) [t, s.swap, s])
      ((quiver R).slice k [s] (cup s.swap) [t] *
        (quiver R).slice k [s, s.swap, s, t] (cup s.swap) []) := by
    simpa [Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [s] [t] [] (cup s.swap) (cup s.swap)).symm
  have h₂ : (presentation R P).Congr lam [s, s.swap, s, t] [s, s.swap, t, s, s.swap, s]
      ((quiver R).slice k [s, s.swap, s, t] (cup s.swap) [] *
        (quiver R).whisker k [s, s.swap] [s.swap, s] a)
      (A * (quiver R).slice k [s, s.swap, t, s] (cup s.swap) []) := by
    simpa [Generator.source, Generator.target, hA] using
      (slide_slice_right (R := R) (P := P) (lam := lam) [s, s.swap] [] [] (cup s.swap) ha).symm
  have h₃ : (presentation R P).Congr lam [s, s.swap, t, s] [s, s.swap, t, s]
      ((quiver R).slice k [s, s.swap, t, s] (cup s.swap) [] *
        (quiver R).slice k [s, s.swap, t] (cap s) [s]) 1 := by
    simpa using zigzagRight_whisker (R := R) (P := P) (lam := lam) [s, s.swap, t] [] s
  have h₄ : (presentation R P).Congr lam [s, s.swap, s, t] [t, s]
      (A * (quiver R).slice k [] (cap s) [t, s]) ((quiver R).slice k [] (cap s) [s, t] * a) := by
    simpa [Generator.source, Generator.target, hA] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cap s) ha).symm
  have h₅ : (presentation R P).Congr lam [s, t] [s, t]
      ((quiver R).slice k [s] (cup s.swap) [t] * (quiver R).slice k [] (cap s) [s, t]) 1 := by
    simpa using zigzagRight_whisker (R := R) (P := P) (lam := lam) [] [t] s
  have hc₁ : (quiver R).slice k [s] (cup s.swap) [t] ∈
      (quiver R).diagrams k [s, t] [s, s.swap, s, t] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [s] (cup s.swap) [t]
  have hc₂ :
      (quiver R).slice k [s, s.swap, t] (cap s) [s] * (quiver R).slice k [] (cap s) [t, s] ∈
      (quiver R).diagrams k [s, s.swap, t, s, s.swap, s] [t, s] := by
    refine mul_mem_diagrams (y := [s, s.swap, t, s]) ?_ ?_
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [s, s.swap, t] (cap s) [s]
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [] (cap s) [t, s]
  have hc₃ : (quiver R).slice k [] (cap s) [t, s] ∈
      (quiver R).diagrams k [s, s.swap, t, s] [t, s] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap s) [t, s]
  have hb₁ : (quiver R).whisker k [s, s.swap] [s.swap, s] a ∈
      (quiver R).diagrams k [s, s.swap, s, t, s.swap, s] [s, s.swap, t, s, s.swap, s] := by
    simpa using whisker_mem_diagrams [s, s.swap] [s.swap, s] ha
  rw [e]
  refine (h₁.mul_right (mul_mem_diagrams hb₁ hc₂)).trans ((Congr.of_eq ?_).trans
    ((Congr.mul_left (S := presentation R P) hc₁
      ((h₂.mul_right hc₂).trans ((Congr.of_eq ?_).trans
      ((Congr.mul_left (S := presentation R P) hAm (h₃.mul_right hc₃)).trans
        ((Congr.of_eq (by rw [one_mul])).trans h₄))))).trans ?_))
  · simp [mul_assoc]
  · simp [mul_assoc]
  · refine (Congr.of_eq (mul_assoc _ _ _).symm).trans ((h₅.mul_right ha).trans ?_)
    exact Congr.of_eq (one_mul a)

/-- Bending to the right and then to the left gives the diagram back. -/
lemma bendLeft_bendRight (s t : SignedIndex I) (ha : a ∈ (quiver R).diagrams k [s, t] [t, s]) :
    (presentation R P).Congr lam [s, t] [t, s]
      (bendLeft k R t.swap s (bendRight k R s t a)) a := by
  set A := (quiver R).whisker k [] [t.swap, t] a with hA
  have e : bendLeft k R t.swap s (bendRight k R s t a) =
      ((quiver R).slice k [] (cup t) [s, t] * (quiver R).slice k [t, t.swap, s] (cup t) [t]) *
        ((quiver R).whisker k [t, t.swap] [t.swap, t] a *
          ((quiver R).slice k [t] (cap t.swap) [s, t.swap, t] *
            (quiver R).slice k [t, s] (cap t.swap) [])) := by
    simp [bendRight, bendLeft, whisker_slice, whisker_whisker, mul_assoc]
  have hAm : A ∈ (quiver R).diagrams k [s, t, t.swap, t] [t, s, t.swap, t] := by
    simpa [hA] using whisker_mem_diagrams [] [t.swap, t] ha
  have h₁ : (presentation R P).Congr lam [s, t] [t, t.swap, s, t, t.swap, t]
      ((quiver R).slice k [] (cup t) [s, t] * (quiver R).slice k [t, t.swap, s] (cup t) [t])
      ((quiver R).slice k [s] (cup t) [t] *
        (quiver R).slice k [] (cup t) [s, t, t.swap, t]) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [s] [t] (cup t) (cup t)
  have h₂ : (presentation R P).Congr lam [s, t, t.swap, t] [t, t.swap, t, s, t.swap, t]
      ((quiver R).slice k [] (cup t) [s, t, t.swap, t] *
        (quiver R).whisker k [t, t.swap] [t.swap, t] a)
      (A * (quiver R).slice k [] (cup t) [t, s, t.swap, t]) := by
    simpa [Generator.source, Generator.target, hA] using
      slide_slice_left (R := R) (P := P) (lam := lam) [] [] [t.swap, t] (cup t) ha
  have h₃ : (presentation R P).Congr lam [t, s, t.swap, t] [t, s, t.swap, t]
      ((quiver R).slice k [] (cup t) [t, s, t.swap, t] *
        (quiver R).slice k [t] (cap t.swap) [s, t.swap, t]) 1 := by
    simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [] [s, t.swap, t] t
  have h₄ : (presentation R P).Congr lam [s, t, t.swap, t] [t, s]
      (A * (quiver R).slice k [t, s] (cap t.swap) [])
      ((quiver R).slice k [s, t] (cap t.swap) [] * a) := by
    simpa [Generator.source, Generator.target, hA] using
      slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cap t.swap) ha
  have h₅ : (presentation R P).Congr lam [s, t] [s, t]
      ((quiver R).slice k [s] (cup t) [t] * (quiver R).slice k [s, t] (cap t.swap) []) 1 := by
    simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [s] [] t
  have hc₁ : (quiver R).slice k [s] (cup t) [t] ∈
      (quiver R).diagrams k [s, t] [s, t, t.swap, t] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [s] (cup t) [t]
  have hc₃ : (quiver R).slice k [t, s] (cap t.swap) [] ∈
      (quiver R).diagrams k [t, s, t.swap, t] [t, s] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [t, s] (cap t.swap) []
  have hc₂ : (quiver R).slice k [t] (cap t.swap) [s, t.swap, t] *
      (quiver R).slice k [t, s] (cap t.swap) [] ∈
      (quiver R).diagrams k [t, t.swap, t, s, t.swap, t] [t, s] := by
    refine mul_mem_diagrams (y := [t, s, t.swap, t]) ?_ hc₃
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [t] (cap t.swap) [s, t.swap, t]
  have hb₁ : (quiver R).whisker k [t, t.swap] [t.swap, t] a ∈
      (quiver R).diagrams k [t, t.swap, s, t, t.swap, t] [t, t.swap, t, s, t.swap, t] := by
    simpa using whisker_mem_diagrams [t, t.swap] [t.swap, t] ha
  rw [e]
  refine (h₁.mul_right (mul_mem_diagrams hb₁ hc₂)).trans ((Congr.of_eq ?_).trans
    ((Congr.mul_left (S := presentation R P) hc₁
      ((h₂.mul_right hc₂).trans ((Congr.of_eq ?_).trans
      ((Congr.mul_left (S := presentation R P) hAm (h₃.mul_right hc₃)).trans
        ((Congr.of_eq (by rw [one_mul])).trans h₄))))).trans ?_))
  · simp [mul_assoc]
  · simp [mul_assoc]
  · refine (Congr.of_eq (mul_assoc _ _ _).symm).trans ((h₅.mul_right ha).trans ?_)
    exact Congr.of_eq (one_mul a)

variable [P.IsCyclic]

variable (R P) in
/-- Bending a crossing to the right gives the crossing of the next orientation. -/
lemma bendRight_crossing (lam : X) (s t : SignedIndex I) :
    (presentation R P).Congr lam [t.swap, s] [s, t.swap] (bendRight k R s t (crossing k R s t))
      (crossing k R t.swap s) := by
  cases s with
  | pos i =>
    cases t with
    | pos j =>
      exact Congr.of_eq (by simp [bendRight, crossing, crossFE, whisker_slice])
    | neg j =>
      have h := bendRight_bendLeft (R := R) (P := P) (lam := lam) (pos j) (pos i)
        (crossing_mem (R := R) (k := k) (pos j) (pos i))
      have e : bendLeft k R (pos j) (pos i) (crossing k R (pos j) (pos i)) =
          crossing k R (pos i) (neg j) := by
        simp [bendLeft, crossing, crossEF, whisker_slice]
      simpa [e] using h
  | neg i =>
    cases t with
    | pos j =>
      refine (Congr.of_eq ?_).trans
        ((congr_of_localRelation (LocalRelation.crossCyclicRight (R := R) (P := P) lam j i)).trans
          (Congr.of_eq (by simp [crossing])))
      simp [bendRight, crossing, crossFE, whisker_slice, mul_assoc]
    | neg j =>
      have e : bendLeft k R (pos j) (neg i) (crossing k R (pos j) (neg i)) =
          (quiver R).slice k [] (cup (neg j)) [neg i, neg j] *
            (quiver R).slice k [neg j] (cup (neg i)) [pos j, neg i, neg j] *
            (quiver R).slice k [neg j, neg i] (crossUp i j) [neg i, neg j] *
            (quiver R).slice k [neg j, neg i, pos j] (cap (pos i)) [neg j] *
            (quiver R).slice k [neg j, neg i] (cap (pos j)) [] := by
        simp [bendLeft, crossing, crossEF, whisker_slice, mul_assoc]
      have h := congr_of_localRelation
        (LocalRelation.crossCyclicLeft (R := R) (P := P) (lam + R.seqWeight [pos j]) i j)
      simp only [KLRParameters.t_eq_one, Units.val_one, one_smul] at h
      rw [← e] at h
      exact (congr_bendRight (lam := lam) (s := neg i) (t := neg j) h).symm.trans
        (bendRight_bendLeft (R := R) (P := P) (lam := lam) (pos j) (neg i)
          (crossing_mem (R := R) (k := k) (pos j) (neg i)))

variable (R P) in
/-- Bending a crossing to the left gives the crossing of the previous orientation. -/
lemma bendLeft_crossing (lam : X) (s t : SignedIndex I) :
    (presentation R P).Congr lam [t, s.swap] [s.swap, t] (bendLeft k R s t (crossing k R s t))
      (crossing k R t s.swap) := by
  have h := bendRight_crossing R P (lam + R.seqWeight [s.swap]) t s.swap
  rw [swap_swap] at h
  refine (congr_bendLeft h.symm).trans ?_
  simpa using bendLeft_bendRight (R := R) (P := P) (lam := lam) t s.swap
    (crossing_mem (R := R) (k := k) t s.swap)

variable (R P) in
/-- A strand slides across a cup. -/
lemma cup_pitchfork (lam : X) (s u : SignedIndex I) :
    (presentation R P).Congr lam [s] [u, s, u.swap]
      ((quiver R).slice k [s] (cup u) [] * (quiver R).whisker k [] [u.swap] (crossing k R s u))
      ((quiver R).slice k [] (cup u) [s] *
        (quiver R).whisker k [u] [] (crossing k R u.swap s)) := by
  set a := crossing k R s u with ha'
  have ha : a ∈ (quiver R).diagrams k [s, u] [u, s] := crossing_mem s u
  have hb := (bendRight_crossing R P (lam + R.seqWeight []) s u).whisker [u] []
  have hl : (quiver R).slice k [] (cup u) [s] ∈ (quiver R).diagrams k [s] [u, u.swap, s] :=
    generator_mem_diagrams [] (cup u) [s]
  refine Congr.trans ?_ (Congr.mul_left (S := presentation R P) hl hb)
  have e : (quiver R).slice k [] (cup u) [s] *
      (quiver R).whisker k [u] [] (bendRight k R s u a) =
      ((quiver R).slice k [] (cup u) [s] * (quiver R).slice k [u, u.swap, s] (cup u) []) *
        ((quiver R).whisker k [u, u.swap] [u.swap] a *
          (quiver R).slice k [u] (cap u.swap) [s, u.swap]) := by
    simp [bendRight, whisker_slice, whisker_whisker, mul_assoc]
  have h₁ : (presentation R P).Congr lam [s] [u, u.swap, s, u, u.swap]
      ((quiver R).slice k [] (cup u) [s] * (quiver R).slice k [u, u.swap, s] (cup u) [])
      ((quiver R).slice k [s] (cup u) [] * (quiver R).slice k [] (cup u) [s, u, u.swap]) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [s] [] (cup u) (cup u)
  have h₂ : (presentation R P).Congr lam [s, u, u.swap] [u, u.swap, u, s, u.swap]
      ((quiver R).slice k [] (cup u) [s, u, u.swap] *
        (quiver R).whisker k [u, u.swap] [u.swap] a)
      ((quiver R).whisker k [] [u.swap] a * (quiver R).slice k [] (cup u) [u, s, u.swap]) := by
    simpa [Generator.source, Generator.target] using
      slide_slice_left (R := R) (P := P) (lam := lam) [] [] [u.swap] (cup u) ha
  have h₃ : (presentation R P).Congr lam [u, s, u.swap] [u, s, u.swap]
      ((quiver R).slice k [] (cup u) [u, s, u.swap] *
        (quiver R).slice k [u] (cap u.swap) [s, u.swap]) 1 := by
    simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [] [s, u.swap] u
  have hr : (quiver R).slice k [s] (cup u) [] ∈ (quiver R).diagrams k [s] [s, u, u.swap] :=
    generator_mem_diagrams [s] (cup u) []
  have hc : (quiver R).slice k [u] (cap u.swap) [s, u.swap] ∈
      (quiver R).diagrams k [u, u.swap, u, s, u.swap] [u, s, u.swap] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [u] (cap u.swap) [s, u.swap]
  have hm : (quiver R).whisker k [u, u.swap] [u.swap] a ∈
      (quiver R).diagrams k [u, u.swap, s, u, u.swap] [u, u.swap, u, s, u.swap] := by
    simpa using whisker_mem_diagrams [u, u.swap] [u.swap] ha
  have hm' : (quiver R).whisker k [] [u.swap] a ∈
      (quiver R).diagrams k [s, u, u.swap] [u, s, u.swap] := by
    simpa using whisker_mem_diagrams [] [u.swap] ha
  rw [e]
  refine Congr.symm ((h₁.mul_right (mul_mem_diagrams hm hc)).trans ((Congr.of_eq ?_).trans
    ((Congr.mul_left (S := presentation R P)
        hr ((h₂.mul_right hc).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
      (Congr.mul_left (S := presentation R P) hm' h₃)))).trans ?_)))
  · simp [mul_assoc]
  · exact Congr.of_eq (by rw [mul_one])

variable (R P) in
/-- A strand slides across a cap. -/
lemma cap_pitchfork (lam : X) (s u : SignedIndex I) :
    (presentation R P).Congr lam [u, s, u.swap] [s]
      ((quiver R).whisker k [] [u.swap] (crossing k R u s) * (quiver R).slice k [s] (cap u) [])
      ((quiver R).whisker k [u] [] (crossing k R s u.swap) *
        (quiver R).slice k [] (cap u) [s]) := by
  set a := crossing k R u s with ha'
  have ha : a ∈ (quiver R).diagrams k [u, s] [s, u] := crossing_mem u s
  have hb := (bendLeft_crossing R P (lam + R.seqWeight []) u s).whisker [u] []
  have hl : (quiver R).slice k [] (cap u) [s] ∈ (quiver R).diagrams k [u, u.swap, s] [s] :=
    generator_mem_diagrams [] (cap u) [s]
  refine Congr.trans ?_ (Congr.mul_right hb hl)
  have e : (quiver R).whisker k [u] [] (bendLeft k R u s a) *
      (quiver R).slice k [] (cap u) [s] =
      (quiver R).slice k [u] (cup u.swap) [s, u.swap] *
        ((quiver R).whisker k [u, u.swap] [u.swap] a *
          ((quiver R).slice k [u, u.swap, s] (cap u) [] *
            (quiver R).slice k [] (cap u) [s])) := by
    simp [bendLeft, whisker_slice, whisker_whisker, mul_assoc]
  have h₁ : (presentation R P).Congr lam [u, u.swap, s, u, u.swap] [s]
      ((quiver R).slice k [u, u.swap, s] (cap u) [] * (quiver R).slice k [] (cap u) [s])
      ((quiver R).slice k [] (cap u) [s, u, u.swap] * (quiver R).slice k [s] (cap u) []) := by
    simpa [Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [s] [] (cap u) (cap u)).symm
  have h₂ : (presentation R P).Congr lam [u, u.swap, u, s, u.swap] [s, u, u.swap]
      ((quiver R).whisker k [u, u.swap] [u.swap] a *
        (quiver R).slice k [] (cap u) [s, u, u.swap])
      ((quiver R).slice k [] (cap u) [u, s, u.swap] * (quiver R).whisker k [] [u.swap] a) := by
    simpa [Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [u.swap] (cap u) ha).symm
  have h₃ : (presentation R P).Congr lam [u, s, u.swap] [u, s, u.swap]
      ((quiver R).slice k [u] (cup u.swap) [s, u.swap] *
        (quiver R).slice k [] (cap u) [u, s, u.swap]) 1 := by
    simpa using zigzagRight_whisker (R := R) (P := P) (lam := lam) [] [s, u.swap] u
  have hr : (quiver R).slice k [s] (cap u) [] ∈ (quiver R).diagrams k [s, u, u.swap] [s] :=
    generator_mem_diagrams [s] (cap u) []
  have hc : (quiver R).slice k [u] (cup u.swap) [s, u.swap] ∈
      (quiver R).diagrams k [u, s, u.swap] [u, u.swap, u, s, u.swap] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [u] (cup u.swap) [s, u.swap]
  have hm : (quiver R).whisker k [u, u.swap] [u.swap] a ∈
      (quiver R).diagrams k [u, u.swap, u, s, u.swap] [u, u.swap, s, u, u.swap] := by
    simpa using whisker_mem_diagrams [u, u.swap] [u.swap] ha
  have hm' : (quiver R).whisker k [] [u.swap] a ∈
      (quiver R).diagrams k [u, s, u.swap] [s, u, u.swap] := by
    simpa using whisker_mem_diagrams [] [u.swap] ha
  rw [e]
  refine Congr.symm ((Congr.mul_left (S := presentation R P) hc
      ((Congr.mul_left (S := presentation R P)
      hm h₁).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans (h₂.mul_right hr)))).trans ?_)
  refine (Congr.of_eq (by simp [mul_assoc])).trans
    ((h₃.mul_right (mul_mem_diagrams hm' hr)).trans ?_)
  exact Congr.of_eq (one_mul _)

end CategorifiedQuantumGroup

end Canon

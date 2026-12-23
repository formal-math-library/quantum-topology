import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.Crossing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.NormalForm

/-!
# Moves that lose crossings

Moving a dot through a crossing, undoing a double crossing and undoing a curl change a diagram
into diagrams without crossings, for all orientations of the strands.

## Main results

* `Canon.CategorifiedQuantumGroup.cup_mul_dotAt`, `dotAt_mul_cap`: dots slide along strands.
* `Canon.CategorifiedQuantumGroup.dot_crossing_left_mem`, `dot_crossing_right_mem`,
  `crossing_mul_crossing_mem`, `curlRight_mem`, `crossing_mul_cap_mem`,
  `cup_mul_crossing_mem`.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y z : SignedSequence I} {m n : ℕ}
  {a b : (quiver R).DiagramAlgebra k}

/-! ### Diagrams without crossings -/

/-- Stacking a diagram without crossings below keeps the bound on crossings. -/
lemma mul_zero_left_mem (ha : a ∈ crossingLE R P lam 0 x y) (hb : b ∈ crossingLE R P lam m y z) :
    a * b ∈ crossingLE R P lam m x z := by
  simpa using mul_mem_crossingLE ha hb

/-- Stacking a diagram without crossings above keeps the bound on crossings. -/
lemma mul_zero_right_mem (ha : a ∈ crossingLE R P lam m x y) (hb : b ∈ crossingLE R P lam 0 y z) :
    a * b ∈ crossingLE R P lam m x z := by
  simpa using mul_mem_crossingLE ha hb

private lemma pow_mem_zero (ha : a ∈ crossingLE R P lam 0 x x) (n : ℕ) :
    a ^ n ∈ crossingLE R P lam 0 x x := by
  simpa using pow_mem_crossingLE ha n

lemma cup_mem_crossingLE (l : SignedSequence I) (s : SignedIndex I) (r : SignedSequence I) :
    (quiver R).slice k l (cup s) r ∈ crossingLE R P lam m (l ++ r) (l ++ [s, s.swap] ++ r) :=
  slice_mem_crossingLE l (cup s) r (by simp [Generator.source]) rfl (Nat.zero_le m)

lemma cap_mem_crossingLE (l : SignedSequence I) (s : SignedIndex I) (r : SignedSequence I) :
    (quiver R).slice k l (cap s) r ∈ crossingLE R P lam m (l ++ [s, s.swap] ++ r) (l ++ r) :=
  slice_mem_crossingLE l (cap s) r rfl (by simp [Generator.target]) (Nat.zero_le m)

lemma clockwiseCircle_mem_crossingLE (lam : X) (i : I) (m : ℕ) :
    clockwiseCircle k R i m ∈ crossingLE R P lam 0 [] [] :=
  mul_zero_right_mem (mul_zero_left_mem (cup_mem_crossingLE [] (pos i) [])
    (pow_mem_zero (dotAt_mem_crossingLE [] (pos i) [neg i] rfl) m))
    (cap_mem_crossingLE [] (pos i) [])

lemma counterclockwiseCircle_mem_crossingLE (lam : X) (i : I) (m : ℕ) :
    counterclockwiseCircle k R i m ∈ crossingLE R P lam 0 [] [] :=
  mul_zero_right_mem (mul_zero_left_mem (cup_mem_crossingLE [] (neg i) [])
    (pow_mem_zero (dotAt_mem_crossingLE [neg i] (pos i) [] rfl) m))
    (cap_mem_crossingLE [] (neg i) [])

lemma clockwiseBubble_mem_crossingLE (lam : X) (i : I) (w : X) (j : ℕ) :
    clockwiseBubble k R i w j ∈ crossingLE R P lam 0 [] [] := by
  unfold clockwiseBubble
  split_ifs with h
  · exact clockwiseCircle_mem_crossingLE lam i _
  · clear h
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simpa [fakeClockwiseBubble] using one_mem_crossingLE []
      | succ j =>
        rw [fakeClockwiseBubble]
        exact neg_mem (Submodule.sum_mem _ fun l _ =>
          mul_zero_right_mem (ih l l.2) (counterclockwiseCircle_mem_crossingLE lam i _))

lemma counterclockwiseBubble_mem_crossingLE (lam : X) (i : I) (w : X) (j : ℕ) :
    counterclockwiseBubble k R i w j ∈ crossingLE R P lam 0 [] [] := by
  unfold counterclockwiseBubble
  split_ifs with h
  · exact counterclockwiseCircle_mem_crossingLE lam i _
  · clear h
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simpa [fakeCounterclockwiseBubble] using one_mem_crossingLE []
      | succ j =>
        rw [fakeCounterclockwiseBubble]
        exact neg_mem (Submodule.sum_mem _ fun l _ =>
          mul_zero_right_mem (ih l l.2) (clockwiseCircle_mem_crossingLE lam i _))

lemma nestedCup_mem_crossingLE (x : SignedSequence I) :
    nestedCup k R x ∈ crossingLE R P lam 0 [] (x ++ swapReverse x) := by
  induction x generalizing lam with
  | nil => exact one_mem_crossingLE []
  | cons s x ih =>
    refine mul_zero_left_mem (cup_mem_crossingLE [] s []) ?_
    simpa using whisker_mem_crossingLE [s] [s.swap] (mu := lam + R.seqWeight [s.swap]) rfl ih

lemma nestedCap_mem_crossingLE (x : SignedSequence I) :
    nestedCap k R x ∈ crossingLE R P lam 0 (x ++ swapReverse x) [] := by
  induction x generalizing lam with
  | nil => exact one_mem_crossingLE []
  | cons s x ih =>
    refine mul_zero_right_mem ?_ (cap_mem_crossingLE [] s [])
    simpa using whisker_mem_crossingLE [s] [s.swap] (mu := lam + R.seqWeight [s.swap]) rfl ih

/-- Rotation keeps the bound on crossings. -/
lemma rotate_mem_crossingLE (ha : a ∈ crossingLE R P (lam + R.seqWeight (swapReverse x)) m x y) :
    rotate k R x y a ∈ crossingLE R P lam m (swapReverse y) (swapReverse x) := by
  rw [rotate_apply]
  refine mul_zero_left_mem (y := swapReverse y ++ x ++ swapReverse x) ?_
    (mul_zero_right_mem (whisker_mem_crossingLE (swapReverse y) (swapReverse x) rfl ha) ?_)
  · simpa using whisker_mem_crossingLE (lam := lam) (swapReverse y) [] (mu := lam) (by simp)
      (nestedCup_mem_crossingLE (k := k) (R := R) (P := P) x)
  · simpa using whisker_mem_crossingLE [] (swapReverse x) rfl
      (nestedCap_mem_crossingLE (k := k) (R := R) (P := P) (swapReverse y))

/-- Bending to the right keeps the bound on crossings. -/
lemma bendRight_mem_crossingLE {s t : SignedIndex I}
    (ha : a ∈ crossingLE R P (lam + R.seqWeight [t.swap]) m [s, t] [t, s]) :
    bendRight k R s t a ∈ crossingLE R P lam m [t.swap, s] [s, t.swap] := by
  refine mul_zero_right_mem (y := [t.swap, t, s, t.swap]) (mul_zero_left_mem
    (y := [t.swap, s, t, t.swap]) ?_ ?_) ?_
  · simpa using cup_mem_crossingLE (k := k) (R := R) (P := P) [t.swap, s] t []
  · simpa using whisker_mem_crossingLE [t.swap] [t.swap] rfl ha
  · simpa using cap_mem_crossingLE (k := k) (R := R) (P := P) [] t.swap [s, t.swap]

/-! ### Dots -/

variable (R P) in
/-- A dot slides across a cup. -/
lemma cup_mul_dotAt (lam : X) (s : SignedIndex I) :
    (presentation R P).Congr lam [] [s, s.swap]
      ((quiver R).slice k [] (cup s) [] * dotAt k R [] s [s.swap])
      ((quiver R).slice k [] (cup s) [] * dotAt k R [s] s.swap []) := by
  have hd : ∀ (l r : SignedSequence I) (t : SignedIndex I),
      (quiver R).slice k l (dot t) r ∈ (quiver R).diagrams k (l ++ [t] ++ r) (l ++ [t] ++ r) :=
    fun l r t => generator_mem_diagrams l (dot t) r
  have hcup : (quiver R).slice k [] (cup s) [] ∈ (quiver R).diagrams k [] [s, s.swap] :=
    generator_mem_diagrams [] (cup s) []
  cases s with
  | pos i =>
    have h₁ : (presentation R P).Congr lam [pos i, neg i] [pos i, neg i]
        ((quiver R).slice k [pos i, neg i] (cup (pos i)) [] *
          (quiver R).slice k [pos i, neg i] (dot (pos i)) [neg i] *
          (quiver R).slice k [pos i] (cap (neg i)) [neg i])
        (dotAt k R [pos i] (neg i) []) := by
      simpa [dotAt, whisker_slice] using (congr_of_localRelation
        (LocalRelation.dotCyclicRight (R := R) (P := P) (lam + R.seqWeight []) i)).whisker [pos i]
            []
    refine Congr.trans ?_ (Congr.mul_left (S := presentation R P) hcup h₁)
    have e : (quiver R).slice k [] (cup (pos i)) [] *
        ((quiver R).slice k [pos i, neg i] (cup (pos i)) [] *
          (quiver R).slice k [pos i, neg i] (dot (pos i)) [neg i] *
          (quiver R).slice k [pos i] (cap (neg i)) [neg i]) =
        ((quiver R).slice k [] (cup (pos i)) [] *
            (quiver R).slice k [pos i, neg i] (cup (pos i)) []) *
          ((quiver R).slice k [pos i, neg i] (dot (pos i)) [neg i] *
            (quiver R).slice k [pos i] (cap (neg i)) [neg i]) := by
      simp [mul_assoc]
    have s₁ : (presentation R P).Congr lam [] [pos i, neg i, pos i, neg i]
        ((quiver R).slice k [] (cup (pos i)) [] *
          (quiver R).slice k [pos i, neg i] (cup (pos i)) [])
        ((quiver R).slice k [] (cup (pos i)) [] *
          (quiver R).slice k [] (cup (pos i)) [pos i, neg i]) := by
      simpa [Generator.source, Generator.target] using
        slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cup (pos i)) (cup (pos i))
    have s₂ : (presentation R P).Congr lam [pos i, neg i] [pos i, neg i, pos i, neg i]
        ((quiver R).slice k [] (cup (pos i)) [pos i, neg i] *
          (quiver R).slice k [pos i, neg i] (dot (pos i)) [neg i])
        ((quiver R).slice k [] (dot (pos i)) [neg i] *
          (quiver R).slice k [] (cup (pos i)) [pos i, neg i]) := by
      simpa [Generator.source, Generator.target] using
        slide_slices (R := R) (P := P) (lam := lam) [] [] [neg i] (cup (pos i)) (dot (pos i))
    have s₃ : (presentation R P).Congr lam [pos i, neg i] [pos i, neg i]
        ((quiver R).slice k [] (cup (pos i)) [pos i, neg i] *
          (quiver R).slice k [pos i] (cap (neg i)) [neg i]) 1 := by
      simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [] [neg i] (pos i)
    have hcap : (quiver R).slice k [pos i] (cap (neg i)) [neg i] ∈
        (quiver R).diagrams k [pos i, neg i, pos i, neg i] [pos i, neg i] :=
      generator_mem_diagrams [pos i] (cap (neg i)) [neg i]
    rw [e]
    refine Congr.symm ((s₁.mul_right (mul_mem_diagrams (hd [pos i, neg i] [neg i] (pos i))
      hcap)).trans ((Congr.of_eq (by simp [mul_assoc])).trans
          ((Congr.mul_left (S := presentation R P)
          hcup
      ((s₂.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
        (Congr.mul_left (S := presentation R P) (hd [] [neg i] (pos i)) s₃)))).trans ?_)))
    exact Congr.of_eq (by simp [dotAt])
  | neg i =>
    have h₁ : (presentation R P).Congr lam [neg i, pos i] [neg i, pos i]
        ((quiver R).slice k [] (cup (neg i)) [neg i, pos i] *
          (quiver R).slice k [neg i] (dot (pos i)) [neg i, pos i] *
          (quiver R).slice k [neg i] (cap (pos i)) [pos i])
        (dotAt k R [] (neg i) [pos i]) := by
      simpa [dotAt, whisker_slice] using (congr_of_localRelation
        (LocalRelation.dotCyclicLeft (R := R) (P := P) (lam + R.seqWeight [pos i]) i)).whisker []
            [pos i]
    refine Congr.trans (Congr.mul_left (S := presentation R P) hcup h₁.symm) ?_
    have e : (quiver R).slice k [] (cup (neg i)) [] *
        ((quiver R).slice k [] (cup (neg i)) [neg i, pos i] *
          (quiver R).slice k [neg i] (dot (pos i)) [neg i, pos i] *
          (quiver R).slice k [neg i] (cap (pos i)) [pos i]) =
        ((quiver R).slice k [] (cup (neg i)) [] *
            (quiver R).slice k [] (cup (neg i)) [neg i, pos i]) *
          ((quiver R).slice k [neg i] (dot (pos i)) [neg i, pos i] *
            (quiver R).slice k [neg i] (cap (pos i)) [pos i]) := by
      simp [mul_assoc]
    have s₁ : (presentation R P).Congr lam [] [neg i, pos i, neg i, pos i]
        ((quiver R).slice k [] (cup (neg i)) [] *
          (quiver R).slice k [] (cup (neg i)) [neg i, pos i])
        ((quiver R).slice k [] (cup (neg i)) [] *
          (quiver R).slice k [neg i, pos i] (cup (neg i)) []) := by
      simpa [Generator.source, Generator.target] using
        (slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cup (neg i)) (cup (neg i))).symm
    have s₂ : (presentation R P).Congr lam [neg i, pos i] [neg i, pos i, neg i, pos i]
        ((quiver R).slice k [neg i, pos i] (cup (neg i)) [] *
          (quiver R).slice k [neg i] (dot (pos i)) [neg i, pos i])
        ((quiver R).slice k [neg i] (dot (pos i)) [] *
          (quiver R).slice k [neg i, pos i] (cup (neg i)) []) := by
      simpa [Generator.source, Generator.target] using
        (slide_slices (R := R) (P := P) (lam := lam) [neg i] [] [] (dot (pos i)) (cup (neg i))).symm
    have s₃ : (presentation R P).Congr lam [neg i, pos i] [neg i, pos i]
        ((quiver R).slice k [neg i, pos i] (cup (neg i)) [] *
          (quiver R).slice k [neg i] (cap (pos i)) [pos i]) 1 := by
      simpa using zigzagRight_whisker (R := R) (P := P) (lam := lam) [neg i] [] (pos i)
    have hcap : (quiver R).slice k [neg i] (cap (pos i)) [pos i] ∈
        (quiver R).diagrams k [neg i, pos i, neg i, pos i] [neg i, pos i] :=
      generator_mem_diagrams [neg i] (cap (pos i)) [pos i]
    rw [e]
    refine (s₁.mul_right (mul_mem_diagrams (hd [neg i] [neg i, pos i] (pos i))
      hcap)).trans ((Congr.of_eq (by simp [mul_assoc])).trans
          ((Congr.mul_left (S := presentation R P)
          hcup
      ((s₂.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
        (Congr.mul_left (S := presentation R P) (hd [neg i] [] (pos i)) s₃)))).trans ?_))
    exact Congr.of_eq (by simp [dotAt])

variable (R P) in
/-- A dot slides across a cap. -/
lemma dotAt_mul_cap (lam : X) (s : SignedIndex I) :
    (presentation R P).Congr lam [s, s.swap] []
      (dotAt k R [] s [s.swap] * (quiver R).slice k [] (cap s) [])
      (dotAt k R [s] s.swap [] * (quiver R).slice k [] (cap s) []) := by
  have h₁ : (presentation R P).Congr lam [s, s.swap] [s, s.swap, s, s.swap]
      ((quiver R).slice k [s] (cup s.swap) [s.swap] *
        (quiver R).slice k [s] (dot s.swap) [s, s.swap])
      ((quiver R).slice k [s] (cup s.swap) [s.swap] *
        (quiver R).slice k [s, s.swap] (dot s) [s.swap]) := by
    simpa [dotAt, whisker_slice] using
      (cup_mul_dotAt R P (lam + R.seqWeight [s.swap]) s.swap).whisker [s] [s.swap]
  have hd : ∀ (l r : SignedSequence I) (t : SignedIndex I),
      (quiver R).slice k l (dot t) r ∈ (quiver R).diagrams k (l ++ [t] ++ r) (l ++ [t] ++ r) :=
    fun l r t => generator_mem_diagrams l (dot t) r
  have hcc : ∀ r l : SignedSequence I, (quiver R).slice k l (cap s) r ∈
      (quiver R).diagrams k (l ++ [s, s.swap] ++ r) (l ++ r) := fun r l => by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) l (cap s) r
  have hu : (quiver R).slice k [s] (cup s.swap) [s.swap] ∈
      (quiver R).diagrams k [s, s.swap] [s, s.swap, s, s.swap] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [s] (cup s.swap) [s.swap]
  have hcaps : (quiver R).slice k [] (cap s) [s, s.swap] * (quiver R).slice k [] (cap s) [] ∈
      (quiver R).diagrams k [s, s.swap, s, s.swap] [] :=
    mul_mem_diagrams (by simpa using hcc [s, s.swap] []) (by simpa using hcc [] [])
  have hcaps' : (presentation R P).Congr lam [s, s.swap, s, s.swap] []
      ((quiver R).slice k [] (cap s) [s, s.swap] * (quiver R).slice k [] (cap s) [])
      ((quiver R).slice k [s, s.swap] (cap s) [] * (quiver R).slice k [] (cap s) []) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cap s) (cap s)
  have z₁ : (presentation R P).Congr lam [s, s.swap] [s, s.swap]
      ((quiver R).slice k [s] (cup s.swap) [s.swap] *
        (quiver R).slice k [] (cap s) [s, s.swap]) 1 := by
    simpa using zigzagRight_whisker (R := R) (P := P) (lam := lam) [] [s.swap] s
  have z₂ : (presentation R P).Congr lam [s, s.swap] [s, s.swap]
      ((quiver R).slice k [s] (cup s.swap) [s.swap] *
        (quiver R).slice k [s, s.swap] (cap s) []) 1 := by
    simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [s] [] s.swap
  have d₁ : (presentation R P).Congr lam [s, s.swap, s, s.swap] [s, s.swap]
      ((quiver R).slice k [s] (dot s.swap) [s, s.swap] * (quiver R).slice k [s, s.swap] (cap s) [])
      ((quiver R).slice k [s, s.swap] (cap s) [] * (quiver R).slice k [s] (dot s.swap) []) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [s] [] [] (dot s.swap) (cap s)
  have d₂ : (presentation R P).Congr lam [s, s.swap, s, s.swap] [s, s.swap]
      ((quiver R).slice k [s, s.swap] (dot s) [s.swap] * (quiver R).slice k [] (cap s) [s, s.swap])
      ((quiver R).slice k [] (cap s) [s, s.swap] * (quiver R).slice k [] (dot s) [s.swap]) := by
    simpa [Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [] [s.swap] (cap s) (dot s)).symm
  have A := Congr.mul_right h₁ hcaps
  have hA₁ : (presentation R P).Congr lam [s, s.swap] []
      ((quiver R).slice k [s] (cup s.swap) [s.swap] *
          (quiver R).slice k [s] (dot s.swap) [s, s.swap] *
        ((quiver R).slice k [] (cap s) [s, s.swap] * (quiver R).slice k [] (cap s) []))
      (dotAt k R [s] s.swap [] * (quiver R).slice k [] (cap s) []) := by
    refine (Congr.mul_left (S := presentation R P)
        (mul_mem_diagrams hu (hd [s] [s, s.swap] s.swap)) hcaps').trans
      ((Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) hu
        (d₁.mul_right (hcc [] []))).trans ((Congr.of_eq (by simp [mul_assoc])).trans
          ((z₂.mul_right (mul_mem_diagrams (hd [s] [] s.swap) (hcc [] []))).trans ?_))))
    exact Congr.of_eq (by simp [dotAt])
  have hA₂ : (presentation R P).Congr lam [s, s.swap] []
      ((quiver R).slice k [s] (cup s.swap) [s.swap] *
          (quiver R).slice k [s, s.swap] (dot s) [s.swap] *
        ((quiver R).slice k [] (cap s) [s, s.swap] * (quiver R).slice k [] (cap s) []))
      (dotAt k R [] s [s.swap] * (quiver R).slice k [] (cap s) []) := by
    refine (Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) hu
        (d₂.mul_right (hcc [] []))).trans ((Congr.of_eq (by simp [mul_assoc])).trans
          ((z₁.mul_right (mul_mem_diagrams (hd [] [s.swap] s) (hcc [] []))).trans ?_)))
    exact Congr.of_eq (by simp [dotAt])
  exact hA₂.symm.trans (A.symm.trans hA₁)

/-- Bending turns a dot slide on the left strand into one on the right strand. -/
lemma bendRight_dotLeft (lam : X) (s t : SignedIndex I)
    (ha : a ∈ (quiver R).diagrams k [s, t] [t, s]) :
    (presentation R P).Congr lam [t.swap, s] [s, t.swap]
      (bendRight k R s t (dotAt k R [] s [t] * a - a * dotAt k R [t] s []))
      (dotAt k R [t.swap] s [] * bendRight k R s t a -
        bendRight k R s t a * dotAt k R [] s [t.swap]) := by
  set u := (quiver R).slice k [t.swap, s] (cup t) [] with hu
  set w := (quiver R).whisker k [t.swap] [t.swap] a with hw
  set c := (quiver R).slice k [] (cap t.swap) [s, t.swap] with hc
  have hum : u ∈ (quiver R).diagrams k [t.swap, s] [t.swap, s, t, t.swap] :=
    generator_mem_diagrams [t.swap, s] (cup t) []
  have hwm : w ∈ (quiver R).diagrams k [t.swap, s, t, t.swap] [t.swap, t, s, t.swap] :=
    by simpa [hw] using whisker_mem_diagrams [t.swap] [t.swap] ha
  have hcm : c ∈ (quiver R).diagrams k [t.swap, t, s, t.swap] [s, t.swap] := by
    simpa [hc, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap t.swap) [s, t.swap]
  have e : bendRight k R s t (dotAt k R [] s [t] * a - a * dotAt k R [t] s []) =
      u * (quiver R).slice k [t.swap] (dot s) [t, t.swap] * (w * c) -
        u * w * ((quiver R).slice k [t.swap, t] (dot s) [t.swap] * c) := by
    simp [bendRight, dotAt, whisker_slice, mul_sub, sub_mul, mul_assoc, hu, hw, hc]
  have h₁ : (presentation R P).Congr lam [t.swap, s] [t.swap, s, t, t.swap]
      (u * (quiver R).slice k [t.swap] (dot s) [t, t.swap])
      (dotAt k R [t.swap] s [] * u) := by
    simpa [hu, dotAt, Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [t.swap] [] [] (dot s) (cup t)).symm
  have h₂ : (presentation R P).Congr lam [t.swap, t, s, t.swap] [s, t.swap]
      ((quiver R).slice k [t.swap, t] (dot s) [t.swap] * c) (c * dotAt k R [] s [t.swap]) := by
    simpa [hc, dotAt, Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [] [t.swap] (cap t.swap) (dot s)).symm
  rw [e]
  refine Congr.sub ((h₁.mul_right (mul_mem_diagrams hwm hcm)).trans ?_)
    ((Congr.mul_left (S := presentation R P) (mul_mem_diagrams hum hwm) h₂).trans ?_)
  · exact Congr.of_eq (by simp [bendRight, hu, hw, hc, mul_assoc])
  · exact Congr.of_eq (by simp [bendRight, hu, hw, hc, mul_assoc])

/-- Bending turns a dot slide on the right strand into one on the left strand. -/
lemma bendRight_dotRight (lam : X) (s t : SignedIndex I)
    (ha : a ∈ (quiver R).diagrams k [s, t] [t, s]) :
    (presentation R P).Congr lam [t.swap, s] [s, t.swap]
      (bendRight k R s t (dotAt k R [s] t [] * a - a * dotAt k R [] t [s]))
      (bendRight k R s t a * dotAt k R [s] t.swap [] -
        dotAt k R [] t.swap [s] * bendRight k R s t a) := by
  set u := (quiver R).slice k [t.swap, s] (cup t) [] with hu
  set w := (quiver R).whisker k [t.swap] [t.swap] a with hw
  set c := (quiver R).slice k [] (cap t.swap) [s, t.swap] with hc
  have hum : u ∈ (quiver R).diagrams k [t.swap, s] [t.swap, s, t, t.swap] :=
    generator_mem_diagrams [t.swap, s] (cup t) []
  have hwm : w ∈ (quiver R).diagrams k [t.swap, s, t, t.swap] [t.swap, t, s, t.swap] :=
    by simpa [hw] using whisker_mem_diagrams [t.swap] [t.swap] ha
  have hcm : c ∈ (quiver R).diagrams k [t.swap, t, s, t.swap] [s, t.swap] := by
    simpa [hc, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap t.swap) [s, t.swap]
  have e : bendRight k R s t (dotAt k R [s] t [] * a - a * dotAt k R [] t [s]) =
      u * (quiver R).slice k [t.swap, s] (dot t) [t.swap] * (w * c) -
        u * w * ((quiver R).slice k [t.swap] (dot t) [s, t.swap] * c) := by
    simp [bendRight, dotAt, whisker_slice, mul_sub, sub_mul, mul_assoc, hu, hw, hc]
  have g₁ : (presentation R P).Congr lam [t.swap, s] [t.swap, s, t, t.swap]
      (u * (quiver R).slice k [t.swap, s] (dot t) [t.swap])
      (u * (quiver R).slice k [t.swap, s, t] (dot t.swap) []) := by
    simpa [hu, dotAt, whisker_slice] using
      ((cup_mul_dotAt R P (lam + R.seqWeight []) t).whisker [t.swap, s] [])
  have g₂ : (presentation R P).Congr lam [t.swap, s, t, t.swap] [t.swap, t, s, t.swap]
      ((quiver R).slice k [t.swap, s, t] (dot t.swap) [] * w)
      (w * (quiver R).slice k [t.swap, t, s] (dot t.swap) []) := by
    simpa [hw, Generator.source, Generator.target] using
      (slide_slice_right (R := R) (P := P) (lam := lam) [t.swap] [] [] (dot t.swap) ha).symm
  have g₃ : (presentation R P).Congr lam [t.swap, t, s, t.swap] [s, t.swap]
      ((quiver R).slice k [t.swap, t, s] (dot t.swap) [] * c) (c * dotAt k R [s] t.swap []) := by
    simpa [hc, dotAt, Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [s] [] (cap t.swap) (dot t.swap)).symm
  have g₄ : (presentation R P).Congr lam [t.swap, t, s, t.swap] [s, t.swap]
      ((quiver R).slice k [t.swap] (dot t) [s, t.swap] * c)
      ((quiver R).slice k [] (dot t.swap) [t, s, t.swap] * c) := by
    simpa [hc, dotAt, whisker_slice] using
      ((dotAt_mul_cap R P (lam + R.seqWeight [s, t.swap]) t.swap).whisker [] [s, t.swap]).symm
  have g₅ : (presentation R P).Congr lam [t.swap, s, t, t.swap] [t.swap, t, s, t.swap]
      (w * (quiver R).slice k [] (dot t.swap) [t, s, t.swap])
      ((quiver R).slice k [] (dot t.swap) [s, t, t.swap] * w) := by
    simpa [hw, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [t.swap] (dot t.swap) ha).symm
  have g₆ : (presentation R P).Congr lam [t.swap, s] [t.swap, s, t, t.swap]
      (u * (quiver R).slice k [] (dot t.swap) [s, t, t.swap])
      (dotAt k R [] t.swap [s] * u) := by
    simpa [hu, dotAt, Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [s] [] (dot t.swap) (cup t)).symm
  have hd : (quiver R).slice k [t.swap, s, t] (dot t.swap) [] ∈
      (quiver R).diagrams k [t.swap, s, t, t.swap] [t.swap, s, t, t.swap] :=
    generator_mem_diagrams [t.swap, s, t] (dot t.swap) []
  rw [e]
  refine Congr.sub ((g₁.mul_right (mul_mem_diagrams hwm hcm)).trans
    ((Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) hum
      ((g₂.mul_right hcm).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
        (Congr.mul_left (S := presentation R P) hwm g₃)))).trans ?_)))
    ((Congr.mul_left (S := presentation R P) (mul_mem_diagrams hum hwm) g₄).trans
      ((Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) hum
        (g₅.mul_right hcm)).trans ((Congr.of_eq (by simp [mul_assoc])).trans
          ((g₆.mul_right (mul_mem_diagrams hwm hcm)).trans ?_)))))
  · exact Congr.of_eq (by simp [bendRight, hu, hw, hc, mul_assoc])
  · exact Congr.of_eq (by simp [bendRight, hu, hw, hc, mul_assoc])

variable [P.IsCyclic]

variable (R P) in
/-- Dot slides for the strands of a crossing. -/
private def DotSlides (lam : X) (s t : SignedIndex I) : Prop :=
  dotAt k R [] s [t] * crossing k R s t - crossing k R s t * dotAt k R [t] s [] ∈
      crossingLE R P lam 0 [s, t] [t, s] ∧
    dotAt k R [s] t [] * crossing k R s t - crossing k R s t * dotAt k R [] t [s] ∈
      crossingLE R P lam 0 [s, t] [t, s]

/-- Bending carries dot slides to the next orientation. -/
private lemma DotSlides.bend {s t : SignedIndex I}
    (h : DotSlides R P (lam + R.seqWeight [t.swap]) s t) : DotSlides R P lam t.swap s := by
  have hx := crossing_mem (k := k) (R := R) s t
  have hb := bendRight_crossing R P lam s t
  have hd : ∀ (l r : SignedSequence I) (u : SignedIndex I),
      dotAt k R l u r ∈ (quiver R).diagrams k (l ++ [u] ++ r) (l ++ [u] ++ r) :=
    fun l r u => generator_mem_diagrams l (dot u) r
  constructor
  · have h' := neg_mem (bendRight_mem_crossingLE h.2)
    refine mem_crossingLE_of_congr h' (Congr.symm ?_)
    have e := ((bendRight_dotRight (R := R) (P := P) lam s t hx).trans (Congr.sub
      (hb.mul_right (hd [s] [] t.swap)) (Congr.mul_left (S := presentation R P)
          (hd [] [s] t.swap) hb)))
    have e' := (Congr.refl (S := presentation R P) (lam := lam) (x := [t.swap, s])
        (y := [s, t.swap])
      (0 : (quiver R).DiagramAlgebra k)).sub e
    simpa using e'
  · refine mem_crossingLE_of_congr (bendRight_mem_crossingLE h.1) (Congr.symm ?_)
    exact (bendRight_dotLeft (R := R) (P := P) lam s t hx).trans (Congr.sub
      (Congr.mul_left (S := presentation R P)
          (hd [t.swap] [] s) hb) (hb.mul_right (hd [] [t.swap] s)))

omit [P.IsCyclic] in
variable (R P) in
private lemma dotSlides_up (lam : X) (i j : I) : DotSlides R P lam (pos i) (pos j) := by
  have h0 : ∀ {a b : (quiver R).DiagramAlgebra k},
      (presentation R P).Congr lam [pos i, pos j] [pos j, pos i] a b →
      a - b ∈ crossingLE R P lam 0 [pos i, pos j] [pos j, pos i] :=
    fun h => relations_le_crossingLE h
  rcases eq_or_ne i j with rfl | hij
  · have h₁ := congr_of_localRelation (LocalRelation.nilHeckeLeft (R := R) (P := P) lam i)
    have h₂ := congr_of_localRelation (LocalRelation.nilHeckeRight (R := R) (P := P) lam i)
    refine ⟨mem_crossingLE_of_congr (one_mem_crossingLE _) h₁,
      mem_crossingLE_of_congr (neg_mem (one_mem_crossingLE _)) ?_⟩
    have h := (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i, pos i])
      (y := [pos i, pos i]) (0 : (quiver R).DiagramAlgebra k)).sub h₂
    simpa [crossing] using h
  · exact ⟨h0 (congr_of_localRelation (LocalRelation.dotSlideLeft (R := R) (P := P) lam hij)),
      h0 (congr_of_localRelation (LocalRelation.dotSlideRight (R := R) (P := P) lam hij))⟩

variable (R P) in
private lemma dotSlides (lam : X) (s t : SignedIndex I) : DotSlides R P lam s t := by
  have h₁ : ∀ (lam : X) (i j : I), DotSlides R P lam (neg j) (pos i) := fun lam i j =>
    DotSlides.bend (s := pos i) (t := pos j) (dotSlides_up R P _ i j)
  have h₂ : ∀ (lam : X) (i j : I), DotSlides R P lam (neg i) (neg j) := fun lam i j =>
    DotSlides.bend (s := neg j) (t := pos i) (h₁ _ i j)
  cases s with
  | pos i =>
    cases t with
    | pos j => exact dotSlides_up R P lam i j
    | neg j => exact DotSlides.bend (s := neg j) (t := neg i) (h₂ _ j i)
  | neg i =>
    cases t with
    | pos j => exact h₁ lam j i
    | neg j => exact h₂ lam i j

variable (R P) in
/-- A dot on the left strand slides through a crossing up to diagrams without crossings. -/
lemma dot_crossing_left_mem (lam : X) (s t : SignedIndex I) :
    dotAt k R [] s [t] * crossing k R s t - crossing k R s t * dotAt k R [t] s [] ∈
      crossingLE R P lam 0 [s, t] [t, s] :=
  (dotSlides R P lam s t).1

variable (R P) in
/-- A dot on the right strand slides through a crossing up to diagrams without crossings. -/
lemma dot_crossing_right_mem (lam : X) (s t : SignedIndex I) :
    dotAt k R [s] t [] * crossing k R s t - crossing k R s t * dotAt k R [] t [s] ∈
      crossingLE R P lam 0 [s, t] [t, s] :=
  (dotSlides R P lam s t).2

/-! ### Double crossings -/

variable (R P) in
/-- A double crossing equals diagrams without crossings. -/
lemma crossing_mul_crossing_mem (lam : X) (s t : SignedIndex I) :
    crossing k R s t * crossing k R t s ∈ crossingLE R P lam 0 [s, t] [s, t] := by
  have hev : ∀ (lam : X) (i j : I),
      (quiver R).slice k [] (crossUp i j) [] * (quiver R).slice k [] (crossUp j i) [] ∈
        crossingLE R P lam 0 [pos i, pos j] [pos i, pos j] := fun lam i j => by
    refine mem_crossingLE_of_congr (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (mul_zero_left_mem (pow_mem_zero (dotAt_mem_crossingLE [] (pos i) [pos j] rfl) _)
        (pow_mem_zero (dotAt_mem_crossingLE [pos i] (pos j) [] rfl) _)))
      (congr_of_localRelation (LocalRelation.crossSquare (R := R) (P := P) lam i j))
  have hone : ∀ {x : SignedSequence I} {a : (quiver R).DiagramAlgebra k},
      (presentation R P).Congr lam x x a 1 → a ∈ crossingLE R P lam 0 x x :=
    fun h => mem_crossingLE_of_congr (one_mem_crossingLE _) h
  cases s with
  | pos i =>
    cases t with
    | pos j => exact hev lam i j
    | neg j =>
      rcases eq_or_ne i j with rfl | hij
      · set S := ∑ a ∈ Finset.range (R.coroot i lam).toNat,
          ∑ b ∈ Finset.range ((R.coroot i lam).toNat - a),
            dotAt k R [] (pos i) [neg i] ^ a * (quiver R).slice k [] (cap (pos i)) [] *
              counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - 1 - a - b) *
              (quiver R).slice k [] (cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ b with hS
        have hSm : S ∈ crossingLE R P lam 0 [pos i, neg i] [pos i, neg i] := by
          refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
          exact mul_zero_right_mem (mul_zero_right_mem (mul_zero_right_mem (mul_zero_right_mem
            (pow_mem_zero (dotAt_mem_crossingLE [] (pos i) [neg i] rfl) a)
            (cap_mem_crossingLE [] (pos i) []))
            (counterclockwiseBubble_mem_crossingLE lam i lam _))
            (cup_mem_crossingLE [] (pos i) []))
            (pow_mem_zero (dotAt_mem_crossingLE [] (pos i) [neg i] rfl) b)
        have h := (congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i))
        rw [← hS] at h
        refine mem_crossingLE_of_congr (sub_mem hSm (one_mem_crossingLE _)) ?_
        have h' := h.sub (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i, neg i])
          (y := [pos i, neg i]) (1 - crossEF k R i i * crossFE k R i i))
        simpa [crossing, neg_add_eq_sub, sub_sub_sub_cancel_right] using h'
      · exact hone ((congr_of_localRelation (LocalRelation.mixedEF (R := R) (P := P) lam hij)).trans
          (Congr.of_eq (by simp)))
  | neg i =>
    cases t with
    | pos j =>
      rcases eq_or_ne i j with rfl | hij
      · set S := ∑ a ∈ Finset.range (-R.coroot i lam).toNat,
          ∑ b ∈ Finset.range ((-R.coroot i lam).toNat - a),
            dotAt k R [neg i] (pos i) [] ^ a * (quiver R).slice k [] (cap (neg i)) [] *
              clockwiseBubble k R i lam ((-R.coroot i lam).toNat - 1 - a - b) *
              (quiver R).slice k [] (cup (neg i)) [] * dotAt k R [neg i] (pos i) [] ^ b with hS
        have hSm : S ∈ crossingLE R P lam 0 [neg i, pos i] [neg i, pos i] := by
          refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
          exact mul_zero_right_mem (mul_zero_right_mem (mul_zero_right_mem (mul_zero_right_mem
            (pow_mem_zero (dotAt_mem_crossingLE [neg i] (pos i) [] rfl) a)
            (cap_mem_crossingLE [] (neg i) []))
            (clockwiseBubble_mem_crossingLE lam i lam _))
            (cup_mem_crossingLE [] (neg i) []))
            (pow_mem_zero (dotAt_mem_crossingLE [neg i] (pos i) [] rfl) b)
        have h := (congr_of_localRelation (LocalRelation.decomposeFE (R := R) (P := P) lam i))
        rw [← hS] at h
        refine mem_crossingLE_of_congr (sub_mem hSm (one_mem_crossingLE _)) ?_
        have h' := h.sub (Congr.refl (S := presentation R P) (lam := lam) (x := [neg i, pos i])
          (y := [neg i, pos i]) (1 - crossFE k R i i * crossEF k R i i))
        simpa [crossing, neg_add_eq_sub, sub_sub_sub_cancel_right] using h'
      · exact hone ((congr_of_localRelation (LocalRelation.mixedFE (R := R) (P := P) lam hij)).trans
          (Congr.of_eq (by simp)))
    | neg j =>
      have e : ∀ i j : I, (presentation R P).Congr lam [neg i, neg j] [neg j, neg i]
          (rotate k R [pos i, pos j] [pos j, pos i] ((quiver R).slice k [] (crossUp i j) []))
          ((quiver R).slice k [] (crossDown i j) []) := fun i j => by
        refine (Congr.of_eq ?_).trans
          ((congr_of_localRelation (LocalRelation.crossCyclicRight (R := R) (P := P) lam i j)).trans
            (Congr.of_eq (by simp)))
        simp [rotate_apply, nestedCup, nestedCap, whisker_slice, mul_assoc]
      have hu : ∀ i j : I, (quiver R).slice k [] (crossUp i j) [] ∈
          (quiver R).diagrams k [pos i, pos j] [pos j, pos i] :=
        fun i j => generator_mem_diagrams [] (crossUp i j) []
      have hr := rotate_mem_crossingLE (lam := lam)
        (hev (lam + R.seqWeight (swapReverse [pos j, pos i])) j i)
      refine mem_crossingLE_of_congr (y := [neg i, neg j]) (by simpa using hr) (Congr.symm ?_)
      refine (rotate_mul (hu j i) (hu i j)).symm.trans
        (((e i j).mul_right (rotate_mem (hu j i))).trans ?_)
      exact Congr.mul_left (S := presentation R P) (show (quiver R).slice k [] (crossDown i j) [] ∈
        (quiver R).diagrams k [neg i, neg j] [neg j, neg i] from
          generator_mem_diagrams [] (crossDown i j) []) (e j i)

/-! ### Curls -/

variable (R P) in
/-- A strand crossing itself over a cap equals diagrams without crossings if the curl does. -/
private lemma crossing_cap_of_curlLeft (lam : X) (s : SignedIndex I)
    (h : (quiver R).slice k [] (cup s.swap) [s] *
        (quiver R).whisker k [s.swap] [] (crossing k R s s) *
        (quiver R).slice k [] (cap s.swap) [s] ∈
      crossingLE R P (lam + R.seqWeight [s.swap]) 0 [s] [s]) :
    crossing k R s s.swap * (quiver R).slice k [] (cap s.swap) [] ∈
      crossingLE R P lam 0 [s, s.swap] [] := by
  have hcap : (quiver R).slice k [] (cap s.swap) [] ∈ (quiver R).diagrams k [s.swap, s] [] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap s.swap) []
  have h' := whisker_mem_crossingLE (lam := lam) [] [s.swap] rfl h
  have hm' := mul_zero_right_mem h' (cap_mem_crossingLE (k := k) [] s [])
  refine mem_crossingLE_of_congr (by simpa using hm') ?_
  refine ((bendLeft_crossing R P lam s s).symm.mul_right hcap).trans ?_
  have h₁ : (presentation R P).Congr lam [s.swap, s, s, s.swap] []
      ((quiver R).slice k [] (cap s.swap) [s, s.swap] * (quiver R).slice k [] (cap s) [])
      ((quiver R).slice k [s.swap, s] (cap s) [] * (quiver R).slice k [] (cap s.swap) []) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cap s.swap) (cap s)
  have hm : (quiver R).slice k [] (cup s.swap) [s, s.swap] *
      (quiver R).whisker k [s.swap] [s.swap] (crossing k R s s) ∈
      (quiver R).diagrams k [s, s.swap] [s.swap, s, s, s.swap] := by
    refine mul_mem_diagrams (y := [s.swap, s, s, s.swap]) ?_ ?_
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [] (cup s.swap) [s, s.swap]
    · simpa using whisker_mem_diagrams [s.swap] [s.swap] (crossing_mem (k := k) (R := R) s s)
  refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P)
      hm h₁.symm).trans (Congr.of_eq ?_))
  · simp [bendLeft, mul_assoc]
  · simp [whisker_slice, whisker_whisker, mul_assoc]

variable (R P) in
/-- A strand crossing itself over a cap equals diagrams without crossings if the curl does. -/
private lemma crossing_cap_of_curlRight (lam : X) (s : SignedIndex I)
    (h : (quiver R).slice k [s.swap] (cup s.swap) [] *
        (quiver R).whisker k [] [s] (crossing k R s.swap s.swap) *
        (quiver R).slice k [s.swap] (cap s.swap) [] ∈
      crossingLE R P lam 0 [s.swap] [s.swap]) :
    crossing k R s s.swap * (quiver R).slice k [] (cap s.swap) [] ∈
      crossingLE R P lam 0 [s, s.swap] [] := by
  have hcap : (quiver R).slice k [] (cap s.swap) [] ∈ (quiver R).diagrams k [s.swap, s] [] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap s.swap) []
  have h' := whisker_mem_crossingLE (lam := lam) [s] [] (mu := lam) (by simp) h
  have hm' := mul_zero_right_mem h' (cap_mem_crossingLE (k := k) [] s [])
  refine mem_crossingLE_of_congr (by simpa using hm') ?_
  have hb := bendRight_crossing R P lam s.swap s.swap
  rw [swap_swap] at hb
  refine (hb.symm.mul_right hcap).trans ?_
  have h₁ : (presentation R P).Congr lam [s, s.swap, s.swap, s] []
      ((quiver R).slice k [] (cap s) [s.swap, s] * (quiver R).slice k [] (cap s.swap) [])
      ((quiver R).slice k [s, s.swap] (cap s.swap) [] * (quiver R).slice k [] (cap s) []) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cap s) (cap s.swap)
  have hm : (quiver R).slice k [s, s.swap] (cup s.swap) [] *
      (quiver R).whisker k [s] [s] (crossing k R s.swap s.swap) ∈
      (quiver R).diagrams k [s, s.swap] [s, s.swap, s.swap, s] := by
    refine mul_mem_diagrams (y := [s, s.swap, s.swap, s]) ?_ ?_
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [s, s.swap] (cup s.swap) []
    · simpa using whisker_mem_diagrams [s] [s] (crossing_mem (k := k) (R := R) s.swap s.swap)
  refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P)
      hm h₁).trans (Congr.of_eq ?_))
  · simp [bendRight, mul_assoc]
  · simp [whisker_slice, whisker_whisker, mul_assoc]

variable (R P) in
/-- A strand crossing itself over a cap equals diagrams without crossings. -/
private lemma crossing_mul_cap_swap_mem (lam : X) (s : SignedIndex I) :
    crossing k R s s.swap * (quiver R).slice k [] (cap s.swap) [] ∈
      crossingLE R P lam 0 [s, s.swap] [] := by
  cases s with
  | pos i =>
    refine crossing_cap_of_curlLeft R P lam (pos i) ?_
    have h := congr_of_localRelation
      (LocalRelation.curlLeft (R := R) (P := P) (lam + R.seqWeight [neg i]) i)
    refine mem_crossingLE_of_congr (Submodule.sum_mem _ fun f _ => ?_)
      ((Congr.of_eq (by simp [crossing, whisker_slice])).trans h)
    refine mul_zero_left_mem (pow_mem_zero (dotAt_mem_crossingLE [] (pos i) [] rfl) f) ?_
    simpa using whisker_mem_crossingLE (lam := lam + R.seqWeight [neg i]) [] [pos i] rfl
      (counterclockwiseBubble_mem_crossingLE (R := R) (P := P) _ i
          (lam + R.seqWeight [neg i] + R.root i) _)
  | neg i =>
    refine crossing_cap_of_curlRight R P lam (neg i) ?_
    have h := congr_of_localRelation (LocalRelation.curlRight (R := R) (P := P) lam i)
    refine mem_crossingLE_of_congr (neg_mem (Submodule.sum_mem _ fun f _ => ?_))
      ((Congr.of_eq (by simp [crossing, whisker_slice])).trans h)
    refine mul_zero_left_mem (pow_mem_zero (dotAt_mem_crossingLE [] (pos i) [] rfl) f) ?_
    simpa using whisker_mem_crossingLE (lam := lam) [pos i] [] rfl
      (clockwiseBubble_mem_crossingLE (R := R) (P := P) _ i lam _)

variable (R P) in
/-- A strand crossing itself over a cap equals diagrams without crossings. -/
lemma crossing_mul_cap_mem (lam : X) (s : SignedIndex I) :
    crossing k R s.swap s * (quiver R).slice k [] (cap s) [] ∈
      crossingLE R P lam 0 [s.swap, s] [] := by
  simpa using crossing_mul_cap_swap_mem R P lam s.swap

variable (R P) in
/-- The curl to the right of a strand equals diagrams without crossings. -/
lemma curlRight_mem (lam : X) (s : SignedIndex I) :
    (quiver R).slice k [s] (cup s) [] *
        (quiver R).whisker k [] [s.swap] (crossing k R s s) *
        (quiver R).slice k [s] (cap s) [] ∈
      crossingLE R P lam 0 [s] [s] := by
  set c := (quiver R).slice k [s] (cup s) [] *
    (quiver R).whisker k [] [s.swap] (crossing k R s s) *
    (quiver R).slice k [s] (cap s) [] with hc
  have hcm : c ∈ (quiver R).diagrams k [s] [s] := by
    refine mul_mem_diagrams (y := [s, s, s.swap]) (mul_mem_diagrams (y := [s, s, s.swap]) ?_ ?_) ?_
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [s] (cup s) []
    · simpa using whisker_mem_diagrams [] [s.swap] (crossing_mem (k := k) (R := R) s s)
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [s] (cap s) []
  have hk := whisker_mem_crossingLE (lam := lam) [s] [] (mu := lam) (by simp)
    (crossing_mul_cap_swap_mem R P lam s.swap)
  have hp := mul_zero_left_mem (cup_mem_crossingLE (k := k) [] s [s]) (by simpa using hk)
  refine mem_crossingLE_of_congr hp ?_
  -- the twist over a cap is the curl next to a cap
  have hb : (presentation R P).Congr lam [s, s.swap, s] [s]
      ((quiver R).whisker k [s] [] (crossing k R s.swap s) * (quiver R).slice k [s] (cap s) [])
      ((quiver R).whisker k [s, s.swap] [] c * (quiver R).slice k [s] (cap s.swap) []) := by
    have hcap : (quiver R).slice k [s] (cap s) [] ∈
        (quiver R).diagrams k [s, s, s.swap] [s] := by
      simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [s] (cap s) []
    refine (((bendRight_crossing R P (lam + R.seqWeight []) s s).whisker [s] []).symm.mul_right
      hcap).trans ?_
    have h₁ : (presentation R P).Congr lam [s, s.swap, s, s, s.swap] [s]
        ((quiver R).slice k [s] (cap s.swap) [s, s.swap] * (quiver R).slice k [s] (cap s) [])
        ((quiver R).slice k [s, s.swap, s] (cap s) [] *
          (quiver R).slice k [s] (cap s.swap) []) := by
      simpa [Generator.source, Generator.target] using
        slide_slices (R := R) (P := P) (lam := lam) [s] [] [] (cap s.swap) (cap s)
    have hm : (quiver R).slice k [s, s.swap, s] (cup s) [] *
        (quiver R).whisker k [s, s.swap] [s.swap] (crossing k R s s) ∈
        (quiver R).diagrams k [s, s.swap, s] [s, s.swap, s, s, s.swap] := by
      refine mul_mem_diagrams (y := [s, s.swap, s, s, s.swap]) ?_ ?_
      · simpa [Generator.source, Generator.target] using
          generator_mem_diagrams (R := R) (k := k) [s, s.swap, s] (cup s) []
      · simpa using whisker_mem_diagrams [s, s.swap] [s.swap] (crossing_mem (k := k) (R := R) s s)
    refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P)
        hm h₁).trans (Congr.of_eq ?_))
    · simp [bendRight, whisker_slice, whisker_whisker, mul_assoc]
    · simp [hc, whisker_slice, whisker_whisker, mul_assoc]
  have hu : (quiver R).slice k [] (cup s) [s] ∈ (quiver R).diagrams k [s] [s, s.swap, s] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cup s) [s]
  refine Congr.symm ((Congr.of_eq (by simp [whisker_slice])).trans
    ((Congr.mul_left (S := presentation R P) hu hb).trans ?_))
  have h₂ : (presentation R P).Congr lam [s] [s, s.swap, s]
      ((quiver R).slice k [] (cup s) [s] * (quiver R).whisker k [s, s.swap] [] c)
      (c * (quiver R).slice k [] (cup s) [s]) := by
    simpa [Generator.source, Generator.target] using
      slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cup s) hcm
  have h₃ : (presentation R P).Congr lam [s] [s]
      ((quiver R).slice k [] (cup s) [s] * (quiver R).slice k [s] (cap s.swap) []) 1 := by
    simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [] [] s
  have hcap : (quiver R).slice k [s] (cap s.swap) [] ∈
      (quiver R).diagrams k [s, s.swap, s] [s] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [s] (cap s.swap) []
  refine (Congr.of_eq (mul_assoc _ _ _).symm).trans ((h₂.mul_right hcap).trans
    ((Congr.of_eq (mul_assoc _ _ _)).trans ((Congr.mul_left (S := presentation R P)
        hcm h₃).trans ?_)))
  exact Congr.of_eq (mul_one c)

variable (R P) in
/-- A strand crossing itself over a cup equals diagrams without crossings. -/
lemma cup_mul_crossing_mem (lam : X) (s : SignedIndex I) :
    (quiver R).slice k [] (cup s) [] * crossing k R s s.swap ∈
      crossingLE R P lam 0 [] [s.swap, s] := by
  have hk := whisker_mem_crossingLE (lam := lam) [s.swap] [] (mu := lam) (by simp)
    (curlRight_mem R P lam s)
  have hp := mul_zero_left_mem (cup_mem_crossingLE (k := k) [] s.swap []) (by simpa using hk)
  refine mem_crossingLE_of_congr hp ?_
  have hcup : (quiver R).slice k [] (cup s) [] ∈ (quiver R).diagrams k [] [s, s.swap] :=
    generator_mem_diagrams [] (cup s) []
  refine (Congr.mul_left (S := presentation R P) hcup (bendLeft_crossing R P lam s s).symm).trans ?_
  have h₁ : (presentation R P).Congr lam [] [s.swap, s, s, s.swap]
      ((quiver R).slice k [] (cup s) [] * (quiver R).slice k [] (cup s.swap) [s, s.swap])
      ((quiver R).slice k [] (cup s.swap) [] * (quiver R).slice k [s.swap, s] (cup s) []) := by
    simpa [Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cup s.swap) (cup s)).symm
  have hm : (quiver R).whisker k [s.swap] [s.swap] (crossing k R s s) *
      (quiver R).slice k [s.swap, s] (cap s) [] ∈
      (quiver R).diagrams k [s.swap, s, s, s.swap] [s.swap, s] := by
    refine mul_mem_diagrams (y := [s.swap, s, s, s.swap]) ?_ ?_
    · simpa using whisker_mem_diagrams [s.swap] [s.swap] (crossing_mem (k := k) (R := R) s s)
    · simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [s.swap, s] (cap s) []
  refine (Congr.of_eq ?_).trans ((h₁.mul_right hm).trans (Congr.of_eq ?_))
  · simp [bendLeft, mul_assoc]
  · simp [whisker_slice, whisker_whisker, mul_assoc]

end CategorifiedQuantumGroup

end Canon

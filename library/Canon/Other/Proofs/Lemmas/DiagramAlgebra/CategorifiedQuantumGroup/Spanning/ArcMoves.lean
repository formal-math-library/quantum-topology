import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.ChainMoves

/-!
# Generators on top of an arc

Modulo diagrams with fewer crossings, a dot, crossing or cap on top of an arc either slides below
it, or gives an arc again, or straightens to dots and crossings. The lemmas treat the possible
positions relative to the two legs of the arc, in the part of the diagram spanned by the arc.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic] {lam : X}

lemma arc_eq_whisker (u : SignedSequence I) (s : SignedIndex I) (c e : SignedSequence I) (j : ℕ) :
    arc k R u s c e j = (quiver R).whisker k u e (arc k R [] s c [] j) := by
  simp [arc, dotAt, whisker_slice, whisker_whisker]

lemma arc_eq_mul (s : SignedIndex I) (c : SignedSequence I) (j : ℕ) :
    arc k R [] s c [] j = (quiver R).whisker k [] c (arc k R [] s [] [] j) *
      (quiver R).whisker k [s] [] (chain k R s.swap c) := by
  simp [arc, chain, dotAt, whisker_slice]

lemma arc_mem (u : SignedSequence I) (s : SignedIndex I) (c e : SignedSequence I) (j : ℕ) :
    arc k R u s c e j ∈ (quiver R).diagrams k (u ++ c ++ e)
      (u ++ [s] ++ c ++ [s.swap] ++ e) := by
  have hp : dotAt k R u s ([s.swap] ++ c ++ e) ^ j ∈ (quiver R).diagrams k
      (u ++ [s] ++ [s.swap] ++ c ++ e) (u ++ [s] ++ [s.swap] ++ c ++ e) := by
    induction j with
    | zero => exact one_mem_diagrams _
    | succ j ih =>
      rw [pow_succ]
      refine mul_mem_diagrams ih ?_
      simpa [dotAt, Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) u (Generator.dot s) ([s.swap] ++ c ++ e)
  refine mul_mem_diagrams (mul_mem_diagrams ?_ hp) ?_
  · simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) u (Generator.cup s) (c ++ e)
  · simpa using whisker_mem_diagrams (u ++ [s]) e (chain_mem (k := k) (R := R) s.swap c)

variable (R P) in
/-- A dot on the left leg of an arc raises the number of dots. -/
lemma arc_mul_dot_left [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    (presentation R P).Congr lam c ([s] ++ c ++ [s.swap])
      (arc k R [] s c [] j * dotAt k R [] s (c ++ [s.swap]))
      (arc k R [] s c [] (j + 1)) := by
  have h : (presentation R P).Congr lam ([s, s.swap] ++ c) ([s] ++ c ++ [s.swap])
      ((quiver R).whisker k [s] [] (chain k R s.swap c) * dotAt k R [] s (c ++ [s.swap]))
      (dotAt k R [] s ([s.swap] ++ c) * (quiver R).whisker k [s] [] (chain k R s.swap c)) := by
    simpa [dotAt, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (Generator.dot s)
        (chain_mem (k := k) (R := R) s.swap c)).symm
  have hm : (quiver R).slice k [] (Generator.cup s) c * dotAt k R [] s ([s.swap] ++ c) ^ j ∈
      (quiver R).diagrams k c ([s, s.swap] ++ c) := by
    refine crossingLE_le_diagrams (R := R) (P := P) (lam := lam) (m := 0)
      (mul_mem_crossingLE (m := 0) (n := 0) (y := [s, s.swap] ++ c)
        (slice_mem_crossingLE [] _ c (by simp [Generator.source]) (by simp [Generator.target])
          le_rfl) ?_)
    simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
      (dotAt_mem_crossingLE (k := k) (R := R) [] s ([s.swap] ++ c) rfl) j
  have := Congr.mul_left hm h
  simpa [arc, pow_succ, mul_assoc] using this

variable (R P) in
/-- The dots of an arc may be put on its top left end. -/
lemma arc_congr_dots [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    (presentation R P).Congr lam c ([s] ++ c ++ [s.swap]) (arc k R [] s c [] j)
      (arc k R [] s c [] 0 * dotAt k R [] s (c ++ [s.swap]) ^ j) := by
  induction j with
  | zero => exact Congr.of_eq (by simp)
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine (arc_mul_dot_left R P lam s c j).symm.trans (ih.mul_right ?_)
    simpa [dotAt, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (Generator.dot s) (c ++ [s.swap])

variable (R P) in
/-- An arc without dots whose right leg crosses one more strand to its left. -/
lemma arc_cons_congr [P.IsCyclic] (lam : X) (r s : SignedIndex I)
    (c : SignedSequence I) :
    (presentation R P).Congr lam ([r] ++ c) ([s, r] ++ c ++ [s.swap]) (arc k R [] s (r :: c) [] 0)
      ((quiver R).whisker k [r] [] (arc k R [] s c [] 0) *
        (quiver R).whisker k [] (c ++ [s.swap]) (crossing k R r s)) := by
  have hX := crossing_mem (k := k) (R := R) r s
  have h₁ : (presentation R P).Congr lam ([r] ++ c) ([s, r, s.swap] ++ c)
      ((quiver R).slice k [r] (Generator.cup s) c *
        (quiver R).whisker k [] (s.swap :: c) (crossing k R r s))
      ((quiver R).slice k [] (Generator.cup s) (r :: c) *
        (quiver R).whisker k [s] c (crossing k R s.swap r)) := by
    simpa [whisker_slice, whisker_whisker] using
      (cup_pitchfork R P (lam + R.seqWeight c) r s).whisker [] c
  have h₂ : (presentation R P).Congr lam ([r, s, s.swap] ++ c) ([s, r] ++ c ++ [s.swap])
      ((quiver R).whisker k [] (s.swap :: c) (crossing k R r s) *
        (quiver R).whisker k [s, r] [] (chain k R s.swap c))
      ((quiver R).whisker k [r, s] [] (chain k R s.swap c) *
        (quiver R).whisker k [] (c ++ [s.swap]) (crossing k R r s)) := by
    simpa [whisker_whisker] using slide (S := presentation R P) (lam := lam) (u := []) (m := [])
      (v := []) hX (chain_mem (k := k) (R := R) s.swap c)
  have hcup : (quiver R).slice k [r] (Generator.cup s) c ∈
      (quiver R).diagrams k ([r] ++ c) ([r, s, s.swap] ++ c) := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [r] (Generator.cup s) c
  have hch : (quiver R).whisker k [s, r] [] (chain k R s.swap c) ∈
      (quiver R).diagrams k ([s, r, s.swap] ++ c) ([s, r] ++ c ++ [s.swap]) := by
    simpa using whisker_mem_diagrams [s, r] [] (chain_mem (k := k) (R := R) s.swap c)
  refine (Congr.of_eq ?_).trans ((h₁.symm.mul_right hch).trans
      ((Congr.of_eq (mul_assoc _ _ _)).trans
    ((Congr.mul_left hcup h₂).trans (Congr.of_eq ?_))))
  · simp [arc, chain, whisker_whisker, mul_assoc]
  · simp [arc, whisker_slice, whisker_whisker, mul_assoc]

/-- An arc whose right leg crosses one more strand to its right. -/
lemma arc_append_singleton (s r : SignedIndex I) (c : SignedSequence I) (j : ℕ) :
    arc k R [] s (c ++ [r]) [] j = (quiver R).whisker k [] [r] (arc k R [] s c [] j) *
      (quiver R).whisker k ([s] ++ c) [] (crossing k R s.swap r) := by
  simp [arc, chain_append, chain, dotAt, whisker_slice, whisker_whisker, mul_assoc]

omit [P.IsCyclic] in
/-- Equal dots on the two sides of a crossing may be moved below it, one at a time. -/
lemma pow_crossing_congrBelow {s t : SignedIndex I} {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ crossingLE R P lam 0 [s, t] [s, t]) (hb : b ∈ crossingLE R P lam 0 [t, s] [t, s])
    (h : a * crossing k R s t - crossing k R s t * b ∈ crossingLE R P lam 0 [s, t] [t, s]) (j : ℕ) :
    CongrBelow R P lam 1 [s, t] [t, s] (a ^ j * crossing k R s t) (crossing k R s t * b ^ j) := by
  induction j with
  | zero => exact CongrBelow.of_eq (by simp)
  | succ j ih =>
    have h₁ : CongrBelow R P lam (0 + 1) [s, t] [t, s] (a ^ j * (a * crossing k R s t))
        (a ^ j * (crossing k R s t * b)) :=
      CongrBelow.mul_left (by simpa using pow_mem_crossingLE ha j)
        (CongrBelow.of_sub_mem h Nat.zero_lt_one)
    have h₂ := ih.mul_right hb
    rw [pow_succ, mul_assoc, pow_succ, ← mul_assoc (crossing k R s t)]
    exact (h₁.mono (by omega)).trans ((CongrBelow.of_eq (mul_assoc _ _ _).symm).trans h₂)

variable (R P) in
/-- An arc next to a strand crossing its left leg is an arc whose right leg crosses that strand. -/
lemma whisker_arc_mul_crossing [P.IsCyclic] (lam : X) (r s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    CongrBelow R P lam (c.length + 1) ([r] ++ c) ([s, r] ++ c ++ [s.swap])
      ((quiver R).whisker k [r] [] (arc k R [] s c [] j) *
        (quiver R).whisker k [] (c ++ [s.swap]) (crossing k R r s))
      (arc k R [] s (r :: c) [] j) := by
  set v := c ++ [s.swap] with hv
  have hA : (quiver R).whisker k [r] [] (arc k R [] s c [] 0) ∈
      crossingLE R P lam c.length ([r] ++ c) ([r, s] ++ v) := by
    simpa [hv] using whisker_mem_crossingLE (R := R) (P := P) [r] [] (lam := lam) (mu := lam)
        (by simp)
      (arc_mem_crossingLE (k := k) [] s c [] 0)
  have hX : (quiver R).whisker k [] v (crossing k R r s) ∈
      crossingLE R P lam 1 ([r, s] ++ v) ([s, r] ++ v) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] v (lam := lam) rfl
      (crossing_mem_crossingLE (k := k) r s)
  have h₁ : (presentation R P).Congr lam ([r] ++ c) ([r, s] ++ v)
      ((quiver R).whisker k [r] [] (arc k R [] s c [] j))
      ((quiver R).whisker k [r] [] (arc k R [] s c [] 0) *
        (quiver R).whisker k [] v (dotAt k R [r] s [] ^ j)) := by
    simpa [hv, dotAt, whisker_slice] using
      (arc_congr_dots R P (lam + R.seqWeight []) s c j).whisker [r] []
  have h₂ : CongrBelow R P lam 1 ([r, s] ++ v) ([s, r] ++ v)
      ((quiver R).whisker k [] v (dotAt k R [r] s [] ^ j * crossing k R r s))
      ((quiver R).whisker k [] v (crossing k R r s * dotAt k R [] s [r] ^ j)) := by
    simpa using (pow_crossing_congrBelow (R := R) (P := P) (lam := lam + R.seqWeight v)
      (dotAt_mem_crossingLE [r] s [] rfl) (dotAt_mem_crossingLE [] s [r] rfl)
      (dot_crossing_right_mem R P _ r s) j).whisker [] v
  have h₃ : (presentation R P).Congr lam ([r] ++ c) ([s, r] ++ v)
      ((quiver R).whisker k [r] [] (arc k R [] s c [] 0) *
        (quiver R).whisker k [] v (crossing k R r s) *
          (quiver R).whisker k [] v (dotAt k R [] s [r] ^ j))
      (arc k R [] s (r :: c) [] j) := by
    refine Congr.trans ((arc_cons_congr R P lam r s c).symm.mul_right ?_) ?_
    · simpa using crossingLE_le_diagrams (whisker_mem_crossingLE (R := R) (P := P) [] v
        (lam := lam) rfl
        (pow_mem_crossingLE (dotAt_mem_crossingLE (k := k) (R := R) [] s [r] rfl) j))
    · refine (Congr.of_eq ?_).trans (arc_congr_dots R P lam s (r :: c) j).symm
      simp [hv, dotAt, whisker_slice]
  refine (CongrBelow.of_congr (h₁.mul_right (crossingLE_le_diagrams hX))).trans ?_
  refine (CongrBelow.of_eq (by rw [mul_assoc, ← map_mul])).trans ?_
  refine (CongrBelow.mul_left hA h₂).trans ?_
  refine (CongrBelow.of_eq (by rw [map_mul, ← mul_assoc])).trans (CongrBelow.of_congr ?_)
  simpa [hv] using h₃

variable (R P) in
/-- A dot on the right leg of an arc goes back along it to the left leg. -/
lemma arc_mul_dot_right [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    CongrBelow R P lam c.length c ([s] ++ c ++ [s.swap])
      (arc k R [] s c [] j * dotAt k R ([s] ++ c) s.swap [])
      (arc k R [] s c [] (j + 1)) := by
  have h₀ : ∀ mu i, (presentation R P).Congr mu [] [s, s.swap]
      (arc k R [] s [] [] i * dotAt k R [s] s.swap []) (arc k R [] s [] [] (i + 1)) := by
    intro mu i
    induction i with
    | zero => simpa [arc, chain] using (cup_mul_dotAt R P mu s).symm
    | succ i ih =>
      have hd : dotAt k R [] s [s.swap] ∈ (quiver R).diagrams k [s, s.swap] [s, s.swap] :=
        generator_mem_diagrams [] (Generator.dot s) [s.swap]
      have hc : (presentation R P).Congr mu [s, s.swap] [s, s.swap]
          (dotAt k R [] s [s.swap] * dotAt k R [s] s.swap [])
          (dotAt k R [s] s.swap [] * dotAt k R [] s [s.swap]) := by
        simpa [dotAt, Generator.source, Generator.target] using
          slide_slices (R := R) (P := P) (lam := mu) [] [] [] (Generator.dot s)
              (Generator.dot s.swap)
      have e : ∀ i, arc k R [] s [] [] (i + 1) =
          arc k R [] s [] [] i * dotAt k R [] s [s.swap] := fun i => by
        simp [arc, chain, pow_succ, mul_assoc]
      rw [e (i + 1)]
      refine (Congr.of_eq (by rw [e i, mul_assoc])).trans
        ((Congr.mul_left (by simpa using arc_mem (k := k) (R := R) [] s [] [] i) hc).trans ?_)
      rw [← mul_assoc]
      exact ih.mul_right hd
  have hl : (quiver R).whisker k [] c (arc k R [] s [] [] j) ∈
      crossingLE R P lam 0 c ([s, s.swap] ++ c) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] c (lam := lam) rfl
      (arc_mem_crossingLE (k := k) [] s [] [] j)
  have h₁ : CongrBelow R P lam c.length ([s, s.swap] ++ c) ([s] ++ c ++ [s.swap])
      ((quiver R).whisker k [s] [] (chain k R s.swap c * dotAt k R c s.swap []))
      ((quiver R).whisker k [s] [] (dotAt k R [] s.swap c * chain k R s.swap c)) := by
    simpa using (chain_mul_dot R P s.swap lam c).whiskerLeft [s]
  have hch : (quiver R).whisker k [s] [] (chain k R s.swap c) ∈
      (quiver R).diagrams k ([s, s.swap] ++ c) ([s] ++ c ++ [s.swap]) := by
    simpa using whisker_mem_diagrams [s] [] (chain_mem (k := k) (R := R) s.swap c)
  have h₂ : (presentation R P).Congr lam c ([s, s.swap] ++ c)
      ((quiver R).whisker k [] c (arc k R [] s [] [] j * dotAt k R [s] s.swap []))
      ((quiver R).whisker k [] c (arc k R [] s [] [] (j + 1))) := by
    simpa using (h₀ (lam + R.seqWeight c) j).whisker [] c
  refine (CongrBelow.of_eq ?_).trans (((CongrBelow.mul_left hl h₁).mono (by simp)).trans
    ((CongrBelow.of_eq ?_).trans ((CongrBelow.of_congr (h₂.mul_right hch)).trans
      (CongrBelow.of_eq ?_))))
  · simp [arc_eq_mul s c j, dotAt, whisker_slice, mul_assoc]
  · simp [dotAt, whisker_slice, mul_assoc]
  · rw [← arc_eq_mul]

variable (R P) in
/-- A diagram commuting with a crossing strand slides below an arc enclosing it. -/
lemma arc_natural [P.IsCyclic] (lam : X) (s : SignedIndex I) (j : ℕ)
    {x x' : SignedSequence I} {e : (quiver R).DiagramAlgebra k} {n : ℕ}
    (c₁ c₂ : SignedSequence I) (he : e ∈ (quiver R).diagrams k x x')
    (h : CongrBelow R P lam n ([s.swap] ++ c₁ ++ x ++ c₂) (c₁ ++ x' ++ c₂ ++ [s.swap])
      (chain k R s.swap (c₁ ++ x ++ c₂) * (quiver R).whisker k c₁ (c₂ ++ [s.swap]) e)
      ((quiver R).whisker k ([s.swap] ++ c₁) c₂ e * chain k R s.swap (c₁ ++ x' ++ c₂))) :
    CongrBelow R P lam n (c₁ ++ x ++ c₂) ([s] ++ c₁ ++ x' ++ c₂ ++ [s.swap])
      (arc k R [] s (c₁ ++ x ++ c₂) [] j *
        (quiver R).whisker k ([s] ++ c₁) (c₂ ++ [s.swap]) e)
      ((quiver R).whisker k c₁ c₂ e * arc k R [] s (c₁ ++ x' ++ c₂) [] j) := by
  have hl : (quiver R).whisker k [] (c₁ ++ x ++ c₂) (arc k R [] s [] [] j) ∈
      crossingLE R P lam 0 (c₁ ++ x ++ c₂) ([s, s.swap] ++ c₁ ++ x ++ c₂) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] (c₁ ++ x ++ c₂) (lam := lam) rfl
      (arc_mem_crossingLE (k := k) [] s [] [] j)
  have h₁ : CongrBelow R P lam n ([s, s.swap] ++ c₁ ++ x ++ c₂)
      ([s] ++ c₁ ++ x' ++ c₂ ++ [s.swap])
      ((quiver R).whisker k [s] [] (chain k R s.swap (c₁ ++ x ++ c₂) *
        (quiver R).whisker k c₁ (c₂ ++ [s.swap]) e))
      ((quiver R).whisker k [s] [] ((quiver R).whisker k ([s.swap] ++ c₁) c₂ e *
        chain k R s.swap (c₁ ++ x' ++ c₂))) := by
    simpa using h.whiskerLeft [s]
  have h₂ : (presentation R P).Congr lam (c₁ ++ x ++ c₂) ([s, s.swap] ++ c₁ ++ x' ++ c₂)
      ((quiver R).whisker k [] (c₁ ++ x ++ c₂) (arc k R [] s [] [] j) *
        (quiver R).whisker k ([s, s.swap] ++ c₁) c₂ e)
      ((quiver R).whisker k c₁ c₂ e *
        (quiver R).whisker k [] (c₁ ++ x' ++ c₂) (arc k R [] s [] [] j)) := by
    simpa [whisker_whisker] using slide (S := presentation R P) (lam := lam) (u := []) (m := c₁)
      (v := c₂) (arc_mem (k := k) (R := R) [] s [] [] j) he
  have hch : (quiver R).whisker k [s] [] (chain k R s.swap (c₁ ++ x' ++ c₂)) ∈
      (quiver R).diagrams k ([s, s.swap] ++ c₁ ++ x' ++ c₂)
        ([s] ++ c₁ ++ x' ++ c₂ ++ [s.swap]) := by
    simpa using whisker_mem_diagrams [s] []
      (chain_mem (k := k) (R := R) s.swap (c₁ ++ x' ++ c₂))
  refine (CongrBelow.of_eq ?_).trans (((CongrBelow.mul_left hl h₁).mono (by simp)).trans
    ((CongrBelow.of_eq ?_).trans ((CongrBelow.of_congr (h₂.mul_right hch)).trans
      (CongrBelow.of_eq ?_))))
  · rw [arc_eq_mul, mul_assoc]
    simp [whisker_whisker]
  · simp [whisker_whisker, mul_assoc]
  · rw [mul_assoc, ← arc_eq_mul]

variable (R P) in
/-- A cap on two strands enclosed by an arc removes two crossings. -/
lemma arc_mul_cap_inside [P.IsCyclic] (lam : X) (s t : SignedIndex I)
    (c₁ c₂ : SignedSequence I) (j : ℕ) :
    arc k R [] s (c₁ ++ [t, t.swap] ++ c₂) [] j *
        (quiver R).slice k ([s] ++ c₁) (Generator.cap t) (c₂ ++ [s.swap]) ∈
      crossingLE R P lam (c₁.length + c₂.length) (c₁ ++ [t, t.swap] ++ c₂)
        ([s] ++ c₁ ++ c₂ ++ [s.swap]) := by
  have hl : (quiver R).whisker k [] (c₁ ++ [t, t.swap] ++ c₂) (arc k R [] s [] [] j) ∈
      crossingLE R P lam 0 (c₁ ++ [t, t.swap] ++ c₂)
        ([s, s.swap] ++ c₁ ++ [t, t.swap] ++ c₂) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] (c₁ ++ [t, t.swap] ++ c₂) (lam := lam)
        rfl
      (arc_mem_crossingLE (k := k) [] s [] [] j)
  have hr := whisker_mem_crossingLE (R := R) (P := P) [s] [] (lam := lam) (mu := lam) (by simp)
    (chain_mul_cap_mem R P lam s.swap t c₁ c₂)
  have h := mul_mem_crossingLE hl (by simpa using hr)
  rw [arc_eq_mul, mul_assoc]
  simpa [whisker_whisker, whisker_slice, mul_assoc] using h

variable (R P) in
/-- A crossing of the left leg with the first strand enclosed undoes that crossing. -/
lemma arc_mul_crossing_head [P.IsCyclic] (lam : X) (s q : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    arc k R [] s (q :: c) [] j * (quiver R).whisker k [] (c ++ [s.swap]) (crossing k R s q) ∈
      crossingBelow R P lam (c.length + 2) ([q] ++ c) ([q, s] ++ c ++ [s.swap]) := by
  set v := c ++ [s.swap] with hv
  have hA : (quiver R).whisker k [q] [] (arc k R [] s c [] 0) ∈
      crossingLE R P lam c.length ([q] ++ c) ([q, s] ++ v) := by
    simpa [hv] using whisker_mem_crossingLE (R := R) (P := P) [q] [] (lam := lam) (mu := lam)
        (by simp)
      (arc_mem_crossingLE (k := k) [] s c [] 0)
  have hX : (quiver R).whisker k [] v (crossing k R s q) ∈
      crossingLE R P lam 1 ([s, q] ++ v) ([q, s] ++ v) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] v (lam := lam) rfl
      (crossing_mem_crossingLE (k := k) s q)
  have hD : (quiver R).whisker k [] v (dotAt k R [q] s [] ^ j) ∈
      crossingLE R P lam 0 ([q, s] ++ v) ([q, s] ++ v) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] v (lam := lam) rfl
      (pow_mem_crossingLE (dotAt_mem_crossingLE (k := k) (R := R) [q] s [] rfl) j)
  have hA' : arc k R [] s (q :: c) [] 0 ∈ crossingLE R P lam (c.length + 1) ([q] ++ c)
      ([s, q] ++ v) := by
    simpa [hv] using arc_mem_crossingLE (k := k) (R := R) (P := P) (lam := lam) [] s (q :: c) [] 0
  have h₁ : (presentation R P).Congr lam ([q] ++ c) ([s, q] ++ v) (arc k R [] s (q :: c) [] j)
      (arc k R [] s (q :: c) [] 0 * (quiver R).whisker k [] v (dotAt k R [] s [q] ^ j)) := by
    simpa [hv, dotAt, whisker_slice] using arc_congr_dots R P lam s (q :: c) j
  have h₂ : CongrBelow R P lam 1 ([s, q] ++ v) ([q, s] ++ v)
      ((quiver R).whisker k [] v (dotAt k R [] s [q] ^ j * crossing k R s q))
      ((quiver R).whisker k [] v (crossing k R s q * dotAt k R [q] s [] ^ j)) := by
    simpa using (pow_crossing_congrBelow (R := R) (P := P) (lam := lam + R.seqWeight v)
      (dotAt_mem_crossingLE [] s [q] rfl) (dotAt_mem_crossingLE [q] s [] rfl)
      (dot_crossing_left_mem R P _ s q) j).whisker [] v
  have hsq : (quiver R).whisker k [] v (crossing k R q s * crossing k R s q) ∈
      crossingLE R P lam 0 ([q, s] ++ v) ([q, s] ++ v) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] v (lam := lam) rfl
      (crossing_mul_crossing_mem R P (lam + R.seqWeight v) q s)
  have h₃ : arc k R [] s (q :: c) [] 0 * (quiver R).whisker k [] v (crossing k R s q) ∈
      crossingLE R P lam c.length ([q] ++ c) ([q, s] ++ v) := by
    refine mem_crossingLE_of_congr (by simpa using mul_mem_crossingLE hA hsq) ?_
    refine ((arc_cons_congr R P lam q s c).mul_right ?_).trans
      (Congr.of_eq (by simp [hv, mul_assoc]))
    simpa [hv] using crossingLE_le_diagrams hX
  have h₄ : arc k R [] s (q :: c) [] 0 * (quiver R).whisker k [] v (crossing k R s q) *
      (quiver R).whisker k [] v (dotAt k R [q] s [] ^ j) ∈
        crossingBelow R P lam (c.length + 2) ([q] ++ c) ([q, s] ++ v) :=
    crossingLE_le_crossingBelow (by omega) (mul_mem_crossingLE h₃ hD)
  have h₅ := (CongrBelow.of_congr (n := c.length + 2)
    (h₁.mul_right (crossingLE_le_diagrams hX))).trans ((CongrBelow.of_eq (mul_assoc _ _ _)).trans
      ((CongrBelow.of_eq (by rw [← map_mul])).trans ((CongrBelow.mul_left hA' h₂).trans
        (CongrBelow.of_eq (by rw [map_mul, ← mul_assoc])))))
  simpa [hv] using h₅.mem_crossingBelow h₄

variable (R P) in
/-- A crossing of the right leg with the last strand enclosed undoes that crossing. -/
lemma arc_mul_crossing_last [P.IsCyclic] (lam : X) (s q : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    arc k R [] s (c ++ [q]) [] j *
        (quiver R).whisker k ([s] ++ c) [] (crossing k R q s.swap) ∈
      crossingLE R P lam c.length (c ++ [q]) ([s] ++ c ++ [s.swap, q]) := by
  have hA : (quiver R).whisker k [] [q] (arc k R [] s c [] j) ∈
      crossingLE R P lam c.length (c ++ [q]) ([s] ++ c ++ [s.swap, q]) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] [q] (lam := lam) rfl
      (arc_mem_crossingLE (k := k) [] s c [] j)
  have hsq : (quiver R).whisker k ([s] ++ c) []
      (crossing k R s.swap q * crossing k R q s.swap) ∈
      crossingLE R P lam 0 ([s] ++ c ++ [s.swap, q]) ([s] ++ c ++ [s.swap, q]) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) ([s] ++ c) [] (lam := lam) rfl
      (crossing_mul_crossing_mem R P (lam + R.seqWeight []) s.swap q)
  simpa [arc_append_singleton, mul_assoc] using mul_mem_crossingLE hA hsq

variable (R P) in
/-- A crossing of the two legs of a short arc leaves no crossing. -/
lemma arc_nil_mul_crossing [P.IsCyclic] (lam : X) (s : SignedIndex I) (j : ℕ) :
    arc k R [] s [] [] j * crossing k R s s.swap ∈ crossingBelow R P lam 1 [] [s.swap, s] := by
  have hcup : (quiver R).slice k [] (Generator.cup s) [] ∈ crossingLE R P lam 0 [] [s, s.swap] :=
    slice_mem_crossingLE [] _ [] rfl rfl le_rfl
  have hD : dotAt k R [s.swap] s [] ^ j ∈ crossingLE R P lam 0 [s.swap, s] [s.swap, s] := by
    simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
      (dotAt_mem_crossingLE (k := k) (R := R) [s.swap] s [] rfl) j
  have h₀ : CongrBelow R P lam 1 [s, s.swap] [s.swap, s]
      (dotAt k R [] s [s.swap] ^ j * crossing k R s s.swap)
      (crossing k R s s.swap * dotAt k R [s.swap] s [] ^ j) :=
    pow_crossing_congrBelow (dotAt_mem_crossingLE [] s [s.swap] rfl)
      (dotAt_mem_crossingLE [s.swap] s [] rfl) (dot_crossing_left_mem R P lam s s.swap) j
  have h₁ : (quiver R).slice k [] (Generator.cup s) [] *
      (crossing k R s s.swap * dotAt k R [s.swap] s [] ^ j) ∈
        crossingBelow R P lam 1 [] [s.swap, s] := by
    rw [← mul_assoc]
    exact crossingLE_le_crossingBelow (m := 0) Nat.zero_lt_one
      (by simpa using mul_mem_crossingLE (cup_mul_crossing_mem R P lam s) hD)
  have h₂ : CongrBelow R P lam 1 [] [s.swap, s]
      ((quiver R).slice k [] (Generator.cup s) [] *
        (dotAt k R [] s [s.swap] ^ j * crossing k R s s.swap))
      ((quiver R).slice k [] (Generator.cup s) [] *
        (crossing k R s s.swap * dotAt k R [s.swap] s [] ^ j)) :=
    (CongrBelow.mul_left hcup h₀).mono (by simp)
  simpa [arc, chain, mul_assoc] using h₂.mem_crossingBelow h₁

variable (R P) in
/-- A cap joining the left leg to the first strand enclosed is a curl. -/
lemma arc_mul_cap_head [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    arc k R [] s (s.swap :: c) [] j * (quiver R).slice k [] (Generator.cap s) (c ++ [s.swap]) ∈
      crossingLE R P lam c.length ([s.swap] ++ c) (c ++ [s.swap]) := by
  set v := c ++ [s.swap] with hv
  have hA : (quiver R).whisker k [s.swap] [] (arc k R [] s c [] 0) ∈
      crossingLE R P lam c.length ([s.swap] ++ c) ([s.swap, s] ++ v) := by
    simpa [hv] using whisker_mem_crossingLE (R := R) (P := P) [s.swap] [] (lam := lam) (mu := lam)
      (by simp) (arc_mem_crossingLE (k := k) [] s c [] 0)
  have hcap : ∀ mu, crossing k R s.swap s * dotAt k R [] s [s.swap] ^ j *
      (quiver R).slice k [] (Generator.cap s) [] ∈ crossingLE R P mu 0 [s.swap, s] [] := by
    intro mu
    have hc : (quiver R).slice k [] (Generator.cap s) [] ∈ crossingLE R P mu 0 [s, s.swap] [] :=
      slice_mem_crossingLE [] _ [] rfl rfl le_rfl
    have hb : dotAt k R [s.swap] s [] ^ j *
        (crossing k R s.swap s * (quiver R).slice k [] (Generator.cap s) []) ∈
          crossingLE R P mu 0 [s.swap, s] [] := by
      simpa using mul_mem_crossingLE (pow_mem_crossingLE
        (dotAt_mem_crossingLE (k := k) (R := R) [s.swap] s [] rfl) j)
        (crossing_mul_cap_mem R P mu s)
    have h := (pow_crossing_congrBelow (R := R) (P := P) (lam := mu)
      (dotAt_mem_crossingLE [s.swap] s [] rfl) (dotAt_mem_crossingLE [] s [s.swap] rfl)
      (dot_crossing_right_mem R P mu s.swap s) j).symm.mul_right hc
    exact CongrBelow.mem_crossingBelow (n := 1)
      (h.trans (CongrBelow.of_eq (mul_assoc _ _ _))) hb
  have hW : (quiver R).whisker k [] v (crossing k R s.swap s * dotAt k R [] s [s.swap] ^ j *
      (quiver R).slice k [] (Generator.cap s) []) ∈ crossingLE R P lam 0 ([s.swap, s] ++ v) v := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] v (lam := lam) rfl
      (hcap (lam + R.seqWeight v))
  have hc : (quiver R).slice k [] (Generator.cap s) v ∈
      (quiver R).diagrams k ([s, s.swap] ++ v) v :=
    generator_mem_diagrams [] (Generator.cap s) v
  have hD : (quiver R).whisker k [] v (dotAt k R [] s [s.swap] ^ j) ∈
      (quiver R).diagrams k ([s, s.swap] ++ v) ([s, s.swap] ++ v) := by
    simpa using crossingLE_le_diagrams (whisker_mem_crossingLE (R := R) (P := P) [] v (lam := lam)
        rfl
      (pow_mem_crossingLE (dotAt_mem_crossingLE (k := k) (R := R) [] s [s.swap] rfl) j))
  have h₁ : (presentation R P).Congr lam ([s.swap] ++ c) ([s, s.swap] ++ v)
      (arc k R [] s (s.swap :: c) [] j)
      ((quiver R).whisker k [s.swap] [] (arc k R [] s c [] 0) *
        (quiver R).whisker k [] v (crossing k R s.swap s) *
          (quiver R).whisker k [] v (dotAt k R [] s [s.swap] ^ j)) := by
    refine (arc_congr_dots R P lam s (s.swap :: c) j).trans ((Congr.of_eq ?_).trans
      (((arc_cons_congr R P lam s.swap s c)).mul_right (by simpa [hv] using hD)))
    simp [hv, dotAt, whisker_slice]
  refine mem_crossingLE_of_congr (by simpa using mul_mem_crossingLE hA hW) ?_
  refine (h₁.mul_right hc).trans (Congr.of_eq ?_)
  simp [hv, whisker_slice, mul_assoc]

variable (R P) in
/-- A cap joining the last strand enclosed to the right leg is a curl. -/
lemma arc_mul_cap_last [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    arc k R [] s (c ++ [s]) [] j * (quiver R).slice k ([s] ++ c) (Generator.cap s) [] ∈
      crossingLE R P lam c.length (c ++ [s]) ([s] ++ c) := by
  have hA : (quiver R).whisker k [] [s] (arc k R [] s c [] j) ∈
      crossingLE R P lam c.length (c ++ [s]) ([s] ++ c ++ [s.swap, s]) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] [s] (lam := lam) rfl
      (arc_mem_crossingLE (k := k) [] s c [] j)
  have hcap : (quiver R).whisker k ([s] ++ c) []
      (crossing k R s.swap s * (quiver R).slice k [] (Generator.cap s) []) ∈
      crossingLE R P lam 0 ([s] ++ c ++ [s.swap, s]) ([s] ++ c) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) ([s] ++ c) [] (lam := lam) rfl
      (crossing_mul_cap_mem R P (lam + R.seqWeight []) s)
  simpa [arc_append_singleton, whisker_slice, mul_assoc] using mul_mem_crossingLE hA hcap

end CategorifiedQuantumGroup

end Canon

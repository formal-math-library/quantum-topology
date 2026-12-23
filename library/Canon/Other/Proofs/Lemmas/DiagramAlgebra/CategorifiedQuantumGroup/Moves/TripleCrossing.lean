import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.Lowering
import Mathlib.Tactic.NoncommRing

/-!
# The braid move for all orientations

The two diagrams of three crossings from `[a, b, c]` to `[c, b, a]` differ by diagrams with at
most two crossings. For six of the eight orientations the difference has no crossings at all, by
bending the relation of three upward strands. The two cyclic orientations follow by inserting
the square of a crossing of two opposite strands.

## Main results

* `Canon.CategorifiedQuantumGroup.triple_crossing_mem`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic] {lam : X} {m : ℕ}
  {e e' : (quiver R).DiagramAlgebra k}

variable (k R) in
/-- The three crossings from `[a, b, c]` to `[c, b, a]` with the left pair crossing first. -/
private def leftFirst (a b c : SignedIndex I) : (quiver R).DiagramAlgebra k :=
  (quiver R).whisker k [] [c] (crossing k R a b) *
    (quiver R).whisker k [b] [] (crossing k R a c) *
      (quiver R).whisker k [] [a] (crossing k R b c)

variable (k R) in
/-- The three crossings from `[a, b, c]` to `[c, b, a]` with the right pair crossing first. -/
private def rightFirst (a b c : SignedIndex I) : (quiver R).DiagramAlgebra k :=
  (quiver R).whisker k [a] [] (crossing k R b c) *
    (quiver R).whisker k [] [b] (crossing k R a c) *
      (quiver R).whisker k [c] [] (crossing k R a b)

variable (k R) in
/-- A diagram from `[a, b, c]` to `[c, b, a]` bent by a cup on its right and a cap on its left. -/
private def bendThree (a b c : SignedIndex I) (e : (quiver R).DiagramAlgebra k) :
    (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [c.swap, a, b] (cup c) [] * (quiver R).whisker k [c.swap] [c.swap] e *
    (quiver R).slice k [] (cap c.swap) [b, a, c.swap]

private lemma whisker_crossing_mem (u v : SignedSequence I) (s t : SignedIndex I) :
    (quiver R).whisker k u v (crossing k R s t) ∈
      (quiver R).diagrams k (u ++ [s, t] ++ v) (u ++ [t, s] ++ v) :=
  whisker_mem_diagrams u v (crossing_mem s t)

omit [P.IsCyclic] in
private lemma whisker_crossing_mem_crossingLE (u v : SignedSequence I) (s t : SignedIndex I) :
    (quiver R).whisker k u v (crossing k R s t) ∈
      crossingLE R P lam 1 (u ++ [s, t] ++ v) (u ++ [t, s] ++ v) :=
  whisker_mem_crossingLE u v rfl (crossing_mem_crossingLE s t)

omit [P.IsCyclic] in
private lemma bendThree_mem_crossingLE {a b c : SignedIndex I}
    (h : e ∈ crossingLE R P (lam + R.seqWeight [c.swap]) m [a, b, c] [c, b, a]) :
    bendThree k R a b c e ∈ crossingLE R P lam m [c.swap, a, b] [b, a, c.swap] := by
  refine mul_zero_right_mem (y := [c.swap, c, b, a, c.swap]) (mul_zero_left_mem
    (y := [c.swap, a, b, c, c.swap]) ?_ ?_) ?_
  · simpa using cup_mem_crossingLE (k := k) (R := R) (P := P) [c.swap, a, b] c []
  · simpa using whisker_mem_crossingLE [c.swap] [c.swap] rfl h
  · simpa using cap_mem_crossingLE (k := k) (R := R) (P := P) [] c.swap [b, a, c.swap]

variable (R P) in
/-- Bending carries one side of the braid move to the other side of the next orientation. -/
private lemma bendThree_leftFirst (lam : X) (a b c : SignedIndex I) :
    (presentation R P).Congr lam [c.swap, a, b] [b, a, c.swap]
      (bendThree k R a b c (leftFirst k R a b c)) (rightFirst k R c.swap a b) := by
  set t := c.swap with ht
  set U := (quiver R).slice k [t, a, b] (cup c) [] with hU
  set U' := (quiver R).slice k [t, b, a] (cup c) [] with hU'
  set U'' := (quiver R).slice k [t, b] (cup c) [a] with hU''
  set W₁ := (quiver R).whisker k [t] [c, t] (crossing k R a b) with hW₁
  set W₁' := (quiver R).whisker k [t] [] (crossing k R a b) with hW₁'
  set W₂ := (quiver R).whisker k [t, b] [t] (crossing k R a c) with hW₂
  set Y := (quiver R).whisker k [t, b, c] [] (crossing k R t a) with hY
  set W₃ := (quiver R).whisker k [t] [a, t] (crossing k R b c) with hW₃
  set W₃' := (quiver R).whisker k [t] [t, a] (crossing k R b c) with hW₃'
  set K := (quiver R).slice k [] (cap t) [b, a, t] with hK
  set K' := (quiver R).slice k [] (cap t) [b, t, a] with hK'
  set Z := (quiver R).whisker k [b] [] (crossing k R t a) with hZ
  have eb : bendThree k R a b c (leftFirst k R a b c) = U * (W₁ * W₂ * W₃) * K := by
    simp [bendThree, leftFirst, whisker_whisker, hU, hW₁, hW₂, hW₃, hK, ht]
  have mW₂ : W₂ ∈ (quiver R).diagrams k [t, b, a, c, t] [t, b, c, a, t] := by
    simpa [hW₂] using whisker_crossing_mem (k := k) (R := R) [t, b] [t] a c
  have mW₃ : W₃ ∈ (quiver R).diagrams k [t, b, c, a, t] [t, c, b, a, t] := by
    simpa [hW₃] using whisker_crossing_mem (k := k) (R := R) [t] [a, t] b c
  have mW₁' : W₁' ∈ (quiver R).diagrams k [t, a, b] [t, b, a] := by
    simpa [hW₁'] using whisker_crossing_mem (k := k) (R := R) [t] [] a b
  have mW₃' : W₃' ∈ (quiver R).diagrams k [t, b, c, t, a] [t, c, b, t, a] := by
    simpa [hW₃'] using whisker_crossing_mem (k := k) (R := R) [t] [t, a] b c
  have mK : K ∈ (quiver R).diagrams k [t, c, b, a, t] [b, a, t] := by
    simpa [hK, ht, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap t) [b, a, t]
  have mU'' : U'' ∈ (quiver R).diagrams k [t, b, a] [t, b, c, t, a] := by
    simpa [hU'', ht, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [t, b] (cup c) [a]
  have mZ : Z ∈ (quiver R).diagrams k [b, t, a] [b, a, t] := by
    simpa [hZ] using whisker_crossing_mem (k := k) (R := R) [b] [] t a
  have e₁ : (presentation R P).Congr lam [t, a, b] [t, b, a, c, t] (U * W₁) (W₁' * U') := by
    simpa [hU, hU', hW₁, hW₁', ht, Generator.source, Generator.target] using
      (slide_slice_right (R := R) (P := P) (lam := lam) [t] [] [] (cup c)
        (crossing_mem (k := k) (R := R) a b)).symm
  have e₂ : (presentation R P).Congr lam [t, b, a] [t, b, c, a, t] (U' * W₂) (U'' * Y) := by
    simpa [hU', hU'', hW₂, hY, ht, whisker_slice, whisker_whisker] using
      (cup_pitchfork R P (lam + R.seqWeight []) a c).whisker [t, b] []
  have e₃ : (presentation R P).Congr lam [t, b, c, t, a] [t, c, b, a, t] (Y * W₃)
      (W₃' * (quiver R).whisker k [t, c, b] [] (crossing k R t a)) := by
    simpa [hY, hW₃, hW₃'] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := [t]) (m := []) (v := [])
      (crossing_mem (k := k) (R := R) b c) (crossing_mem (k := k) (R := R) t a)).symm
  have e₄ : (presentation R P).Congr lam [t, c, b, t, a] [b, a, t]
      ((quiver R).whisker k [t, c, b] [] (crossing k R t a) * K) (K' * Z) := by
    simpa [hK, hK', hZ, ht, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [b] [] (cap t)
        (crossing_mem (k := k) (R := R) t a)).symm
  have e₅ : (presentation R P).Congr lam [t, b, a] [b, t, a] (U'' * (W₃' * K'))
      ((quiver R).whisker k [] [a] (crossing k R t b)) := by
    simpa [bendRight, hU'', hW₃', hK', ht, whisker_slice, whisker_whisker, mul_assoc] using
      (bendRight_crossing R P (lam + R.seqWeight [a]) b c).whisker [] [a]
  rw [eb]
  refine (Congr.of_eq (by simp [mul_assoc])).trans
    ((e₁.mul_right (mul_mem_diagrams (mul_mem_diagrams mW₂ mW₃) mK)).trans
      ((Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) mW₁'
        ((e₂.mul_right (mul_mem_diagrams mW₃ mK)).trans
          ((Congr.of_eq (by simp [mul_assoc])).trans
          ((Congr.mul_left (S := presentation R P) mU'' ((e₃.mul_right mK).trans
            ((Congr.of_eq (mul_assoc _ _ _)).trans
              (Congr.mul_left (S := presentation R P) mW₃' e₄)))).trans
            ((Congr.of_eq (by simp [mul_assoc])).trans (e₅.mul_right mZ)))))).trans ?_)))
  exact Congr.of_eq (by simp [rightFirst, hW₁', hZ, mul_assoc])

variable (R P) in
/-- Bending carries one side of the braid move to the other side of the next orientation. -/
private lemma bendThree_rightFirst (lam : X) (a b c : SignedIndex I) :
    (presentation R P).Congr lam [c.swap, a, b] [b, a, c.swap]
      (bendThree k R a b c (rightFirst k R a b c)) (leftFirst k R c.swap a b) := by
  set t := c.swap with ht
  set U := (quiver R).slice k [t, a, b] (cup c) [] with hU
  set U' := (quiver R).slice k [t, a] (cup c) [b] with hU'
  set W₁ := (quiver R).whisker k [t, a] [t] (crossing k R b c) with hW₁
  set Y := (quiver R).whisker k [t, a, c] [] (crossing k R t b) with hY
  set W₂ := (quiver R).whisker k [t] [b, t] (crossing k R a c) with hW₂
  set W₂' := (quiver R).whisker k [t] [t, b] (crossing k R a c) with hW₂'
  set W₃ := (quiver R).whisker k [t, c] [t] (crossing k R a b) with hW₃
  set K := (quiver R).slice k [] (cap t) [b, a, t] with hK
  set K' := (quiver R).slice k [] (cap t) [a, b, t] with hK'
  set K'' := (quiver R).slice k [] (cap t) [a, t, b] with hK''
  set Z := (quiver R).whisker k [a] [] (crossing k R t b) with hZ
  set Q := (quiver R).whisker k [] [t] (crossing k R a b) with hQ
  have eb : bendThree k R a b c (rightFirst k R a b c) = U * (W₁ * W₂ * W₃) * K := by
    simp [bendThree, rightFirst, whisker_whisker, hU, hW₁, hW₂, hW₃, hK, ht]
  have mW₂ : W₂ ∈ (quiver R).diagrams k [t, a, c, b, t] [t, c, a, b, t] := by
    simpa [hW₂] using whisker_crossing_mem (k := k) (R := R) [t] [b, t] a c
  have mW₂' : W₂' ∈ (quiver R).diagrams k [t, a, c, t, b] [t, c, a, t, b] := by
    simpa [hW₂'] using whisker_crossing_mem (k := k) (R := R) [t] [t, b] a c
  have mW₃ : W₃ ∈ (quiver R).diagrams k [t, c, a, b, t] [t, c, b, a, t] := by
    simpa [hW₃] using whisker_crossing_mem (k := k) (R := R) [t, c] [t] a b
  have mK : K ∈ (quiver R).diagrams k [t, c, b, a, t] [b, a, t] := by
    simpa [hK, ht, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap t) [b, a, t]
  have mK' : K' ∈ (quiver R).diagrams k [t, c, a, b, t] [a, b, t] := by
    simpa [hK', ht, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap t) [a, b, t]
  have mQ : Q ∈ (quiver R).diagrams k [a, b, t] [b, a, t] := by
    simpa [hQ] using whisker_crossing_mem (k := k) (R := R) [] [t] a b
  have mZ : Z ∈ (quiver R).diagrams k [a, t, b] [a, b, t] := by
    simpa [hZ] using whisker_crossing_mem (k := k) (R := R) [a] [] t b
  have mU' : U' ∈ (quiver R).diagrams k [t, a, b] [t, a, c, t, b] := by
    simpa [hU', ht, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [t, a] (cup c) [b]
  have e₁ : (presentation R P).Congr lam [t, a, b] [t, a, c, b, t] (U * W₁) (U' * Y) := by
    simpa [hU, hU', hW₁, hY, ht, whisker_slice, whisker_whisker] using
      (cup_pitchfork R P (lam + R.seqWeight []) b c).whisker [t, a] []
  have e₂ : (presentation R P).Congr lam [t, a, c, t, b] [t, c, a, b, t] (Y * W₂)
      (W₂' * (quiver R).whisker k [t, c, a] [] (crossing k R t b)) := by
    simpa [hY, hW₂, hW₂'] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := [t]) (m := []) (v := [])
      (crossing_mem (k := k) (R := R) a c) (crossing_mem (k := k) (R := R) t b)).symm
  have e₃ : (presentation R P).Congr lam [t, c, a, b, t] [b, a, t] (W₃ * K) (K' * Q) := by
    simpa [hW₃, hK, hK', hQ, ht, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [t] (cap t)
        (crossing_mem (k := k) (R := R) a b)).symm
  have e₄ : (presentation R P).Congr lam [t, c, a, t, b] [a, b, t]
      ((quiver R).whisker k [t, c, a] [] (crossing k R t b) * K') (K'' * Z) := by
    simpa [hK', hK'', hZ, ht, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [a] [] (cap t)
        (crossing_mem (k := k) (R := R) t b)).symm
  have e₅ : (presentation R P).Congr lam [t, a, b] [a, t, b] (U' * (W₂' * K''))
      ((quiver R).whisker k [] [b] (crossing k R t a)) := by
    simpa [bendRight, hU', hW₂', hK'', ht, whisker_slice, whisker_whisker, mul_assoc] using
      (bendRight_crossing R P (lam + R.seqWeight [b]) a c).whisker [] [b]
  rw [eb]
  refine (Congr.of_eq (by simp [mul_assoc])).trans
    ((e₁.mul_right (mul_mem_diagrams (mul_mem_diagrams mW₂ mW₃) mK)).trans
      ((Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) mU'
        ((e₂.mul_right (mul_mem_diagrams mW₃ mK)).trans
          ((Congr.of_eq (by simp [mul_assoc])).trans
          ((Congr.mul_left (S := presentation R P) mW₂' (((Congr.mul_left (S := presentation R P)
            (by simpa using whisker_crossing_mem (k := k) (R := R) [t, c, a] [] t b) e₃).trans
            ((Congr.of_eq (mul_assoc _ _ _).symm).trans (e₄.mul_right mQ))))).trans
            (Congr.of_eq (show _ = W₂' * K'' * (Z * Q) by simp [mul_assoc])))))).trans
        ((Congr.of_eq (by simp [mul_assoc])).trans ((e₅.mul_right
          (mul_mem_diagrams mZ mQ)).trans ?_)))))
  exact Congr.of_eq (by simp [leftFirst, hZ, hQ, mul_assoc])

variable (R P) in
/-- The braid move without any crossing in the difference. -/
private def BraidExact (lam : X) (a b c : SignedIndex I) : Prop :=
  leftFirst k R a b c - rightFirst k R a b c ∈ crossingLE R P lam 0 [a, b, c] [c, b, a]

private lemma BraidExact.bend {a b c : SignedIndex I}
    (h : BraidExact R P (lam + R.seqWeight [c.swap]) a b c) : BraidExact R P lam c.swap a b := by
  have h' := neg_mem (bendThree_mem_crossingLE h)
  refine mem_crossingLE_of_congr h' (Congr.symm ?_)
  have e₁ := (bendThree_rightFirst R P lam a b c).sub (bendThree_leftFirst R P lam a b c)
  refine (Congr.of_eq ?_).trans e₁
  simp [bendThree, mul_sub, sub_mul]

omit [P.IsCyclic] in
variable (R P) in
private lemma braidExact_up (lam : X) (i j l : I) : BraidExact R P lam (pos i) (pos j) (pos l) := by
  by_cases h : i = l → i = j
  · refine relations_le_crossingLE ?_
    have hr := congr_of_localRelation (LocalRelation.braid (R := R) (P := P) lam i j l h)
    simpa [TwoPresentation.Congr, leftFirst, rightFirst, crossing, whisker_slice] using hr
  · obtain ⟨rfl, hij⟩ := Classical.not_imp.1 h
    have hr := congr_of_localRelation (LocalRelation.braidDifference (R := R) (P := P) lam hij)
    refine mem_crossingLE_of_congr ?_ ((Congr.of_eq ?_).trans hr)
    · refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun r _ => mul_zero_right_mem (y := [pos i, pos j, pos i])
        (mul_zero_right_mem (y := [pos i, pos j, pos i]) ?_ ?_) ?_
      · simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
          (dotAt_mem_crossingLE (k := k) (R := R) [] (pos i) [pos j, pos i] rfl) r
      · simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
          (dotAt_mem_crossingLE (k := k) (R := R) [pos i, pos j] (pos i) [] rfl) (n 0 - 1 - r)
      · simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
          (dotAt_mem_crossingLE (k := k) (R := R) [pos i] (pos j) [pos i] rfl) (n 1)
    · simp [leftFirst, rightFirst, crossing, whisker_slice]

/-! ### Opposite strands -/

omit [P.IsCyclic] in
private lemma congr_sum {x y : SignedSequence I} {ι : Type*} {t : Finset ι}
    {f g : ι → (quiver R).DiagramAlgebra k}
    (h : ∀ n, (presentation R P).Congr lam x y (f n) (g n)) :
    (presentation R P).Congr lam x y (∑ n ∈ t, f n) (∑ n ∈ t, g n) := by
  show _ - _ ∈ _
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun n _ => h n

variable (k R) in
/-- A dot on a single strand. -/
private abbrev strand (s : SignedIndex I) : (quiver R).DiagramAlgebra k := dotAt k R [] s []

private lemma strand_pow_mem (s : SignedIndex I) (n : ℕ) :
    strand k R s ^ n ∈ (quiver R).diagrams k [s] [s] := by
  induction n with
  | zero => simpa using one_mem_diagrams [s]
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_diagrams ih (generator_mem_diagrams [] (dot s) [])

private lemma whisker_strand_pow (u v : SignedSequence I) (s : SignedIndex I) (n : ℕ) :
    (quiver R).whisker k u v (strand k R s ^ n) = dotAt k R u s v ^ n := by
  simp [map_pow, dotAt, whisker_slice]

variable (R P) in
/-- Powers of a dot slide through a crossing up to diagrams without crossings. -/
private lemma dot_pow_crossing_mem (lam : X) (s t : SignedIndex I) (n : ℕ) :
    dotAt k R [] s [t] ^ n * crossing k R s t - crossing k R s t * dotAt k R [t] s [] ^ n ∈
      crossingLE R P lam 0 [s, t] [t, s] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : dotAt k R [] s [t] ^ n ∈ crossingLE R P lam 0 [s, t] [s, t] := by
      simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
        (dotAt_mem_crossingLE (k := k) (R := R) [] s [t] rfl) n
    have h₁ := mul_zero_left_mem hd (dot_crossing_left_mem R P lam s t)
    have h₂ := mul_zero_right_mem ih
      (dotAt_mem_crossingLE (k := k) (R := R) (P := P) (lam := lam) [t] s [] rfl)
    refine mem_crossingLE_of_congr (add_mem h₁ h₂) (Congr.of_eq ?_)
    rw [pow_succ, pow_succ]
    noncomm_ring

omit [P.IsCyclic] in
variable (R P) in
/-- Dots on the two legs of a cup agree. -/
lemma cup_mul_dotAt_pow (lam : X) (s : SignedIndex I) (n : ℕ) :
    (presentation R P).Congr lam [] [s, s.swap]
      ((quiver R).slice k [] (cup s) [] * dotAt k R [s] s.swap [] ^ n)
      ((quiver R).slice k [] (cup s) [] * dotAt k R [] s [s.swap] ^ n) := by
  induction n with
  | zero => exact Congr.of_eq (by simp)
  | succ n ih =>
    have hd : dotAt k R [s] s.swap [] ∈ (quiver R).diagrams k [s, s.swap] [s, s.swap] :=
      generator_mem_diagrams [s] (dot s.swap) []
    have hcom : (presentation R P).Congr lam [s, s.swap] [s, s.swap]
        (dotAt k R [] s [s.swap] ^ n * dotAt k R [s] s.swap [])
        (dotAt k R [s] s.swap [] * dotAt k R [] s [s.swap] ^ n) := by
      simpa [map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (dot s.swap)
          (strand_pow_mem (k := k) (R := R) s n)
    have hcup : (quiver R).slice k [] (cup s) [] ∈ (quiver R).diagrams k [] [s, s.swap] :=
      generator_mem_diagrams [] (cup s) []
    have hp : dotAt k R [] s [s.swap] ^ n ∈ (quiver R).diagrams k [s, s.swap] [s, s.swap] := by
      have h := whisker_mem_diagrams [] [s.swap] (strand_pow_mem (k := k) (R := R) s n)
      simpa [whisker_strand_pow] using h
    refine (Congr.of_eq (by rw [pow_succ])).trans ((Congr.of_eq (mul_assoc _ _ _).symm
      ).trans ((ih.mul_right hd).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
        ((Congr.mul_left (S := presentation R P) hcup hcom).trans ?_))))
    refine (Congr.of_eq (mul_assoc _ _ _).symm).trans
      (((cup_mul_dotAt R P lam s).symm.mul_right hp).trans ?_)
    exact Congr.of_eq (by rw [pow_succ', mul_assoc])

omit [P.IsCyclic] in
variable (R P) in
/-- Dots on the two legs of a cap agree. -/
lemma dotAt_pow_mul_cap (lam : X) (s : SignedIndex I) (n : ℕ) :
    (presentation R P).Congr lam [s, s.swap] []
      (dotAt k R [s] s.swap [] ^ n * (quiver R).slice k [] (cap s) [])
      (dotAt k R [] s [s.swap] ^ n * (quiver R).slice k [] (cap s) []) := by
  induction n with
  | zero => exact Congr.of_eq (by simp)
  | succ n ih =>
    have hd : dotAt k R [s] s.swap [] ∈ (quiver R).diagrams k [s, s.swap] [s, s.swap] :=
      generator_mem_diagrams [s] (dot s.swap) []
    have hcom : (presentation R P).Congr lam [s, s.swap] [s, s.swap]
        (dotAt k R [] s [s.swap] ^ n * dotAt k R [s] s.swap [])
        (dotAt k R [s] s.swap [] * dotAt k R [] s [s.swap] ^ n) := by
      simpa [map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (dot s.swap)
          (strand_pow_mem (k := k) (R := R) s n)
    have hcap : (quiver R).slice k [] (cap s) [] ∈ (quiver R).diagrams k [s, s.swap] [] :=
      generator_mem_diagrams [] (cap s) []
    have hp : dotAt k R [] s [s.swap] ^ n ∈ (quiver R).diagrams k [s, s.swap] [s, s.swap] := by
      have h := whisker_mem_diagrams [] [s.swap] (strand_pow_mem (k := k) (R := R) s n)
      simpa [whisker_strand_pow] using h
    refine (Congr.of_eq (by rw [pow_succ', mul_assoc])).trans
      ((Congr.mul_left (S := presentation R P) hd ih).trans
        ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((hcom.symm.mul_right hcap).trans
          ((Congr.of_eq (mul_assoc _ _ _)).trans
            ((Congr.mul_left (S := presentation R P) hp (dotAt_mul_cap R P lam s).symm).trans
                ?_)))))
    exact Congr.of_eq (by rw [pow_succ, mul_assoc])

variable (R P) in
/-- The dotted cap, circles, dotted cup diagrams of two opposite strands. -/
private def turns (lam : X) (s : SignedIndex I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ (p q : ℕ) (B : (quiver R).DiagramAlgebra k),
    B ∈ crossingLE R P lam 0 [] [] ∧ e = dotAt k R [] s [s.swap] ^ p *
      (quiver R).slice k [] (cap s) [] * B * (quiver R).slice k [] (cup s) [] *
        dotAt k R [] s [s.swap] ^ q}

omit [P.IsCyclic] in
variable (R P) in
/-- A double crossing of opposite strands of one label is minus one plus turns. -/
private lemma crossing_square_turns (lam : X) (s : SignedIndex I) :
    ∃ e ∈ turns R P lam s, (presentation R P).Congr lam [s, s.swap] [s, s.swap]
      (crossing k R s s.swap * crossing k R s.swap s) (-1 + e) := by
  have key : ∀ {x : SignedSequence I} {u e : (quiver R).DiagramAlgebra k},
      (presentation R P).Congr lam x x 1 (-u + e) → (presentation R P).Congr lam x x u (-1 + e) :=
    fun {x u e} h => by
      have h' := h.symm.sub (Congr.refl (S := presentation R P) (lam := lam) (x := x) (y := x)
        (-u + 1))
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_right] at h'
      show u - (-1 + e) ∈ _
      have h'' := neg_mem h'
      convert h'' using 1
      abel
  cases s with
  | pos i =>
    refine ⟨∑ a ∈ Finset.range (R.coroot i lam).toNat,
        ∑ b ∈ Finset.range ((R.coroot i lam).toNat - a),
          dotAt k R [] (pos i) [neg i] ^ a * (quiver R).slice k [] (cap (pos i)) [] *
            counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - 1 - a - b) *
            (quiver R).slice k [] (cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ b,
      Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.subset_span
        ⟨a, b, _, counterclockwiseBubble_mem_crossingLE lam i lam _, rfl⟩,
      key (congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i))⟩
  | neg i =>
    refine ⟨∑ a ∈ Finset.range (-R.coroot i lam).toNat,
        ∑ b ∈ Finset.range ((-R.coroot i lam).toNat - a),
          dotAt k R [] (neg i) [pos i] ^ a * (quiver R).slice k [] (cap (neg i)) [] *
            clockwiseBubble k R i lam ((-R.coroot i lam).toNat - 1 - a - b) *
            (quiver R).slice k [] (cup (neg i)) [] * dotAt k R [] (neg i) [pos i] ^ b,
      Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.subset_span
        ⟨a, b, _, clockwiseBubble_mem_crossingLE lam i lam _, rfl⟩, ?_⟩
    refine key ((congr_of_localRelation (LocalRelation.decomposeFE (R := R) (P := P) lam i)).trans
      (Congr.add (Congr.refl _) (congr_sum fun a => congr_sum fun b => ?_)))
    have hcap := dotAt_pow_mul_cap R P lam (neg i) a
    have hcup := cup_mul_dotAt_pow R P lam (neg i) b
    have hB : clockwiseBubble k R i lam ((-R.coroot i lam).toNat - 1 - a - b) ∈
        (quiver R).diagrams k [] [] :=
      crossingLE_le_diagrams (R := R) (P := P) (lam := lam) (clockwiseBubble_mem_crossingLE lam i
          lam _)
    have hm : ∀ n : ℕ, dotAt k R [neg i] (pos i) [] ^ n ∈
        (quiver R).diagrams k [neg i, pos i] [neg i, pos i] := fun n => by
      have h := whisker_mem_diagrams [neg i] [] (strand_pow_mem (k := k) (R := R) (pos i) n)
      simpa [whisker_strand_pow] using h
    have hl : ∀ n : ℕ, dotAt k R [] (neg i) [pos i] ^ n ∈
        (quiver R).diagrams k [neg i, pos i] [neg i, pos i] := fun n => by
      have h := whisker_mem_diagrams [] [pos i] (strand_pow_mem (k := k) (R := R) (neg i) n)
      simpa [whisker_strand_pow] using h
    have hcap' : (quiver R).slice k [] (cap (neg i)) [] ∈
        (quiver R).diagrams k [neg i, pos i] [] := generator_mem_diagrams [] (cap (neg i)) []
    have hcupm : (quiver R).slice k [] (cup (neg i)) [] ∈
        (quiver R).diagrams k [] [neg i, pos i] := generator_mem_diagrams [] (cup (neg i)) []
    refine ((hcap.mul_right hB).mul_right hcupm |>.mul_right (hm b)).trans ?_
    refine (Congr.of_eq (mul_assoc _ _ _)).trans ((Congr.mul_left (S := presentation R P)
      (mul_mem_diagrams (mul_mem_diagrams (hl a) hcap') hB) hcup).trans ?_)
    exact Congr.of_eq (by simp [mul_assoc])

/-- A dotted cup loses a crossing in the braid move. -/
private lemma cup_rightFirst_mem (lam : X) (a c : SignedIndex I) (q : ℕ) :
    (quiver R).whisker k [] [c]
        ((quiver R).slice k [] (cup a) [] * dotAt k R [] a [a.swap] ^ q) *
      rightFirst k R a a.swap c ∈ crossingLE R P lam 2 [c] [c, a.swap, a] := by
  set b := a.swap with hb
  set U := (quiver R).slice k [] (cup a) [c] with hU
  set U' := (quiver R).slice k [c] (cup a) [] with hU'
  set P₁ := (quiver R).whisker k [] [b, c] (strand k R a ^ q) with hP₁
  set P₂ := (quiver R).whisker k [] [c, b] (strand k R a ^ q) with hP₂
  set P₃ := (quiver R).whisker k [c] [b] (strand k R a ^ q) with hP₃
  set Y := (quiver R).whisker k [a] [] (crossing k R b c) with hY
  set Y' := (quiver R).whisker k [] [b] (crossing k R c a) with hY'
  set Z := (quiver R).whisker k [] [b] (crossing k R a c) with hZ
  set W := (quiver R).whisker k [c] [] (crossing k R a b) with hW
  have e0 : (quiver R).whisker k [] [c]
      ((quiver R).slice k [] (cup a) [] * dotAt k R [] a [b] ^ q) * rightFirst k R a b c =
      U * P₁ * Y * Z * W := by
    simp [rightFirst, hU, hP₁, hY, hZ, hW, whisker_slice, dotAt, mul_assoc]
  have mU : U ∈ (quiver R).diagrams k [c] [a, b, c] := by
    simpa [hU, hb, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cup a) [c]
  have mY : Y ∈ (quiver R).diagrams k [a, b, c] [a, c, b] := by
    simpa [hY] using whisker_crossing_mem (k := k) (R := R) [a] [] b c
  have mZ : Z ∈ (quiver R).diagrams k [a, c, b] [c, a, b] := by
    simpa [hZ] using whisker_crossing_mem (k := k) (R := R) [] [b] a c
  have mW : W ∈ (quiver R).diagrams k [c, a, b] [c, b, a] := by
    simpa [hW] using whisker_crossing_mem (k := k) (R := R) [c] [] a b
  have lU : U ∈ crossingLE R P lam 0 [c] [a, b, c] := by
    simpa [hU, hb] using cup_mem_crossingLE (k := k) (R := R) (P := P) [] a [c]
  have lY : Y ∈ crossingLE R P lam 1 [a, b, c] [a, c, b] := by
    simpa [hY] using whisker_crossing_mem_crossingLE (k := k) (R := R) (P := P) [a] [] b c
  have lW : W ∈ crossingLE R P lam 1 [c, a, b] [c, b, a] := by
    simpa [hW] using whisker_crossing_mem_crossingLE (k := k) (R := R) (P := P) [c] [] a b
  have lU' : U' ∈ crossingLE R P lam 0 [c] [c, a, b] := by
    simpa [hU', hb] using cup_mem_crossingLE (k := k) (R := R) (P := P) [c] a []
  have lsq : Y' * Z ∈ crossingLE R P lam 0 [c, a, b] [c, a, b] := by
    have h := whisker_mem_crossingLE [] [b] (lam := lam) rfl
      (crossing_mul_crossing_mem R P (lam + R.seqWeight [b]) c a)
    simpa [hY', hZ] using h
  have lP₃ : P₃ ∈ crossingLE R P lam 0 [c, a, b] [c, a, b] := by
    have h := pow_mem_crossingLE (R := R) (P := P) (lam := lam)
      (dotAt_mem_crossingLE (k := k) (R := R) [c] a [b] rfl) q
    simpa [hP₃, whisker_strand_pow] using h
  have hslide : (presentation R P).Congr lam [a, b, c] [a, c, b] (P₁ * Y) (Y * P₂) := by
    simpa [hP₁, hP₂, hY] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
        (v := [])
      (strand_pow_mem (k := k) (R := R) a q) (crossing_mem (k := k) (R := R) b c)
  have ldiff : P₂ * Z - Z * P₃ ∈ crossingLE R P lam 0 [a, c, b] [c, a, b] := by
    have h := whisker_mem_crossingLE [] [b] (lam := lam) rfl
      (dot_pow_crossing_mem R P (lam + R.seqWeight [b]) a c q)
    simpa [hP₂, hP₃, hZ, whisker_whisker, map_pow, dotAt, whisker_slice] using h
  have hfork : (presentation R P).Congr lam [c] [a, c, b] (U * Y) (U' * Y') := by
    simpa [hU, hU', hY, hY', hb] using (cup_pitchfork R P lam c a).symm
  have h₁ := mul_mem_crossingLE (mul_zero_right_mem (mul_zero_left_mem lU lY) ldiff) lW
  have hfirst := crossingLE_mono (n := 2) (Nat.le_refl _) h₁
  have h₂ := mul_zero_left_mem (mul_zero_right_mem (mul_zero_left_mem lU' lsq) lP₃) lW
  have hsecond := crossingLE_mono (n := 2) one_le_two h₂
  rw [e0]
  refine mem_crossingLE_of_congr (add_mem hfirst hsecond) ?_
  refine (Congr.of_eq (by simp [mul_assoc])).trans
    ((Congr.mul_left (S := presentation R P) mU (hslide.mul_right (mul_mem_diagrams mZ mW))).trans
        ?_)
  refine (Congr.of_eq (show U * (Y * P₂ * (Z * W)) =
    U * Y * (P₂ * Z - Z * P₃) * W + U * Y * (Z * P₃ * W) by noncomm_ring)).trans
      (Congr.add (Congr.refl _) ?_)
  refine (hfork.mul_right (mul_mem_diagrams (mul_mem_diagrams mZ
    (crossingLE_le_diagrams lP₃)) mW)).trans (Congr.of_eq (by simp [mul_assoc]))

/-- A dotted cap loses a crossing in the braid move. -/
private lemma leftFirst_cap_mem (lam : X) (a c : SignedIndex I) (p : ℕ) :
    leftFirst k R a a.swap c * (quiver R).whisker k [c] []
        (dotAt k R [a.swap] a [] ^ p * (quiver R).slice k [] (cap a.swap) []) ∈
      crossingLE R P lam 2 [a, a.swap, c] [c] := by
  set b := a.swap with hb
  set T := (quiver R).whisker k [] [c] (crossing k R a b) with hT
  set Y := (quiver R).whisker k [b] [] (crossing k R a c) with hY
  set Y' := (quiver R).whisker k [b] [] (crossing k R c a) with hY'
  set Z := (quiver R).whisker k [] [a] (crossing k R b c) with hZ
  set P₁ := (quiver R).whisker k [c, b] [] (strand k R a ^ p) with hP₁
  set P₂ := (quiver R).whisker k [b, c] [] (strand k R a ^ p) with hP₂
  set P₃ := (quiver R).whisker k [b] [c] (strand k R a ^ p) with hP₃
  set V := (quiver R).slice k [c] (cap b) [] with hV
  set V' := (quiver R).slice k [] (cap b) [c] with hV'
  have e0 : leftFirst k R a b c * (quiver R).whisker k [c] []
      (dotAt k R [b] a [] ^ p * (quiver R).slice k [] (cap b) []) = T * Y * Z * P₁ * V := by
    simp [leftFirst, hT, hY, hZ, hP₁, hV, whisker_slice, dotAt, mul_assoc]
  have mT : T ∈ (quiver R).diagrams k [a, b, c] [b, a, c] := by
    simpa [hT] using whisker_crossing_mem (k := k) (R := R) [] [c] a b
  have mY : Y ∈ (quiver R).diagrams k [b, a, c] [b, c, a] := by
    simpa [hY] using whisker_crossing_mem (k := k) (R := R) [b] [] a c
  have mZ : Z ∈ (quiver R).diagrams k [b, c, a] [c, b, a] := by
    simpa [hZ] using whisker_crossing_mem (k := k) (R := R) [] [a] b c
  have mV : V ∈ (quiver R).diagrams k [c, b, a] [c] := by
    simpa [hV, hb, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [c] (cap b) []
  have lT : T ∈ crossingLE R P lam 1 [a, b, c] [b, a, c] := by
    simpa [hT] using whisker_crossing_mem_crossingLE (k := k) (R := R) (P := P) [] [c] a b
  have lZ : Z ∈ crossingLE R P lam 1 [b, c, a] [c, b, a] := by
    simpa [hZ] using whisker_crossing_mem_crossingLE (k := k) (R := R) (P := P) [] [a] b c
  have lV : V ∈ crossingLE R P lam 0 [c, b, a] [c] := by
    simpa [hV, hb] using cap_mem_crossingLE (k := k) (R := R) (P := P) [c] b []
  have lV' : V' ∈ crossingLE R P lam 0 [b, a, c] [c] := by
    simpa [hV', hb] using cap_mem_crossingLE (k := k) (R := R) (P := P) [] b [c]
  have lsq : Y * Y' ∈ crossingLE R P lam 0 [b, a, c] [b, a, c] := by
    have h := whisker_mem_crossingLE [b] [] (lam := lam) (mu := lam) (by simp)
      (crossing_mul_crossing_mem R P lam a c)
    simpa [hY', hY] using h
  have lP₃ : P₃ ∈ crossingLE R P lam 0 [b, a, c] [b, a, c] := by
    have h := pow_mem_crossingLE (R := R) (P := P) (lam := lam)
      (dotAt_mem_crossingLE (k := k) (R := R) [b] a [c] rfl) p
    simpa [hP₃, whisker_strand_pow] using h
  have hslide : (presentation R P).Congr lam [b, c, a] [c, b, a] (Z * P₁) (P₂ * Z) := by
    simpa [hP₁, hP₂, hZ] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
        (v := [])
      (crossing_mem (k := k) (R := R) b c) (strand_pow_mem (k := k) (R := R) a p)
  have ldiff : P₃ * Y - Y * P₂ ∈ crossingLE R P lam 0 [b, a, c] [b, c, a] := by
    have h := whisker_mem_crossingLE [b] [] (lam := lam) (mu := lam) (by simp)
      (dot_pow_crossing_mem R P lam a c p)
    simpa [hP₂, hP₃, hY, whisker_whisker, map_pow, dotAt, whisker_slice] using h
  have hfork : (presentation R P).Congr lam [b, c, a] [c] (Z * V) (Y' * V') := by
    simpa [hV, hV', hZ, hY', hb] using cap_pitchfork R P lam c b
  have h₁ := mul_zero_right_mem (mul_mem_crossingLE (mul_zero_right_mem lT ldiff) lZ) lV
  have hfirst := neg_mem (crossingLE_mono (n := 2) (Nat.le_refl _) h₁)
  have h₂ := mul_zero_right_mem (mul_zero_right_mem (mul_zero_right_mem lT lP₃) lsq) lV'
  have hsecond := crossingLE_mono (n := 2) one_le_two h₂
  rw [e0]
  refine mem_crossingLE_of_congr (add_mem hfirst hsecond) ?_
  refine (Congr.of_eq (show T * Y * Z * P₁ * V = T * Y * (Z * P₁ * V) by
    simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mT mY)
      (hslide.mul_right mV)).trans ?_)
  refine (Congr.of_eq (show T * Y * (P₂ * Z * V) =
    -(T * (P₃ * Y - Y * P₂) * Z * V) + T * P₃ * Y * (Z * V) by noncomm_ring)).trans
      (Congr.add (Congr.refl _) ((Congr.mul_left (S := presentation R P)
        (mul_mem_diagrams (mul_mem_diagrams mT (crossingLE_le_diagrams lP₃)) mY) hfork).trans
          (Congr.of_eq (by simp [mul_assoc]))))

omit [P.IsCyclic] in
/-- The braid move of a cyclic orientation from that of its neighbour. -/
private lemma triangle_mem {a b c : SignedIndex I} (ε : ℤˣ)
    (h : BraidExact R P lam b a c)
    (h₁ : (presentation R P).Congr (lam + R.seqWeight [c]) [a, b] [a, b]
      (crossing k R a b * crossing k R b a) ((ε : ℤ) • 1 + e))
    (he : (quiver R).whisker k [] [c] e * rightFirst k R a b c ∈
      crossingLE R P lam 2 [a, b, c] [c, b, a])
    (h₂ : (presentation R P).Congr lam [b, a] [b, a]
      (crossing k R b a * crossing k R a b) ((ε : ℤ) • 1 + e'))
    (he' : leftFirst k R a b c * (quiver R).whisker k [c] [] e' ∈
      crossingLE R P lam 2 [a, b, c] [c, b, a]) :
    leftFirst k R a b c - rightFirst k R a b c ∈ crossingLE R P lam 2 [a, b, c] [c, b, a] := by
  set T := (quiver R).whisker k [] [c] (crossing k R a b) with hT
  set B := (quiver R).whisker k [c] [] (crossing k R a b) with hB
  have lT : T ∈ crossingLE R P lam 1 [a, b, c] [b, a, c] := by
    simpa [hT] using whisker_crossing_mem_crossingLE (k := k) (R := R) (P := P) [] [c] a b
  have lB : B ∈ crossingLE R P lam 1 [c, a, b] [c, b, a] := by
    simpa [hB] using whisker_crossing_mem_crossingLE (k := k) (R := R) (P := P) [c] [] a b
  have hm₁ := mul_mem_crossingLE (mul_zero_right_mem lT h) lB
  have hm := crossingLE_mono (n := 2) (Nat.le_refl _) hm₁
  have mR : rightFirst k R a b c ∈ (quiver R).diagrams k [a, b, c] [c, b, a] := by
    refine mul_mem_diagrams (y := [c, a, b]) (mul_mem_diagrams (y := [a, c, b]) ?_ ?_) ?_
    · simpa using whisker_crossing_mem (k := k) (R := R) [a] [] b c
    · simpa using whisker_crossing_mem (k := k) (R := R) [] [b] a c
    · simpa using whisker_crossing_mem (k := k) (R := R) [c] [] a b
  have mL : leftFirst k R a b c ∈ (quiver R).diagrams k [a, b, c] [c, b, a] := by
    refine mul_mem_diagrams (y := [b, c, a]) (mul_mem_diagrams (y := [b, a, c]) ?_ ?_) ?_
    · simpa using whisker_crossing_mem (k := k) (R := R) [] [c] a b
    · simpa using whisker_crossing_mem (k := k) (R := R) [b] [] a c
    · simpa using whisker_crossing_mem (k := k) (R := R) [] [a] b c
  have k₁ : (presentation R P).Congr lam [a, b, c] [c, b, a] (T * leftFirst k R b a c * B)
      ((ε : ℤ) • rightFirst k R a b c +
        (quiver R).whisker k [] [c] e * rightFirst k R a b c) := by
    refine (Congr.of_eq ?_).trans (((h₁.whisker [] [c]).mul_right mR).trans (Congr.of_eq ?_))
    · simp [hT, hB, leftFirst, rightFirst, mul_assoc]
    · simp [add_mul]
  have k₂ : (presentation R P).Congr lam [a, b, c] [c, b, a] (T * rightFirst k R b a c * B)
      ((ε : ℤ) • leftFirst k R a b c +
        leftFirst k R a b c * (quiver R).whisker k [c] [] e') := by
    have h₂' : (presentation R P).Congr lam [c, b, a] [c, b, a]
        ((quiver R).whisker k [c] [] (crossing k R b a * crossing k R a b))
        ((quiver R).whisker k [c] [] ((ε : ℤ) • 1 + e')) := by
      have h₂'' : (presentation R P).Congr (lam + R.seqWeight []) [b, a] [b, a]
          (crossing k R b a * crossing k R a b) ((ε : ℤ) • 1 + e') := by simpa using h₂
      simpa using h₂''.whisker [c] []
    refine (Congr.of_eq ?_).trans
      ((Congr.mul_left (S := presentation R P) mL h₂').trans (Congr.of_eq ?_))
    · simp [hT, hB, leftFirst, rightFirst, mul_assoc]
    · rw [map_add, map_zsmul, map_one, mul_add, mul_smul_comm, mul_one]
  have hd : (ε : ℤ) • (rightFirst k R a b c - leftFirst k R a b c) ∈
      crossingLE R P lam 2 [a, b, c] [c, b, a] := by
    refine mem_crossingLE_of_congr (add_mem (sub_mem hm he) he') (Congr.symm ?_)
    refine ((Congr.of_eq (?_ : _ = T * leftFirst k R b a c * B - T * rightFirst k R b a c * B -
      (quiver R).whisker k [] [c] e * rightFirst k R a b c +
      leftFirst k R a b c * (quiver R).whisker k [c] [] e')).trans
      (Congr.add (Congr.sub (Congr.sub k₁ k₂) (Congr.refl _)) (Congr.refl _))).trans
        (Congr.of_eq ?_)
    · simp [mul_sub, sub_mul]
    · rw [smul_sub]
      abel
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using neg_mem hd
  · simpa [sub_eq_neg_add, add_comm] using hd

variable (R P) in
/-- The braid move of a cyclic orientation with one label on its opposite strands. -/
private lemma braid_same_label (lam : X) (a c : SignedIndex I) (h : BraidExact R P lam a.swap a c) :
    leftFirst k R a a.swap c - rightFirst k R a a.swap c ∈
      crossingLE R P lam 2 [a, a.swap, c] [c, a.swap, a] := by
  obtain ⟨e, he, h₁⟩ := crossing_square_turns R P (lam + R.seqWeight [c]) a
  obtain ⟨e', he', h₂⟩ := crossing_square_turns R P lam a.swap
  rw [swap_swap] at h₂
  refine triangle_mem (-1) h (e := e) (e' := e') (by simpa using h₁) ?_ (by simpa using h₂) ?_
  · refine Submodule.span_le (p := (crossingLE R P lam 2 [a, a.swap, c] [c, a.swap, a]).comap
      (LinearMap.mulRight k (rightFirst k R a a.swap c) ∘ₗ
        ((quiver R).whisker k [] [c]).toLinearMap)) |>.2 ?_ he
    rintro _ ⟨p, q, B, hB, rfl⟩
    have hp : dotAt k R [] a [a.swap] ^ p ∈
        crossingLE R P (lam + R.seqWeight [c]) 0 [a, a.swap] [a, a.swap] := by
      simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam + R.seqWeight [c])
        (dotAt_mem_crossingLE (k := k) (R := R) [] a [a.swap] (x := [a, a.swap]) rfl) p
    have hc : (quiver R).slice k [] (cap a) [] ∈
        crossingLE R P (lam + R.seqWeight [c]) 0 [a, a.swap] [] := by
      simpa using cap_mem_crossingLE (k := k) (R := R) (P := P) [] a []
    have hA : (quiver R).whisker k [] [c]
        (dotAt k R [] a [a.swap] ^ p * (quiver R).slice k [] (cap a) [] * B) ∈
          crossingLE R P lam 0 [a, a.swap, c] [c] := by
      simpa using whisker_mem_crossingLE (lam := lam) [] [c] rfl
        (mul_zero_right_mem (mul_zero_right_mem hp hc) hB)
    have := mul_zero_left_mem hA (cup_rightFirst_mem (R := R) (P := P) lam a c q)
    simpa [mul_assoc] using this
  · refine Submodule.span_le (p := (crossingLE R P lam 2 [a, a.swap, c] [c, a.swap, a]).comap
      (LinearMap.mulLeft k (leftFirst k R a a.swap c) ∘ₗ
        ((quiver R).whisker k [c] []).toLinearMap)) |>.2 ?_ he'
    rintro _ ⟨p, q, B, hB, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    have hp : dotAt k R [] a.swap [a] ^ q ∈ crossingLE R P lam 0 [a.swap, a] [a.swap, a] := by
      simpa using pow_mem_crossingLE (R := R) (P := P) (lam := lam)
        (dotAt_mem_crossingLE (k := k) (R := R) [] a.swap [a] (x := [a.swap, a]) rfl) q
    have hc : (quiver R).slice k [] (cup a.swap) [] ∈ crossingLE R P lam 0 [] [a.swap, a] := by
      simpa using cup_mem_crossingLE (k := k) (R := R) (P := P) [] a.swap []
    have hA : (quiver R).whisker k [c] []
        (B * (quiver R).slice k [] (cup a.swap) [] * dotAt k R [] a.swap [a] ^ q) ∈
          crossingLE R P lam 0 [c] [c, a.swap, a] := by
      simpa using whisker_mem_crossingLE (lam := lam) (mu := lam) [c] [] (by simp)
        (mul_zero_right_mem (mul_zero_right_mem hB hc) hp)
    have h₀ := mul_zero_right_mem (leftFirst_cap_mem (R := R) (P := P) lam a c p) hA
    refine mem_crossingLE_of_congr (by simpa using h₀) ?_
    have hcap := dotAt_pow_mul_cap R P lam a.swap p
    rw [swap_swap] at hcap
    have hcap' : (presentation R P).Congr lam [c, a.swap, a] [c]
        ((quiver R).whisker k [c] [] (dotAt k R [a.swap] a [] ^ p *
          (quiver R).slice k [] (cap a.swap) []))
        ((quiver R).whisker k [c] [] (dotAt k R [] a.swap [a] ^ p *
          (quiver R).slice k [] (cap a.swap) [])) := by
      have hcap'' : (presentation R P).Congr (lam + R.seqWeight []) [a.swap, a] []
          (dotAt k R [a.swap] a [] ^ p * (quiver R).slice k [] (cap a.swap) [])
          (dotAt k R [] a.swap [a] ^ p * (quiver R).slice k [] (cap a.swap) []) := by
        simpa using hcap
      simpa using hcap''.whisker [c] []
    have mL : leftFirst k R a a.swap c ∈
        (quiver R).diagrams k [a, a.swap, c] [c, a.swap, a] := by
      refine mul_mem_diagrams (y := [a.swap, c, a]) (mul_mem_diagrams (y := [a.swap, a, c]) ?_ ?_)
        ?_
      · simpa using whisker_crossing_mem (k := k) (R := R) [] [c] a a.swap
      · simpa using whisker_crossing_mem (k := k) (R := R) [a.swap] [] a c
      · simpa using whisker_crossing_mem (k := k) (R := R) [] [a] a.swap c
    have := (Congr.mul_left (S := presentation R P) mL hcap'.symm).mul_right
      (crossingLE_le_diagrams hA)
    simpa [mul_assoc] using this

omit [P.IsCyclic] in
/-- The braid move of a cyclic orientation with two labels on its opposite strands. -/
private lemma braid_mixed_label (lam : X) (a b c : SignedIndex I) (h : BraidExact R P lam b a c)
    (h₁ : ∀ lam, (presentation R P).Congr lam [a, b] [a, b]
      (crossing k R a b * crossing k R b a) 1)
    (h₂ : ∀ lam, (presentation R P).Congr lam [b, a] [b, a]
      (crossing k R b a * crossing k R a b) 1) :
    leftFirst k R a b c - rightFirst k R a b c ∈ crossingLE R P lam 2 [a, b, c] [c, b, a] :=
  triangle_mem 1 h (e := 0) (e' := 0) (by simpa using h₁ _)
    (by simp) (by simpa using h₂ lam) (by simp)

variable (R P) in
private lemma braidExact_neg_pos_pos (lam : X) (i j l : I) :
    BraidExact R P lam (neg i) (pos j) (pos l) :=
  BraidExact.bend (a := pos j) (b := pos l) (c := pos i) (braidExact_up R P _ j l i)

variable (R P) in
/-- The braid move of one upward and two downward strands holds up to diagrams without
crossings. -/
lemma triple_crossing_pos_neg_neg_mem (lam : X) (i j l : I) :
    (quiver R).whisker k [] [neg l] (crossing k R (pos i) (neg j)) *
        (quiver R).whisker k [neg j] [] (crossing k R (pos i) (neg l)) *
          (quiver R).whisker k [] [pos i] (crossing k R (neg j) (neg l)) -
      (quiver R).whisker k [pos i] [] (crossing k R (neg j) (neg l)) *
        (quiver R).whisker k [] [neg j] (crossing k R (pos i) (neg l)) *
          (quiver R).whisker k [neg l] [] (crossing k R (pos i) (neg j)) ∈
      crossingLE R P lam 0 [pos i, neg j, neg l] [neg l, neg j, pos i] := by
  show BraidExact R P lam (pos i) (neg j) (neg l)
  exact BraidExact.bend (a := neg j) (b := neg l) (c := neg i)
    (BraidExact.bend (a := neg l) (b := neg i) (c := pos j)
      (BraidExact.bend (a := neg i) (b := pos j) (c := pos l)
        (braidExact_neg_pos_pos R P _ i j l)))

variable (R P) in
/-- The braid move holds up to diagrams with at most two crossings, for all orientations. -/
lemma triple_crossing_mem (lam : X) (a b c : SignedIndex I) :
    (quiver R).whisker k [] [c] (crossing k R a b) *
        (quiver R).whisker k [b] [] (crossing k R a c) *
          (quiver R).whisker k [] [a] (crossing k R b c) -
      (quiver R).whisker k [a] [] (crossing k R b c) *
        (quiver R).whisker k [] [b] (crossing k R a c) *
          (quiver R).whisker k [c] [] (crossing k R a b) ∈
      crossingLE R P lam 2 [a, b, c] [c, b, a] := by
  show leftFirst k R a b c - rightFirst k R a b c ∈ _
  have hle : ∀ {lam : X} {a b c : SignedIndex I}, BraidExact R P lam a b c →
      leftFirst k R a b c - rightFirst k R a b c ∈ crossingLE R P lam 2 [a, b, c] [c, b, a] :=
    fun h => crossingLE_mono (Nat.zero_le _) h
  have npp : ∀ (lam : X) (i j l : I), BraidExact R P lam (neg i) (pos j) (pos l) := fun lam i j l =>
    braidExact_neg_pos_pos R P lam i j l
  have nnp : ∀ (lam : X) (i j l : I), BraidExact R P lam (neg i) (neg j) (pos l) := fun lam i j l =>
    BraidExact.bend (a := neg j) (b := pos l) (c := pos i) (npp _ j l i)
  have nnn : ∀ (lam : X) (i j l : I), BraidExact R P lam (neg i) (neg j) (neg l) := fun lam i j l =>
    BraidExact.bend (a := neg j) (b := neg l) (c := pos i) (nnp _ j l i)
  have pnn : ∀ (lam : X) (i j l : I), BraidExact R P lam (pos i) (neg j) (neg l) := fun lam i j l =>
    triple_crossing_pos_neg_neg_mem R P lam i j l
  have ppn : ∀ (lam : X) (i j l : I), BraidExact R P lam (pos i) (pos j) (neg l) := fun lam i j l =>
    BraidExact.bend (a := pos j) (b := neg l) (c := neg i) (pnn _ j l i)
  cases a with
  | pos i =>
    cases b with
    | pos j =>
      cases c with
      | pos l => exact hle (braidExact_up R P lam i j l)
      | neg l => exact hle (ppn lam i j l)
    | neg j =>
      cases c with
      | pos l =>
        rcases eq_or_ne i j with rfl | hij
        · exact braid_same_label R P lam (pos i) (pos l) (npp lam i i l)
        · exact braid_mixed_label lam (pos i) (neg j) (pos l) (npp lam j i l)
            (fun w => (congr_of_localRelation (LocalRelation.mixedEF (R := R) (P := P) w hij)).trans
              (Congr.of_eq (by simp)))
            (fun w => (congr_of_localRelation (LocalRelation.mixedFE (R := R) (P := P) w
                hij.symm)).trans
              (Congr.of_eq (by simp)))
      | neg l => exact hle (pnn lam i j l)
  | neg i =>
    cases b with
    | pos j =>
      cases c with
      | pos l => exact hle (npp lam i j l)
      | neg l =>
        rcases eq_or_ne i j with rfl | hij
        · exact braid_same_label R P lam (neg i) (neg l) (pnn lam i i l)
        · exact braid_mixed_label lam (neg i) (pos j) (neg l) (pnn lam j i l)
            (fun w => (congr_of_localRelation (LocalRelation.mixedFE (R := R) (P := P) w hij)).trans
              (Congr.of_eq (by simp)))
            (fun w => (congr_of_localRelation (LocalRelation.mixedEF (R := R) (P := P) w
                hij.symm)).trans
              (Congr.of_eq (by simp)))
    | neg j =>
      cases c with
      | pos l => exact hle (nnp lam i j l)
      | neg l => exact hle (nnn lam i j l)

end CategorifiedQuantumGroup

end Canon

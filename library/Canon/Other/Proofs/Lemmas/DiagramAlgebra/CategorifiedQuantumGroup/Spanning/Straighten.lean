import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.ArcMoves

/-!
# Straightening an arc

A cap joining a leg of an arc to a strand outside the arc straightens it: what is left is a strand
with dots, carried across the strands that the arc enclosed.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable (R P) in
/-- A zigzag with dots is a strand with dots. -/
lemma whisker_arc_nil_mul_cap [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (j : ℕ) :
    (presentation R P).Congr lam [s] [s]
      ((quiver R).whisker k [s] [] (arc k R [] s.swap [] [] j) *
        (quiver R).slice k [] (Generator.cap s) [s])
      (dotAt k R [] s [] ^ j) := by
  induction j with
  | zero =>
    simpa [arc, chain, whisker_slice] using zigzagRight_whisker (R := R) (P := P) (lam := lam) []
        [] s
  | succ j ih =>
    set A := (quiver R).whisker k [s] [] (arc k R [] s.swap [] [] j) with hA
    have hAm : A ∈ (quiver R).diagrams k [s] [s, s.swap, s] := by
      simpa [hA] using whisker_mem_diagrams [s] [] (arc_mem (k := k) (R := R) [] s.swap [] [] j)
    have h₁ : (presentation R P).Congr lam [s, s.swap, s] [s]
        (dotAt k R [s] s.swap [s] * (quiver R).slice k [] (Generator.cap s) [s])
        (dotAt k R [] s [s.swap, s] * (quiver R).slice k [] (Generator.cap s) [s]) := by
      simpa [dotAt, whisker_slice] using
        ((dotAt_mul_cap R P (lam + R.seqWeight [s]) s).whisker [] [s]).symm
    have h₂ : (presentation R P).Congr lam [s] [s, s.swap, s]
        (A * dotAt k R [] s [s.swap, s]) (dotAt k R [] s [] * A) := by
      simpa [hA, dotAt, Generator.source, Generator.target] using
        (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (Generator.dot s)
          (arc_mem (k := k) (R := R) [] s.swap [] [] j)).symm
    have hcap : (quiver R).slice k [] (Generator.cap s) [s] ∈
        (quiver R).diagrams k [s, s.swap, s] [s] := generator_mem_diagrams [] (Generator.cap s) [s]
    have e : (quiver R).whisker k [s] [] (arc k R [] s.swap [] [] (j + 1)) =
        A * dotAt k R [s] s.swap [s] := by
      simp [hA, arc, chain, pow_succ, dotAt, whisker_slice, mul_assoc]
    rw [e, pow_succ', mul_assoc]
    refine (Congr.mul_left hAm h₁).trans ((Congr.of_eq (mul_assoc _ _ _).symm).trans
      ((h₂.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
        (Congr.mul_left (generator_mem_diagrams [] (Generator.dot s) []) ih))))

variable (R P) in
/-- A cap joining the left leg of an arc to the strand on its left straightens the arc. -/
lemma whisker_arc_mul_cap_left [P.IsCyclic] (lam : X) (s : SignedIndex I)
    (c : SignedSequence I) (j : ℕ) :
    (presentation R P).Congr lam ([s] ++ c) (c ++ [s])
      ((quiver R).whisker k [s] [] (arc k R [] s.swap c [] j) *
        (quiver R).slice k [] (Generator.cap s) (c ++ [s]))
      (dotAt k R [] s c ^ j * chain k R s c) := by
  have hl : (quiver R).whisker k [s] c (arc k R [] s.swap [] [] j) ∈
      (quiver R).diagrams k ([s] ++ c) ([s, s.swap, s] ++ c) := by
    simpa using whisker_mem_diagrams [s] c (arc_mem (k := k) (R := R) [] s.swap [] [] j)
  have h₁ : (presentation R P).Congr lam ([s, s.swap, s] ++ c) (c ++ [s])
      ((quiver R).whisker k [s, s.swap] [] (chain k R s c) *
        (quiver R).slice k [] (Generator.cap s) (c ++ [s]))
      ((quiver R).slice k [] (Generator.cap s) ([s] ++ c) * chain k R s c) := by
    simpa [Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (Generator.cap s)
        (chain_mem (k := k) (R := R) s c)).symm
  have h₂ : (presentation R P).Congr lam ([s] ++ c) ([s] ++ c)
      ((quiver R).whisker k [] c ((quiver R).whisker k [s] [] (arc k R [] s.swap [] [] j) *
        (quiver R).slice k [] (Generator.cap s) [s]))
      ((quiver R).whisker k [] c (dotAt k R [] s [] ^ j)) := by
    simpa using (whisker_arc_nil_mul_cap R P (lam + R.seqWeight c) s j).whisker [] c
  refine (Congr.of_eq ?_).trans ((Congr.mul_left hl h₁).trans ((Congr.of_eq ?_).trans
    ((h₂.mul_right (chain_mem (k := k) (R := R) s c)).trans (Congr.of_eq ?_))))
  · rw [arc_eq_mul]
    simp [whisker_whisker, mul_assoc]
  · simp [whisker_whisker, whisker_slice, mul_assoc]
  · simp [dotAt, whisker_slice]

variable (R P) in
/-- An arc without dots is a cup at the right with its left leg carried to the left. -/
lemma arc_zero_congr_chainLeft [P.IsCyclic] (s : SignedIndex I) :
    ∀ (lam : X) (c : SignedSequence I), (presentation R P).Congr lam c ([s] ++ c ++ [s.swap])
      (arc k R [] s c [] 0)
      ((quiver R).slice k c (Generator.cup s) [] *
        (quiver R).whisker k [] [s.swap] (chainLeft k R s c))
  | lam, [] => Congr.of_eq (by simp [arc, chain, chainLeft])
  | lam, q :: c => by
    have h : (presentation R P).Congr lam ([q] ++ c) ([q, s] ++ c ++ [s.swap])
        ((quiver R).whisker k [q] [] (arc k R [] s c [] 0))
        ((quiver R).whisker k [q] [] ((quiver R).slice k c (Generator.cup s) [] *
          (quiver R).whisker k [] [s.swap] (chainLeft k R s c))) := by
      simpa using congr_whiskerLeft [q] (arc_zero_congr_chainLeft s lam c)
    have hX : (quiver R).whisker k [] (c ++ [s.swap]) (crossing k R q s) ∈
        (quiver R).diagrams k ([q, s] ++ c ++ [s.swap]) ([s, q] ++ c ++ [s.swap]) := by
      simpa using whisker_mem_diagrams [] (c ++ [s.swap]) (crossing_mem (k := k) (R := R) q s)
    refine (arc_cons_congr R P lam q s c).trans ((h.mul_right hX).trans (Congr.of_eq ?_))
    simp [chainLeft, whisker_slice, whisker_whisker, mul_assoc]

variable (R P) in
/-- A cap joining the right leg of an arc to the strand on its right straightens the arc. -/
lemma whisker_arc_mul_cap_right [P.IsCyclic] (lam : X) (s : SignedIndex
    I)
    (c : SignedSequence I) (j : ℕ) :
    (presentation R P).Congr lam (c ++ [s]) ([s] ++ c)
      ((quiver R).whisker k [] [s] (arc k R [] s c [] j) *
        (quiver R).slice k ([s] ++ c) (Generator.cap s.swap) [])
      (chainLeft k R s c * dotAt k R [] s c ^ j) := by
  have hd : dotAt k R [] s [] ^ j ∈ (quiver R).diagrams k [s] [s] :=
    crossingLE_le_diagrams (R := R) (P := P) (lam := lam) (pow_mem_crossingLE
      (dotAt_mem_crossingLE (k := k) (R := R) [] s [] rfl) j)
  have hcap : (quiver R).slice k ([s] ++ c) (Generator.cap s.swap) [] ∈
      (quiver R).diagrams k ([s] ++ c ++ [s.swap, s]) ([s] ++ c) := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) ([s] ++ c) (Generator.cap s.swap) []
  have hW : (quiver R).whisker k [] c (dotAt k R [] s [] ^ j) ∈
      (quiver R).diagrams k ([s] ++ c) ([s] ++ c) := by
    simpa using whisker_mem_diagrams [] c hd
  have hA : (quiver R).whisker k [] [s] (arc k R [] s c [] 0) ∈
      (quiver R).diagrams k (c ++ [s]) ([s] ++ c ++ [s.swap, s]) := by
    simpa using whisker_mem_diagrams [] [s] (arc_mem (k := k) (R := R) [] s c [] 0)
  have h₁ : (presentation R P).Congr lam (c ++ [s]) ([s] ++ c ++ [s.swap, s])
      ((quiver R).whisker k [] [s] (arc k R [] s c [] j))
      ((quiver R).whisker k [] [s] (arc k R [] s c [] 0) *
        (quiver R).whisker k [] (c ++ [s.swap, s]) (dotAt k R [] s [] ^ j)) := by
    simpa [dotAt, whisker_slice] using
      (arc_congr_dots R P (lam + R.seqWeight [s]) s c j).whisker [] [s]
  have h₂ : (presentation R P).Congr lam ([s] ++ c ++ [s.swap, s]) ([s] ++ c)
      ((quiver R).whisker k [] (c ++ [s.swap, s]) (dotAt k R [] s [] ^ j) *
        (quiver R).slice k ([s] ++ c) (Generator.cap s.swap) [])
      ((quiver R).slice k ([s] ++ c) (Generator.cap s.swap) [] *
        (quiver R).whisker k [] c (dotAt k R [] s [] ^ j)) := by
    simpa [Generator.source, Generator.target] using
      slide_slice_right (R := R) (P := P) (lam := lam) [] c [] (Generator.cap s.swap) hd
  have h₃ : (presentation R P).Congr lam (c ++ [s]) ([s] ++ c ++ [s.swap, s])
      ((quiver R).whisker k [] [s] (arc k R [] s c [] 0))
      ((quiver R).slice k c (Generator.cup s) [s] *
        (quiver R).whisker k [] [s.swap, s] (chainLeft k R s c)) := by
    simpa [whisker_slice, whisker_whisker] using
      (arc_zero_congr_chainLeft R P s (lam + R.seqWeight [s]) c).whisker [] [s]
  have h₄ : (presentation R P).Congr lam (c ++ [s, s.swap, s]) ([s] ++ c)
      ((quiver R).whisker k [] [s.swap, s] (chainLeft k R s c) *
        (quiver R).slice k ([s] ++ c) (Generator.cap s.swap) [])
      ((quiver R).slice k (c ++ [s]) (Generator.cap s.swap) [] * chainLeft k R s c) := by
    simpa [Generator.source, Generator.target] using
      slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (Generator.cap s.swap)
        (chainLeft_mem (k := k) (R := R) s c)
  have h₅ : (presentation R P).Congr lam (c ++ [s]) (c ++ [s])
      ((quiver R).slice k c (Generator.cup s) [s] *
        (quiver R).slice k (c ++ [s]) (Generator.cap s.swap) []) 1 := by
    simpa using zigzagLeft_whisker (R := R) (P := P) (lam := lam) c [] s
  have hcup : (quiver R).slice k c (Generator.cup s) [s] ∈
      (quiver R).diagrams k (c ++ [s]) (c ++ [s, s.swap, s]) := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) c (Generator.cup s) [s]
  have h₆ : (presentation R P).Congr lam (c ++ [s]) ([s] ++ c)
      ((quiver R).whisker k [] [s] (arc k R [] s c [] 0) *
        (quiver R).slice k ([s] ++ c) (Generator.cap s.swap) []) (chainLeft k R s c) :=
    (h₃.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
      ((Congr.mul_left (S := presentation R P) hcup h₄).trans
        ((Congr.of_eq (mul_assoc _ _ _).symm).trans
        ((h₅.mul_right (chainLeft_mem (k := k) (R := R) s c)).trans (Congr.of_eq (one_mul _))))))
  refine (h₁.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
    ((Congr.mul_left (S := presentation R P) hA h₂).trans ((Congr.of_eq
        (mul_assoc _ _ _).symm).trans
      ((h₆.mul_right hW).trans (Congr.of_eq ?_)))))
  simp [dotAt, whisker_slice]

end CategorifiedQuantumGroup

end Canon

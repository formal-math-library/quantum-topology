import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.Circles
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.Lowering
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Straighten
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.ShortSpan

/-!
# Unbending arc diagrams

A diagram from `x` to `y` is a diagram from the empty sequence to `y` followed by the reversed
opposite of `x`, bent down on the right by nested caps. Unbending a diagram with an arc on top
gives a diagram through a shorter sequence when both legs of the arc lie on the same side, and
otherwise one strand from `x` to `y` carried across the others, beside a smaller diagram.

## Main results

* `Canon.CategorifiedQuantumGroup.unbend_arc_top_mem`, `unbend_arc_bottom_mem`: arcs with both
  legs on one side.
* `Canon.CategorifiedQuantumGroup.unbend_arc_straddle`: arcs with one leg on each side.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y z : SignedSequence I} {n m : ℕ}
  {a b f g : (quiver R).DiagramAlgebra k}

variable (k R) in
/-- A combination of diagrams from the empty sequence to `y` followed by the reversed opposite
of `x`, bent down on the right to one from `x` to `y`. -/
def unbend (x y : SignedSequence I) :
    (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k :=
  LinearMap.mulRight k ((quiver R).whisker k y [] (nestedCap k R (swapReverse x))) ∘ₗ
    ((quiver R).whisker k [] x).toLinearMap

lemma unbend_apply (x y : SignedSequence I) (g : (quiver R).DiagramAlgebra k) :
    unbend k R x y g =
      (quiver R).whisker k [] x g * (quiver R).whisker k y [] (nestedCap k R (swapReverse x)) :=
  rfl

lemma unbend_mem (hg : g ∈ (quiver R).diagrams k [] (y ++ swapReverse x)) :
    unbend k R x y g ∈ (quiver R).diagrams k x y := by
  rw [unbend_apply]
  refine mul_mem_diagrams (y := y ++ swapReverse x ++ x) ?_ ?_
  · simpa using whisker_mem_diagrams [] x hg
  · simpa using whisker_mem_diagrams y [] (nestedCap_swapReverse_mem (k := k) x)

lemma unbend_mem_crossingLE
    (hg : g ∈ crossingLE R P (lam + R.seqWeight x) m [] (y ++ swapReverse x)) :
    unbend k R x y g ∈ crossingLE R P lam m x y := by
  rw [unbend_apply]
  refine mul_zero_right_mem (y := y ++ swapReverse x ++ x) ?_ ?_
  · simpa using whisker_mem_crossingLE [] x rfl hg
  · simpa using whisker_mem_crossingLE y [] (mu := lam) (by simp)
      (nestedCap_mem_crossingLE (k := k) (R := R) (P := P) (swapReverse x))

/-- Unbending respects the relations. -/
lemma unbend_mem_relations
    (hg : g ∈ (presentation R P).relations (lam + R.seqWeight x) [] (y ++ swapReverse x)) :
    unbend k R x y g ∈ (presentation R P).relations lam x y := by
  rw [unbend_apply]
  refine mul_mem_relations_right (y := y ++ swapReverse x ++ x) ?_ ?_
  · simpa using whisker_mem_relations (S := presentation R P) (lam := lam) [] x rfl hg
  · simpa using whisker_mem_diagrams y [] (nestedCap_swapReverse_mem (k := k) x)

variable (R P) in
/-- Bending a diagram up and down again gives it back. -/
lemma unbend_bend (lam : X) (ha : a ∈ (quiver R).diagrams k x y) :
    (presentation R P).Congr lam x y
      (unbend k R x y (nestedCup k R x * (quiver R).whisker k [] (swapReverse x) a)) a := by
  set x' := swapReverse x with hx'
  have hcup : (quiver R).whisker k [] x (nestedCup k R x) ∈
      (quiver R).diagrams k x (x ++ x' ++ x) := by
    simpa [hx'] using whisker_mem_diagrams [] x (nestedCup_mem (k := k) x)
  have h₁ : (presentation R P).Congr lam (x ++ x' ++ x) y
      ((quiver R).whisker k [] (x' ++ x) a * (quiver R).whisker k y [] (nestedCap k R x'))
      ((quiver R).whisker k x [] (nestedCap k R x') * a) := by
    simpa [hx'] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
      (v := []) ha (nestedCap_swapReverse_mem (k := k) x)
  refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P) hcup h₁).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans (((zigzag lam x).mul_right ha).trans
      (Congr.of_eq (one_mul a)))))
  simp [unbend_apply, hx', whisker_whisker, mul_assoc]

variable (R P) in
/-- A diagram to the empty sequence is a diagram on its right part under nested caps. -/
lemma congr_nestedCap_factor (lam : X) (hf : f ∈ (quiver R).diagrams k (z ++ x) []) :
    (presentation R P).Congr lam (z ++ x) []
      ((quiver R).whisker k z [] ((quiver R).whisker k [] x (nestedCup k R (swapReverse z)) *
          (quiver R).whisker k (swapReverse z) [] f) * nestedCap k R z) f := by
  set z' := swapReverse z with hz'
  have hcup : nestedCup k R z' ∈ (quiver R).diagrams k [] (z' ++ z) := by
    simpa [hz'] using nestedCup_mem (k := k) (R := R) z'
  have hcw : (quiver R).whisker k z x (nestedCup k R z') ∈
      (quiver R).diagrams k (z ++ x) (z ++ z' ++ z ++ x) := by
    simpa using whisker_mem_diagrams z x hcup
  have h₁ : (presentation R P).Congr lam (z ++ z' ++ z ++ x) []
      ((quiver R).whisker k (z ++ z') [] f * nestedCap k R z)
      ((quiver R).whisker k [] (z ++ x) (nestedCap k R z) * f) := by
    simpa [hz'] using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
      (nestedCap_mem (k := k) z) hf).symm
  have h₂ : (presentation R P).Congr lam (z ++ x) (z ++ x)
      ((quiver R).whisker k z x (nestedCup k R z') *
        (quiver R).whisker k [] (z ++ x) (nestedCap k R z)) 1 := by
    simpa [hz', whisker_whisker] using
      (zigzag_reverse (R := R) (P := P) (lam + R.seqWeight x) z').whisker [] x
  refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P) hcw h₁).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((h₂.mul_right hf).trans
      (Congr.of_eq (one_mul f)))))
  simp [whisker_whisker, mul_assoc]

/-- Unbending an arc with both legs at the top gives a diagram through a shorter sequence. -/
lemma unbend_arc_top_mem [P.IsCyclic] {u c e : SignedSequence I} (s : SignedIndex I) (j : ℕ)
    (hy : u ++ [s] ++ c ++ [s.swap] ++ e = y) (hn : (u ++ c ++ e).length < n)
    (hb : b ∈ (quiver R).diagrams k [] (u ++ c ++ e ++ swapReverse x)) :
    unbend k R x y (b * arc k R u s c (e ++ swapReverse x) j) ∈ shortSpan R P lam n x y := by
  subst hy
  set x' := swapReverse x with hx'
  have harc : arc k R u s c e j ∈ (quiver R).diagrams k (u ++ c ++ e)
      (u ++ [s] ++ c ++ [s.swap] ++ e) := arc_mem u s c e j
  have e₁ : arc k R u s c (e ++ x') j = (quiver R).whisker k [] x' (arc k R u s c e j) := by
    simp [arc_eq_whisker u s c e, arc_eq_whisker u s c (e ++ x'), whisker_whisker]
  have hbx : (quiver R).whisker k [] x b ∈
      (quiver R).diagrams k x (u ++ c ++ e ++ x' ++ x) := by
    simpa using whisker_mem_diagrams [] x hb
  have hcap : (quiver R).whisker k (u ++ c ++ e) [] (nestedCap k R x') ∈
      (quiver R).diagrams k (u ++ c ++ e ++ x' ++ x) (u ++ c ++ e) := by
    simpa [hx'] using
      whisker_mem_diagrams (u ++ c ++ e) [] (nestedCap_swapReverse_mem (k := k) x)
  have h₁ : (presentation R P).Congr lam (u ++ c ++ e ++ x' ++ x)
      (u ++ [s] ++ c ++ [s.swap] ++ e)
      ((quiver R).whisker k [] (x' ++ x) (arc k R u s c e j) *
        (quiver R).whisker k (u ++ [s] ++ c ++ [s.swap] ++ e) [] (nestedCap k R x'))
      ((quiver R).whisker k (u ++ c ++ e) [] (nestedCap k R x') * arc k R u s c e j) := by
    simpa [hx'] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
      (v := []) harc (nestedCap_swapReverse_mem (k := k) x)
  refine mem_shortSpan_of_congr (mul_mem_shortSpan hn (mul_mem_diagrams hbx hcap) harc) ?_
  refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P) hbx h₁).trans
    (Congr.of_eq (mul_assoc _ _ _).symm))
  simp only [unbend_apply, ← hx', e₁]
  simp [whisker_whisker, mul_assoc]

/-- Unbending an arc with both legs among the bent strands gives a diagram through a shorter
sequence. -/
lemma unbend_arc_bottom_mem [P.IsCyclic] {u c e : SignedSequence I} (s : SignedIndex I) (j : ℕ)
    (hx : u ++ [s] ++ c ++ [s.swap] ++ e = swapReverse x) (hn : (u ++ c ++ e).length < n)
    (hb : b ∈ (quiver R).diagrams k [] (y ++ (u ++ c ++ e))) :
    unbend k R x y (b * arc k R (y ++ u) s c e j) ∈ shortSpan R P lam n x y := by
  set z := u ++ c ++ e with hz
  set T := (quiver R).whisker k [] x (arc k R u s c e j) * nestedCap k R (swapReverse x) with hT
  have hTm : T ∈ (quiver R).diagrams k (z ++ x) [] := by
    refine mul_mem_diagrams (y := swapReverse x ++ x) ?_ (nestedCap_swapReverse_mem x)
    rw [hz, ← hx]
    simpa using whisker_mem_diagrams [] x (arc_mem (k := k) (R := R) u s c e j)
  set A := (quiver R).whisker k [] x (nestedCup k R (swapReverse z)) *
    (quiver R).whisker k (swapReverse z) [] T with hA
  have hAm : A ∈ (quiver R).diagrams k x (swapReverse z) := by
    refine mul_mem_diagrams (y := swapReverse z ++ z ++ x) ?_ ?_
    · simpa using whisker_mem_diagrams [] x (nestedCup_mem (k := k) (R := R) (swapReverse z))
    · simpa using whisker_mem_diagrams (swapReverse z) [] hTm
  have hcap : (quiver R).whisker k y [] (nestedCap k R z) ∈
      (quiver R).diagrams k (y ++ z ++ swapReverse z) y := by
    simpa using whisker_mem_diagrams y [] (nestedCap_mem (k := k) z)
  have hbx : (quiver R).whisker k [] x b ∈ (quiver R).diagrams k x (y ++ z ++ x) := by
    simpa using whisker_mem_diagrams [] x hb
  have h₁ : (presentation R P).Congr lam x (y ++ z ++ swapReverse z)
      ((quiver R).whisker k [] x b * (quiver R).whisker k (y ++ z) [] A)
      (A * (quiver R).whisker k [] (swapReverse z) b) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := []) hb hAm
  have h₂ : (presentation R P).Congr lam (y ++ z ++ x) y
      ((quiver R).whisker k (y ++ z) [] A * (quiver R).whisker k y [] (nestedCap k R z))
      ((quiver R).whisker k y [] T) := by
    simpa [hA, whisker_whisker] using
      (congr_nestedCap_factor R P (lam + R.seqWeight []) hTm).whisker y []
  refine mem_shortSpan_of_congr (mul_mem_shortSpan (z := swapReverse z)
    (by simpa [swapReverse] using hn) hAm
    (mul_mem_diagrams (by simpa using whisker_mem_diagrams [] (swapReverse z) hb) hcap)) ?_
  refine (Congr.of_eq ?_).trans (((Congr.mul_left (S := presentation R P) hbx h₂).symm).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((h₁.mul_right hcap).trans
      (Congr.of_eq (mul_assoc _ _ _)))))
  simp [unbend_apply, hT, arc_eq_whisker (y ++ u) s c e, arc_eq_whisker u s c e, whisker_whisker,
    mul_assoc]

variable [P.IsCyclic]

variable (R P) in
/-- A crossing slides over two nested caps and becomes a crossing of the other two ends. -/
lemma crossing_nestedCap_congr (lam : X) (s q : SignedIndex I) :
    (presentation R P).Congr lam [s.swap, q, s, q.swap] []
      ((quiver R).whisker k [] [s, q.swap] (crossing k R s.swap q) *
        (quiver R).slice k [q] (cap s.swap) [q.swap] * (quiver R).slice k [] (cap q) [])
      ((quiver R).whisker k [s.swap, q] [] (crossing k R s q.swap) *
        (quiver R).slice k [s.swap] (cap q) [s] * (quiver R).slice k [] (cap s.swap) []) := by
  have h₁ : (presentation R P).Congr lam [s.swap, q, s, q.swap] [q, q.swap]
      ((quiver R).whisker k [] [s, q.swap] (crossing k R s.swap q) *
        (quiver R).slice k [q] (cap s.swap) [q.swap])
      ((quiver R).whisker k [s.swap] [q.swap] (crossing k R q s) *
        (quiver R).slice k [] (cap s.swap) [q, q.swap]) := by
    simpa [whisker_slice, whisker_whisker] using
      (cap_pitchfork R P (lam + R.seqWeight [q.swap]) q s.swap).whisker [] [q.swap]
  have h₂ : (presentation R P).Congr lam [s.swap, q, s, q.swap] [s.swap, s]
      ((quiver R).whisker k [s.swap] [q.swap] (crossing k R q s) *
        (quiver R).slice k [s.swap, s] (cap q) [])
      ((quiver R).whisker k [s.swap, q] [] (crossing k R s q.swap) *
        (quiver R).slice k [s.swap] (cap q) [s]) := by
    simpa [whisker_slice, whisker_whisker] using
      (cap_pitchfork R P (lam + R.seqWeight []) s q).whisker [s.swap] []
  have h₃ : (presentation R P).Congr lam [s.swap, s, q, q.swap] []
      ((quiver R).slice k [] (cap s.swap) [q, q.swap] * (quiver R).slice k [] (cap q) [])
      ((quiver R).slice k [s.swap, s] (cap q) [] * (quiver R).slice k [] (cap s.swap) []) := by
    simpa [Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cap s.swap) (cap q)
  have hq : (quiver R).slice k [] (cap q) [] ∈ (quiver R).diagrams k [q, q.swap] [] :=
    generator_mem_diagrams [] (cap q) []
  have hs : (quiver R).slice k [] (cap s.swap) [] ∈ (quiver R).diagrams k [s.swap, s] [] := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) [] (cap s.swap) []
  have hX : (quiver R).whisker k [s.swap] [q.swap] (crossing k R q s) ∈
      (quiver R).diagrams k [s.swap, q, s, q.swap] [s.swap, s, q, q.swap] := by
    simpa using whisker_mem_diagrams [s.swap] [q.swap] (crossing_mem (k := k) (R := R) q s)
  exact (h₁.mul_right hq).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
    ((Congr.mul_left (S := presentation R P) hX h₃).trans
      ((Congr.of_eq (mul_assoc _ _ _).symm).trans (h₂.mul_right hs))))

variable (R P) in
/-- A chain of crossings slides over nested caps and becomes the chain of the bent strands. -/
lemma chain_nestedCap_congr (s : SignedIndex I) :
    ∀ (lam : X) (c : SignedSequence I),
      (presentation R P).Congr lam ([s.swap] ++ c ++ [s] ++ swapReverse c) []
        ((quiver R).whisker k [] ([s] ++ swapReverse c) (chain k R s.swap c) *
          nestedCap k R (c ++ [s.swap]))
        ((quiver R).whisker k ([s.swap] ++ c) [] (chain k R s (swapReverse c)) *
          nestedCap k R ([s.swap] ++ c))
  | lam, [] => Congr.of_eq (by simp [chain, nestedCap])
  | lam, q :: c => by
    set d := swapReverse c with hd
    set C := (quiver R).whisker k [] (c ++ [s] ++ d ++ [q.swap]) (crossing k R s.swap q) with hC
    set C' := (quiver R).whisker k [] [s, q.swap] (crossing k R s.swap q) with hC'
    set N := (quiver R).whisker k [s.swap, q] [s, q.swap] (nestedCap k R c) with hN
    set H := (quiver R).whisker k ([s.swap, q] ++ c) [q.swap] (chain k R s d) with hH
    have hcr := crossing_mem (k := k) (R := R) s.swap q
    have hch : chain k R s d ∈ (quiver R).diagrams k ([s] ++ d) (d ++ [s]) := chain_mem s d
    have hnc : nestedCap k R c ∈ (quiver R).diagrams k (c ++ d) [] := nestedCap_mem c
    have hCm : C ∈ (quiver R).diagrams k ([s.swap, q] ++ c ++ [s] ++ d ++ [q.swap])
        ([q, s.swap] ++ c ++ [s] ++ d ++ [q.swap]) := by
      simpa [hC] using whisker_mem_diagrams [] (c ++ [s] ++ d ++ [q.swap]) hcr
    have hHm : H ∈ (quiver R).diagrams k ([s.swap, q] ++ c ++ [s] ++ d ++ [q.swap])
        ([s.swap, q] ++ c ++ d ++ [s, q.swap]) := by
      simpa [hH] using whisker_mem_diagrams ([s.swap, q] ++ c) [q.swap] hch
    have hNm : N ∈ (quiver R).diagrams k ([s.swap, q] ++ c ++ d ++ [s, q.swap])
        [s.swap, q, s, q.swap] := by
      simpa [hN] using whisker_mem_diagrams [s.swap, q] [s, q.swap] hnc
    have hcq : (quiver R).slice k [] (cap q) [] ∈ (quiver R).diagrams k [q, q.swap] [] :=
      generator_mem_diagrams [] (cap q) []
    have hcs : (quiver R).slice k [q] (cap s.swap) [q.swap] ∈
        (quiver R).diagrams k [q, s.swap, s, q.swap] [q, q.swap] := by
      simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [q] (cap s.swap) [q.swap]
    have hih : (presentation R P).Congr lam ([q, s.swap] ++ c ++ [s] ++ d ++ [q.swap]) [q, q.swap]
        ((quiver R).whisker k [q] [q.swap]
          ((quiver R).whisker k [] ([s] ++ d) (chain k R s.swap c) *
            nestedCap k R (c ++ [s.swap])))
        ((quiver R).whisker k ([q, s.swap] ++ c) [q.swap] (chain k R s d) *
          (quiver R).whisker k [q, s.swap] [s, q.swap] (nestedCap k R c) *
          (quiver R).slice k [q] (cap s.swap) [q.swap]) := by
      simpa [hd, nestedCap, whisker_slice, whisker_whisker, mul_assoc] using
        (chain_nestedCap_congr s (lam + R.seqWeight [q.swap]) c).whisker [q] [q.swap]
    have s₁ : (presentation R P).Congr lam ([s.swap, q] ++ c ++ [s] ++ d ++ [q.swap])
        ([q, s.swap] ++ c ++ d ++ [s, q.swap])
        (C * (quiver R).whisker k ([q, s.swap] ++ c) [q.swap] (chain k R s d))
        (H * (quiver R).whisker k [] (c ++ d ++ [s, q.swap]) (crossing k R s.swap q)) := by
      simpa [hC, hH] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := c)
        (v := [q.swap]) hcr hch
    have s₂ : (presentation R P).Congr lam ([s.swap, q] ++ c ++ d ++ [s, q.swap])
        [q, s.swap, s, q.swap]
        ((quiver R).whisker k [] (c ++ d ++ [s, q.swap]) (crossing k R s.swap q) *
          (quiver R).whisker k [q, s.swap] [s, q.swap] (nestedCap k R c))
        (N * C') := by
      simpa [hN, hC'] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
        (v := [s, q.swap]) hcr hnc
    have s₃ : (presentation R P).Congr lam ([s.swap, q] ++ c ++ d ++ [s, q.swap])
        [s.swap, q, q.swap, s]
        (N * (quiver R).whisker k [s.swap, q] [] (crossing k R s q.swap))
        ((quiver R).whisker k ([s.swap, q] ++ c ++ d) [] (crossing k R s q.swap) *
          (quiver R).whisker k [s.swap, q] [q.swap, s] (nestedCap k R c)) := by
      simpa [hN] using slide_strands (R := R) (P := P) (lam := lam) (u := [s.swap, q]) (m := [])
        (v := []) hnc (crossing_mem (k := k) (R := R) s q.swap)
    have hcqs : (quiver R).slice k [s.swap] (cap q) [s] *
        (quiver R).slice k [] (cap s.swap) [] ∈
          (quiver R).diagrams k [s.swap, q, q.swap, s] [] := by
      refine mul_mem_diagrams (y := [s.swap, s]) ?_ ?_
      · simpa [Generator.source, Generator.target] using
          generator_mem_diagrams (R := R) (k := k) [s.swap] (cap q) [s]
      · simpa [Generator.source, Generator.target] using
          generator_mem_diagrams (R := R) (k := k) [] (cap s.swap) []
    have e₁ : (quiver R).whisker k [] ([s] ++ swapReverse (q :: c))
        (chain k R s.swap (q :: c)) * nestedCap k R ((q :: c) ++ [s.swap]) =
        C * ((quiver R).whisker k [q] [q.swap]
          ((quiver R).whisker k [] ([s] ++ d) (chain k R s.swap c) *
            nestedCap k R (c ++ [s.swap])) * (quiver R).slice k [] (cap q) []) := by
      simp [hC, hd, chain, nestedCap, whisker_whisker, mul_assoc]
    have e₂ : (quiver R).whisker k ([s.swap] ++ (q :: c)) []
        (chain k R s (swapReverse (q :: c))) * nestedCap k R ([s.swap] ++ (q :: c)) =
        H * (((quiver R).whisker k ([s.swap, q] ++ c ++ d) [] (crossing k R s q.swap) *
          (quiver R).whisker k [s.swap, q] [q.swap, s] (nestedCap k R c)) *
          ((quiver R).slice k [s.swap] (cap q) [s] *
            (quiver R).slice k [] (cap s.swap) [])) := by
      rw [swapReverse_cons, chain_append]
      simp [hH, hd, chain, nestedCap, whisker_slice, whisker_whisker, mul_assoc]
    rw [show [s.swap] ++ q :: c ++ [s] ++ swapReverse (q :: c) =
      [s.swap, q] ++ c ++ [s] ++ d ++ [q.swap] by simp [hd], e₁, e₂]
    have hQ := mul_mem_diagrams hcs hcq
    have hN' : (quiver R).whisker k [q, s.swap] [s, q.swap] (nestedCap k R c) ∈
        (quiver R).diagrams k ([q, s.swap] ++ c ++ d ++ [s, q.swap]) [q, s.swap, s, q.swap] := by
      simpa using whisker_mem_diagrams [q, s.swap] [s, q.swap] hnc
    have g₀ := Congr.mul_left (S := presentation R P) hCm (hih.mul_right hcq)
    have g₁ := s₁.mul_right (mul_mem_diagrams hN' hQ)
    have g₂ := Congr.mul_left (S := presentation R P) hHm (s₂.mul_right hQ)
    have g₃ := Congr.mul_left (S := presentation R P) hHm
      (Congr.mul_left (S := presentation R P) hNm (crossing_nestedCap_congr R P lam s q))
    have g₄ := Congr.mul_left (S := presentation R P) hHm (s₃.mul_right hcqs)
    simp only [hC', mul_assoc] at g₀ g₁ g₂ g₃ g₄ ⊢
    exact g₀.trans (g₁.trans (g₂.trans (g₃.trans g₄)))

variable (R P) in
/-- The bent chain of an arc is the chain of the unbent strand under nested caps. -/
lemma bentChain_congr (lam : X) (r d : SignedSequence I) (s : SignedIndex I) :
    (presentation R P).Congr lam
      ([s.swap] ++ swapReverse d ++ swapReverse r ++ (r ++ [s] ++ d)) []
      ((quiver R).whisker k [] (r ++ [s] ++ d)
          ((quiver R).whisker k [] (swapReverse r) (chain k R s.swap (swapReverse d))) *
        nestedCap k R (swapReverse d ++ [s.swap] ++ swapReverse r))
      ((quiver R).whisker k ([s.swap] ++ swapReverse d ++ swapReverse r) []
          ((quiver R).whisker k r [] (chain k R s d)) *
        nestedCap k R ([s.swap] ++ swapReverse d ++ swapReverse r)) := by
  obtain ⟨c2, rfl⟩ : ∃ c2 : SignedSequence I, d = swapReverse c2 := ⟨swapReverse d, by simp⟩
  obtain ⟨e, rfl⟩ : ∃ e : SignedSequence I, r = swapReverse e := ⟨swapReverse r, by simp⟩
  simp only [swapReverse_swapReverse]
  have hne : nestedCap k R e ∈ (quiver R).diagrams k (e ++ swapReverse e) [] := nestedCap_mem e
  have s₁ : (presentation R P).Congr lam
      ([s.swap] ++ c2 ++ e ++ (swapReverse e ++ [s] ++ swapReverse c2))
      (c2 ++ [s.swap] ++ [s] ++ swapReverse c2)
      ((quiver R).whisker k [] (e ++ (swapReverse e ++ [s] ++ swapReverse c2))
          (chain k R s.swap c2) *
        (quiver R).whisker k (c2 ++ [s.swap]) ([s] ++ swapReverse c2) (nestedCap k R e))
      ((quiver R).whisker k ([s.swap] ++ c2) ([s] ++ swapReverse c2) (nestedCap k R e) *
        (quiver R).whisker k [] ([s] ++ swapReverse c2) (chain k R s.swap c2)) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
      (v := [s] ++ swapReverse c2) (chain_mem (k := k) (R := R) s.swap c2) hne
  have s₂ : (presentation R P).Congr lam
      ([s.swap] ++ c2 ++ e ++ (swapReverse e ++ [s] ++ swapReverse c2))
      ([s.swap] ++ c2 ++ swapReverse c2 ++ [s])
      ((quiver R).whisker k ([s.swap] ++ c2) ([s] ++ swapReverse c2) (nestedCap k R e) *
        (quiver R).whisker k ([s.swap] ++ c2) [] (chain k R s (swapReverse c2)))
      ((quiver R).whisker k ([s.swap] ++ c2 ++ e ++ swapReverse e) []
          (chain k R s (swapReverse c2)) *
        (quiver R).whisker k ([s.swap] ++ c2) (swapReverse c2 ++ [s]) (nestedCap k R e)) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam)
      (u := [s.swap] ++ c2) (m := []) (v := []) hne
      (chain_mem (k := k) (R := R) s (swapReverse c2))
  have hw : (quiver R).whisker k ([s.swap] ++ c2) ([s] ++ swapReverse c2) (nestedCap k R e) ∈
      (quiver R).diagrams k ([s.swap] ++ c2 ++ e ++ (swapReverse e ++ [s] ++ swapReverse c2))
        ([s.swap] ++ c2 ++ [s] ++ swapReverse c2) := by
    simpa using whisker_mem_diagrams ([s.swap] ++ c2) ([s] ++ swapReverse c2) hne
  have g₁ := s₁.mul_right (by simpa using nestedCap_mem (k := k) (R := R) (c2 ++ [s.swap]) :
    nestedCap k R (c2 ++ [s.swap]) ∈
      (quiver R).diagrams k (c2 ++ [s.swap] ++ [s] ++ swapReverse c2) [])
  have g₂ := Congr.mul_left (S := presentation R P) hw (chain_nestedCap_congr R P s lam c2)
  have g₃ := s₂.mul_right (by simpa using nestedCap_mem (k := k) (R := R) ([s.swap] ++ c2) :
    nestedCap k R ([s.swap] ++ c2) ∈
      (quiver R).diagrams k ([s.swap] ++ c2 ++ swapReverse c2 ++ [s]) [])
  simp only [mul_assoc] at g₁ g₂ g₃
  rw [nestedCap_append (c2 ++ [s.swap]) e, nestedCap_append ([s.swap] ++ c2) e]
  simpa [whisker_whisker] using g₁.trans (g₂.trans g₃)

variable (R P) in
/-- An arc across the bend is a cup at the bend between the strand carried to its top and the
strand carried along the bent part. -/
lemma arc_congr_cup (lam : X) (u c c2 e : SignedSequence I) (s : SignedIndex I) (j : ℕ) :
    (presentation R P).Congr lam (u ++ c ++ c2 ++ e) (u ++ [s] ++ c ++ c2 ++ [s.swap] ++ e)
      (arc k R u s (c ++ c2) e j)
      ((quiver R).slice k (u ++ c) (cup s) (c2 ++ e) *
        (quiver R).whisker k [] ([s.swap] ++ c2 ++ e)
          ((quiver R).whisker k u [] (chainLeft k R s c) * dotAt k R u s c ^ j) *
        (quiver R).whisker k (u ++ [s] ++ c) e (chain k R s.swap c2)) := by
  have hch : (quiver R).whisker k (u ++ [s] ++ c) e (chain k R s.swap c2) ∈
      (quiver R).diagrams k (u ++ [s] ++ c ++ [s.swap] ++ c2 ++ e)
        (u ++ [s] ++ c ++ c2 ++ [s.swap] ++ e) := by
    simpa using whisker_mem_diagrams (u ++ [s] ++ c) e (chain_mem (k := k) (R := R) s.swap c2)
  have ha : (presentation R P).Congr lam (u ++ c ++ c2 ++ e)
      (u ++ [s] ++ c ++ [s.swap] ++ c2 ++ e)
      ((quiver R).whisker k u (c2 ++ e) (arc k R [] s c [] j))
      ((quiver R).whisker k u (c2 ++ e) ((quiver R).slice k c (cup s) [] *
        (quiver R).whisker k [] [s.swap] (chainLeft k R s c) *
          dotAt k R [] s (c ++ [s.swap]) ^ j)) := by
    simpa using ((arc_congr_dots R P (lam + R.seqWeight (c2 ++ e)) s c j).trans
      ((arc_zero_congr_chainLeft R P s _ c).mul_right
        (pow_dotAt_mem_diagrams [] s (c ++ [s.swap]) j))).whisker u (c2 ++ e)
  refine (Congr.of_eq ?_).trans ((ha.mul_right hch).trans (Congr.of_eq ?_))
  · simp [arc, chain_append, dotAt, whisker_slice, whisker_whisker, mul_assoc]
  · simp [dotAt, whisker_slice, whisker_whisker, mul_assoc]

omit [P.IsCyclic] in
variable (R P) in
/-- A cup closed on the right by nested caps is one strand beside nested caps. -/
lemma cup_nestedCap_congr (lam : X) (w c : SignedSequence I) (s : SignedIndex I) :
    (presentation R P).Congr lam (w ++ c ++ swapReverse c ++ [s]) (w ++ [s])
      ((quiver R).slice k w (cup s) (c ++ swapReverse c ++ [s]) *
        (quiver R).whisker k (w ++ [s]) [] (nestedCap k R ([s.swap] ++ c)))
      ((quiver R).whisker k w [s] (nestedCap k R c)) := by
  have hn : nestedCap k R c ∈ (quiver R).diagrams k (c ++ swapReverse c) [] := nestedCap_mem c
  have hs : (presentation R P).Congr lam (w ++ c ++ swapReverse c ++ [s])
      (w ++ [s, s.swap, s])
      ((quiver R).slice k w (cup s) (c ++ swapReverse c ++ [s]) *
        (quiver R).whisker k (w ++ [s, s.swap]) [s] (nestedCap k R c))
      ((quiver R).whisker k w [s] (nestedCap k R c) *
        (quiver R).slice k w (cup s) [s]) := by
    simpa [Generator.source, Generator.target] using
      slide_slice_left (R := R) (P := P) (lam := lam) w [] [s] (cup s) hn
  have hcap : (quiver R).slice k (w ++ [s]) (cap s.swap) [] ∈
      (quiver R).diagrams k (w ++ [s, s.swap, s]) (w ++ [s]) := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) (w ++ [s]) (cap s.swap) []
  have hz : (presentation R P).Congr lam (w ++ [s]) (w ++ [s])
      ((quiver R).slice k w (cup s) [s] * (quiver R).slice k (w ++ [s]) (cap s.swap) []) 1 := by
    simpa [whisker_slice] using
      zigzagLeft_whisker (R := R) (P := P) (lam := lam) w [] s
  refine (Congr.of_eq ?_).trans ((hs.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
    ((Congr.mul_left (S := presentation R P) (by simpa using whisker_mem_diagrams w [s] hn)
      hz).trans
      (Congr.of_eq (mul_one _)))))
  simp [nestedCap, whisker_slice, whisker_whisker, mul_assoc]

variable (R P) in
/-- Unbending an arc with one leg on each side gives one strand carried across the others, beside
the smaller diagram unbent. -/
lemma unbend_arc_straddle (lam : X) (r d u c : SignedSequence I) (s : SignedIndex I) (j : ℕ)
    (hb : b ∈ (quiver R).diagrams k [] (u ++ c ++ swapReverse d ++ swapReverse r)) :
    (presentation R P).Congr lam (r ++ [s] ++ d) (u ++ [s] ++ c)
      (unbend k R (r ++ [s] ++ d) (u ++ [s] ++ c)
        (b * arc k R u s (c ++ swapReverse d) (swapReverse r) j))
      ((quiver R).whisker k r [] (chain k R s d) *
        (quiver R).whisker k [] [s] (unbend k R (r ++ d) (u ++ c) b) *
        ((quiver R).whisker k u [] (chainLeft k R s c) * dotAt k R u s c ^ j)) := by
  have hd : swapReverse (swapReverse d) = d := swapReverse_swapReverse d
  have hx' : swapReverse (r ++ [s] ++ d) = swapReverse d ++ [s.swap] ++ swapReverse r := by simp
  rw [unbend_apply, hx', map_mul]
  have hbar := bentChain_congr R P (lam := lam + R.seqWeight []) r d s (k := k)
  generalize hw : u ++ c ++ [s] = w at *
  generalize hz : [s.swap] ++ swapReverse d ++ swapReverse r = z at *
  generalize hx : r ++ [s] ++ d = x at *
  set x₀ := r ++ d ++ [s] with hx₀
  set A := (quiver R).whisker k r [] (chain k R s d) with hA
  set L := (quiver R).whisker k u [] (chainLeft k R s c) * dotAt k R u s c ^ j with hL
  set T := (quiver R).whisker k [] x
      ((quiver R).whisker k [] (swapReverse r) (chain k R s.swap (swapReverse d))) *
    nestedCap k R (swapReverse d ++ [s.swap] ++ swapReverse r) with hT
  set K := (quiver R).slice k (u ++ c) (cup s) (swapReverse d ++ swapReverse r) with hK
  have hAm : A ∈ (quiver R).diagrams k x x₀ := by
    simpa [hA, ← hx, hx₀] using whisker_mem_diagrams r [] (chain_mem (k := k) (R := R) s d)
  have hLm : L ∈ (quiver R).diagrams k w (u ++ [s] ++ c) := by
    refine mul_mem_diagrams ?_ (pow_dotAt_mem_diagrams u s c j)
    simpa [← hw] using whisker_mem_diagrams u [] (chainLeft_mem (k := k) (R := R) s c)
  have hKm : K ∈ (quiver R).diagrams k (u ++ c ++ swapReverse d ++ swapReverse r) (w ++ z) := by
    simpa [hK, ← hw, ← hz, Generator.source, Generator.target] using
      generator_mem_diagrams (R := R) (k := k) (u ++ c) (cup s) (swapReverse d ++ swapReverse r)
  have hbK : b * K ∈ (quiver R).diagrams k [] (w ++ z) := mul_mem_diagrams hb hKm
  have hbx := whisker_mem_diagrams (Q := quiver R) [] x hb
  have hncap : nestedCap k R (swapReverse d ++ [s.swap] ++ swapReverse r) ∈
      (quiver R).diagrams k (swapReverse d ++ [s.swap] ++ swapReverse r ++ x) [] := by
    simpa [← hx] using
      nestedCap_mem (k := k) (R := R) (swapReverse d ++ [s.swap] ++ swapReverse r)
  have hTm : T ∈ (quiver R).diagrams k (z ++ x) [] := by
    refine mul_mem_diagrams ?_ hncap
    simpa [← hz, ← hx] using whisker_mem_diagrams [] x
      (whisker_mem_diagrams [] (swapReverse r) (chain_mem (k := k) (R := R) s.swap (swapReverse d)))
  have hAz : (quiver R).whisker k w [] (nestedCap k R z) ∈
      (quiver R).diagrams k (w ++ z ++ x₀) w := by
    simpa [← hz, hx₀] using whisker_mem_diagrams w [] (nestedCap_mem (k := k) (R := R) z)
  -- open the arc at the bend
  have hcapy : (quiver R).whisker k (u ++ [s] ++ c) []
        (nestedCap k R (swapReverse d ++ [s.swap] ++ swapReverse r)) ∈
      (quiver R).diagrams k
        (u ++ [s] ++ c ++ swapReverse d ++ [s.swap] ++ swapReverse r ++ x) (u ++ [s] ++ c) := by
    simpa using whisker_mem_diagrams (u ++ [s] ++ c) [] hncap
  have h₁ : (presentation R P).Congr lam x (u ++ [s] ++ c)
      ((quiver R).whisker k [] x b * (quiver R).whisker k [] x
          (arc k R u s (c ++ swapReverse d) (swapReverse r) j) *
        (quiver R).whisker k (u ++ [s] ++ c) []
          (nestedCap k R (swapReverse d ++ [s.swap] ++ swapReverse r)))
      ((quiver R).whisker k [] x (b * K) * ((quiver R).whisker k [] (z ++ x) L *
        (quiver R).whisker k (u ++ [s] ++ c) [] T)) := by
    have h := Congr.mul_left (S := presentation R P) (by simpa using hbx)
      ((by simpa using (arc_congr_cup R P (lam + R.seqWeight x) u c (swapReverse d) (swapReverse r)
        s j).whisker [] x : (presentation R P).Congr lam
          (u ++ c ++ swapReverse d ++ swapReverse r ++ x) _ _ _).mul_right hcapy)
    refine (Congr.of_eq (mul_assoc _ _ _)).trans (h.trans (Congr.of_eq ?_))
    simp [hK, hT, hL, ← hz, whisker_slice, whisker_whisker, mul_assoc]
  -- slide the top past the bend
  have h₂ : (presentation R P).Congr lam (w ++ z ++ x) (u ++ [s] ++ c)
      ((quiver R).whisker k [] (z ++ x) L * (quiver R).whisker k (u ++ [s] ++ c) [] T)
      ((quiver R).whisker k w [] T * L) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := []) hLm hTm
  have h₃ : (presentation R P).Congr lam (w ++ z ++ x) w ((quiver R).whisker k w [] T)
      ((quiver R).whisker k (w ++ z) [] A * (quiver R).whisker k w [] (nestedCap k R z)) := by
    simpa [whisker_whisker] using hbar.whisker w []
  -- move the unbent chain to the bottom
  have h₄ : (presentation R P).Congr lam x (w ++ z ++ x₀)
      ((quiver R).whisker k [] x (b * K) * (quiver R).whisker k (w ++ z) [] A)
      (A * (quiver R).whisker k [] x₀ (b * K)) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := []) hbK hAm
  have h₅ : (presentation R P).Congr lam (u ++ c ++ swapReverse d ++ swapReverse r ++ x₀) w
      ((quiver R).whisker k [] x₀ K * (quiver R).whisker k w [] (nestedCap k R z))
      ((quiver R).whisker k (u ++ c) [s] (nestedCap k R (swapReverse d ++ swapReverse r))) := by
    simpa [hK, hx₀, ← hw, ← hz, whisker_slice] using
      cup_nestedCap_congr R P lam (u ++ c) (swapReverse d ++ swapReverse r) s (k := k)
  have g₂ := Congr.mul_left (S := presentation R P) (by simpa using whisker_mem_diagrams [] x hbK)
    (h₂.trans (h₃.mul_right hLm))
  have g₃ := h₄.mul_right (mul_mem_diagrams hAz hLm)
  have g₄ := Congr.mul_left (S := presentation R P) hAm
    ((Congr.mul_left (S := presentation R P) (by simpa using whisker_mem_diagrams [] x₀ hb)
    h₅).mul_right hLm)
  simp only [map_mul, mul_assoc] at h₁ g₂ g₃ g₄ ⊢
  refine h₁.trans (g₂.trans (g₃.trans (g₄.trans (Congr.of_eq ?_))))
  simp [unbend_apply, hx₀, whisker_whisker, mul_assoc]

end CategorifiedQuantumGroup

end Canon

import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Filtration

/-!
# Congruence modulo fewer crossings

Two combinations of diagrams with `n` crossings are congruent below `n` when their difference is,
modulo the relations, a combination of diagrams with fewer than `n` crossings. For `n = 0` this is
the congruence of the presentation.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y z : SignedSequence I}
  {m n : ℕ} {a b c d : (quiver R).DiagramAlgebra k}

variable (R P) in
/-- The combinations of diagrams from `x` to `y` that are, modulo the relations, combinations of
diagrams with fewer than `n` crossings. -/
def crossingBelow (lam : X) : ℕ → SignedSequence I → SignedSequence I →
    Submodule k ((quiver R).DiagramAlgebra k)
  | 0, x, y => (presentation R P).relations lam x y
  | n + 1, x, y => crossingLE R P lam n x y

lemma relations_le_crossingBelow :
    (presentation R P).relations lam x y ≤ crossingBelow R P lam n x y := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact relations_le_crossingLE

lemma crossingLE_le_crossingBelow (h : m < n) :
    crossingLE R P lam m x y ≤ crossingBelow R P lam n x y := by
  cases n with
  | zero => omega
  | succ n => exact crossingLE_mono (by omega)

lemma crossingBelow_mono (h : m ≤ n) :
    crossingBelow R P lam m x y ≤ crossingBelow R P lam n x y := by
  cases m with
  | zero => exact relations_le_crossingBelow
  | succ m => exact crossingLE_le_crossingBelow (by omega)

lemma mul_mem_crossingBelow_left (ha : a ∈ crossingLE R P lam m x y)
    (hb : b ∈ crossingBelow R P lam n y z) : a * b ∈ crossingBelow R P lam (m + n) x z := by
  cases n with
  | zero =>
    exact relations_le_crossingBelow (mul_mem_relations_left (crossingLE_le_diagrams ha) hb)
  | succ n => exact crossingLE_le_crossingBelow (by omega) (mul_mem_crossingLE ha hb)

lemma mul_mem_crossingBelow_right (ha : a ∈ crossingBelow R P lam m x y)
    (hb : b ∈ crossingLE R P lam n y z) : a * b ∈ crossingBelow R P lam (m + n) x z := by
  cases m with
  | zero =>
    exact relations_le_crossingBelow (mul_mem_relations_right ha (crossingLE_le_diagrams hb))
  | succ m => exact crossingLE_le_crossingBelow (by omega) (mul_mem_crossingLE ha hb)

lemma whisker_mem_crossingBelow (u v : SignedSequence I)
    (ha : a ∈ crossingBelow R P (lam + R.seqWeight v) n x y) :
    (quiver R).whisker k u v a ∈ crossingBelow R P lam n (u ++ x ++ v) (u ++ y ++ v) := by
  cases n with
  | zero => exact whisker_mem_relations u v rfl ha
  | succ n => exact whisker_mem_crossingLE u v rfl ha

variable (R P) in
/-- Congruence modulo the relations and the diagrams with fewer than `n` crossings. -/
def CongrBelow (lam : X) (n : ℕ) (x y : SignedSequence I)
    (a b : (quiver R).DiagramAlgebra k) : Prop :=
  a - b ∈ crossingBelow R P lam n x y

namespace CongrBelow

lemma of_congr (h : (presentation R P).Congr lam x y a b) : CongrBelow R P lam n x y a b :=
  relations_le_crossingBelow h

lemma of_eq (h : a = b) : CongrBelow R P lam n x y a b := of_congr (.of_eq h)

lemma of_sub_mem (h : a - b ∈ crossingLE R P lam m x y) (hm : m < n) :
    CongrBelow R P lam n x y a b :=
  crossingLE_le_crossingBelow hm h

lemma symm (h : CongrBelow R P lam n x y a b) : CongrBelow R P lam n x y b a := by
  simpa [CongrBelow] using neg_mem h

lemma trans (h : CongrBelow R P lam n x y a b) (h' : CongrBelow R P lam n x y b c) :
    CongrBelow R P lam n x y a c := by
  simpa [CongrBelow] using add_mem h h'

lemma mono (h : CongrBelow R P lam m x y a b) (hm : m ≤ n) : CongrBelow R P lam n x y a b :=
  crossingBelow_mono hm h

lemma mul_left (ha : a ∈ crossingLE R P lam m x y) (h : CongrBelow R P lam n y z b c) :
    CongrBelow R P lam (m + n) x z (a * b) (a * c) := by
  show a * b - a * c ∈ _
  rw [← mul_sub]
  exact mul_mem_crossingBelow_left ha h

lemma mul_right (h : CongrBelow R P lam n x y a b) (hc : c ∈ crossingLE R P lam m y z) :
    CongrBelow R P lam (n + m) x z (a * c) (b * c) := by
  show a * c - b * c ∈ _
  rw [← sub_mul]
  exact mul_mem_crossingBelow_right h hc

lemma whisker (u v : SignedSequence I) (h : CongrBelow R P (lam + R.seqWeight v) n x y a b) :
    CongrBelow R P lam n (u ++ x ++ v) (u ++ y ++ v) ((quiver R).whisker k u v a)
      ((quiver R).whisker k u v b) := by
  show _ - _ ∈ _
  rw [← map_sub]
  exact whisker_mem_crossingBelow u v h

/-- Strands added on the left alone do not move the rightmost weight. -/
lemma whiskerLeft (u : SignedSequence I) (h : CongrBelow R P lam n x y a b) :
    CongrBelow R P lam n (u ++ x) (u ++ y) ((quiver R).whisker k u [] a)
      ((quiver R).whisker k u [] b) := by
  have h' : CongrBelow R P (lam + R.seqWeight []) n x y a b := by simpa using h
  simpa using h'.whisker u []

/-- A combination congruent to one with fewer crossings has itself fewer crossings. -/
lemma mem_crossingBelow (h : CongrBelow R P lam n x y a b) (hb : b ∈ crossingBelow R P lam n x y) :
    a ∈ crossingBelow R P lam n x y := by
  simpa using add_mem h hb

end CongrBelow

/-- Strands added on the left alone preserve congruence at the same rightmost weight. -/
lemma congr_whiskerLeft (u : SignedSequence I) (h : (presentation R P).Congr lam x y a b) :
    (presentation R P).Congr lam (u ++ x) (u ++ y) ((quiver R).whisker k u [] a)
      ((quiver R).whisker k u [] b) := by
  have h' : (presentation R P).Congr (lam + R.seqWeight []) x y a b := by simpa using h
  simpa using h'.whisker u []

end CategorifiedQuantumGroup

end Canon

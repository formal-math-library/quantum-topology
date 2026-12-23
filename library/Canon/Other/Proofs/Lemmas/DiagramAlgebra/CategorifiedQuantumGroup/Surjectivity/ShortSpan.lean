import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Filtration

/-!
# Diagrams through shorter sequences

Between two signed sequences, the combinations of diagrams that factor through sequences with
fewer than `n` entries form, with the relations, a subspace `shortSpan` stable under stacking;
adding strands on both sides raises `n` by their number. Calculations with diagrams between
sequences of `n` entries are made modulo this subspace.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y z : SignedSequence I} {n m : ℕ}
  {a b c d : (quiver R).DiagramAlgebra k}

variable (R P) in
/-- The combinations of diagrams from `x` to `y` through sequences with fewer than `n` entries,
with the relations. -/
def shortSpan (lam : X) (n : ℕ) (x y : SignedSequence I) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ z : SignedSequence I, z.length < n ∧
    ∃ a ∈ (quiver R).diagrams k x z, ∃ b ∈ (quiver R).diagrams k z y, e = a * b} ⊔
    (presentation R P).relations lam x y

lemma relations_le_shortSpan :
    (presentation R P).relations lam x y ≤ shortSpan R P lam n x y :=
  le_sup_right

lemma mul_mem_shortSpan (hz : z.length < n) (ha : a ∈ (quiver R).diagrams k x z)
    (hb : b ∈ (quiver R).diagrams k z y) : a * b ∈ shortSpan R P lam n x y :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨z, hz, a, ha, b, hb, rfl⟩)

/-- A submodule holding all composites through short sequences and the relations holds
`shortSpan`. -/
lemma shortSpan_le {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (h : ∀ (z : SignedSequence I) (a b : (quiver R).DiagramAlgebra k), z.length < n →
      a ∈ (quiver R).diagrams k x z → b ∈ (quiver R).diagrams k z y → a * b ∈ M)
    (hr : (presentation R P).relations lam x y ≤ M) : shortSpan R P lam n x y ≤ M := by
  refine sup_le (Submodule.span_le.2 ?_) hr
  rintro _ ⟨z, hz, a, ha, b, hb, rfl⟩
  exact h z a b hz ha hb

lemma shortSpan_mono (h : n ≤ m) : shortSpan R P lam n x y ≤ shortSpan R P lam m x y :=
  shortSpan_le (fun _ _ _ hz ha hb => mul_mem_shortSpan (hz.trans_le h) ha hb)
    relations_le_shortSpan

lemma mem_shortSpan_of_congr (ha : a ∈ shortSpan R P lam n x y)
    (h : (presentation R P).Congr lam x y b a) : b ∈ shortSpan R P lam n x y := by
  simpa using add_mem (relations_le_shortSpan (n := n) h) ha

/-- Stacking a diagram below keeps the bound. -/
lemma shortSpan_mul_left (ha : a ∈ (quiver R).diagrams k x y)
    (hb : b ∈ shortSpan R P lam n y z) : a * b ∈ shortSpan R P lam n x z :=
  shortSpan_le (M := (shortSpan R P lam n x z).comap (LinearMap.mulLeft k a))
    (fun w p q hw hp hq => by
      change a * (p * q) ∈ shortSpan R P lam n x z
      rw [← mul_assoc]
      exact mul_mem_shortSpan hw (mul_mem_diagrams ha hp) hq)
    (fun r hr => relations_le_shortSpan (mul_mem_relations_left ha hr)) hb

/-- Stacking a diagram above keeps the bound. -/
lemma shortSpan_mul_right (ha : a ∈ shortSpan R P lam n x y)
    (hb : b ∈ (quiver R).diagrams k y z) : a * b ∈ shortSpan R P lam n x z :=
  shortSpan_le (M := (shortSpan R P lam n x z).comap (LinearMap.mulRight k b))
    (fun w p q hw hp hq => by
      change p * q * b ∈ shortSpan R P lam n x z
      rw [mul_assoc]
      exact mul_mem_shortSpan hw hp (mul_mem_diagrams hq hb))
    (fun r hr => relations_le_shortSpan (mul_mem_relations_right hr hb)) ha

/-- Added strands raise the bound by their number. -/
lemma whisker_mem_shortSpan (u v : SignedSequence I)
    (ha : a ∈ shortSpan R P (lam + R.seqWeight v) n x y) :
    (quiver R).whisker k u v a ∈
      shortSpan R P lam (u.length + n + v.length) (u ++ x ++ v) (u ++ y ++ v) :=
  shortSpan_le (M := (shortSpan R P lam (u.length + n + v.length) (u ++ x ++ v)
      (u ++ y ++ v)).comap ((quiver R).whisker k u v).toLinearMap)
    (fun w p q hw hp hq => by
      change (quiver R).whisker k u v (p * q) ∈
        shortSpan R P lam (u.length + n + v.length) (u ++ x ++ v) (u ++ y ++ v)
      rw [map_mul]
      exact mul_mem_shortSpan (z := u ++ w ++ v)
        (by simp only [List.length_append]; omega)
        (whisker_mem_diagrams u v hp) (whisker_mem_diagrams u v hq))
    (fun r hr => relations_le_shortSpan (whisker_mem_relations u v rfl hr)) ha

variable (R P) in
/-- Congruence modulo diagrams through sequences with fewer than `n` entries. -/
def CongrShort (lam : X) (n : ℕ) (x y : SignedSequence I)
    (a b : (quiver R).DiagramAlgebra k) : Prop :=
  a - b ∈ shortSpan R P lam n x y

namespace CongrShort

lemma of_congr (h : (presentation R P).Congr lam x y a b) : CongrShort R P lam n x y a b :=
  relations_le_shortSpan h

lemma refl (a : (quiver R).DiagramAlgebra k) : CongrShort R P lam n x y a a :=
  of_congr (Congr.refl (S := presentation R P) a)

lemma of_eq (h : a = b) : CongrShort R P lam n x y a b := h ▸ refl a

lemma symm (h : CongrShort R P lam n x y a b) : CongrShort R P lam n x y b a := by
  simpa [CongrShort] using neg_mem h

lemma trans (h : CongrShort R P lam n x y a b) (h' : CongrShort R P lam n x y b c) :
    CongrShort R P lam n x y a c := by
  simpa [CongrShort] using add_mem h h'

lemma add (h : CongrShort R P lam n x y a b) (h' : CongrShort R P lam n x y c d) :
    CongrShort R P lam n x y (a + c) (b + d) := by
  show a + c - (b + d) ∈ _
  rw [add_sub_add_comm]
  exact add_mem h h'

lemma const_smul (r : k) (h : CongrShort R P lam n x y a b) :
    CongrShort R P lam n x y (r • a) (r • b) := by
  show r • a - r • b ∈ _
  rw [← smul_sub]
  exact Submodule.smul_mem _ r h

lemma mul_left (ha : a ∈ (quiver R).diagrams k x y) (h : CongrShort R P lam n y z b c) :
    CongrShort R P lam n x z (a * b) (a * c) := by
  show a * b - a * c ∈ _
  rw [← mul_sub]
  exact shortSpan_mul_left ha h

lemma mul_right (h : CongrShort R P lam n x y a b) (hc : c ∈ (quiver R).diagrams k y z) :
    CongrShort R P lam n x z (a * c) (b * c) := by
  show a * c - b * c ∈ _
  rw [← sub_mul]
  exact shortSpan_mul_right h hc

lemma whisker (u v : SignedSequence I) (hm : u.length + n + v.length ≤ m)
    (h : CongrShort R P (lam + R.seqWeight v) n x y a b) :
    CongrShort R P lam m (u ++ x ++ v) (u ++ y ++ v) ((quiver R).whisker k u v a)
      ((quiver R).whisker k u v b) := by
  show _ - _ ∈ _
  rw [← map_sub]
  exact shortSpan_mono hm (whisker_mem_shortSpan u v h)

lemma whiskerLeft (u : SignedSequence I) (hm : u.length + n ≤ m)
    (h : CongrShort R P lam n x y a b) :
    CongrShort R P lam m (u ++ x) (u ++ y) ((quiver R).whisker k u [] a)
      ((quiver R).whisker k u [] b) := by
  have h' := CongrShort.whisker (R := R) (P := P) (lam := lam) u [] (n := n) (m := m)
    (x := x) (y := y) (a := a) (b := b) (by simpa using hm) (by simpa using h)
  simpa using h'

end CongrShort

end CategorifiedQuantumGroup

end Canon

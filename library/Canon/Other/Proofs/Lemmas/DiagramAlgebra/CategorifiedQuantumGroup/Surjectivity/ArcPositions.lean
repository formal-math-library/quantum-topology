import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Closure
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Unbend

/-!
# Arcs modulo shorter sequences

An arc on an unbent diagram either gives a diagram through a shorter sequence or joins the two
sides. In particular a diagram without crossings between two different sequences of the same
length passes through a shorter one.

## Main statements

* `Canon.CategorifiedQuantumGroup.unbend_arc_mem`: the cases of an arc.
* `Canon.CategorifiedQuantumGroup.mem_shortSpan_of_crossingLE_zero`.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

/-- Two letters in a concatenation lie both in the first part, both in the second, or one in
each. -/
lemma append_pair_cases {α : Type*} {y z u c e : List α} {s t : α}
    (h : y ++ z = u ++ [s] ++ c ++ [t] ++ e) :
    (∃ e', y = u ++ [s] ++ c ++ [t] ++ e' ∧ e = e' ++ z) ∨
      (∃ u', z = u' ++ [s] ++ c ++ [t] ++ e ∧ u = y ++ u') ∨
      ∃ c₁ c₂, y = u ++ [s] ++ c₁ ∧ z = c₂ ++ [t] ++ e ∧ c = c₁ ++ c₂ := by
  simp only [List.append_assoc, List.singleton_append] at h
  rcases List.append_eq_append_iff.1 h with ⟨d, rfl, hz⟩ | ⟨d, rfl, hd⟩
  · exact .inr (.inl ⟨d, by simpa using hz, rfl⟩)
  · cases d with
    | nil => exact .inr (.inl ⟨[], by simpa using hd.symm, by simp⟩)
    | cons p d =>
      obtain ⟨rfl, hd'⟩ : s = p ∧ c ++ t :: e = d ++ z := by simpa using hd
      rcases List.append_eq_append_iff.1 hd' with ⟨f, rfl, hf⟩ | ⟨f, rfl, rfl⟩
      · cases f with
        | nil => exact .inr (.inr ⟨c, [], by simp, by simpa using hf.symm, by simp⟩)
        | cons p f =>
          obtain ⟨rfl, rfl⟩ : t = p ∧ e = f ++ z := by simpa using hf
          exact .inl ⟨f, by simp, rfl⟩
      · exact .inr (.inr ⟨d, f, by simp, by simp, rfl⟩)

variable [P.IsCyclic] {lam : X} {x y : SignedSequence I} {n : ℕ}
  {a b : (quiver R).DiagramAlgebra k}

/-- An unbent arc diagram lies in a submodule that holds the diagrams through shorter sequences
as soon as it does so when the arc joins the two sides. -/
lemma unbend_arc_mem {u c e : SignedSequence I} {s : SignedIndex I} {j : ℕ}
    {M : Submodule k ((quiver R).DiagramAlgebra k)} (hx : x.length ≤ n) (hy : y.length ≤ n)
    (hM : shortSpan R P lam n x y ≤ M) (hz : u ++ [s] ++ c ++ [s.swap] ++ e = y ++ swapReverse x)
    (hb : b ∈ (quiver R).diagrams k [] (u ++ c ++ e))
    (h : ∀ r d c' : SignedSequence I, x = r ++ [s] ++ d → y = u ++ [s] ++ c' →
      c = c' ++ swapReverse d → e = swapReverse r →
      (quiver R).whisker k r [] (chain k R s d) *
          (quiver R).whisker k [] [s] (unbend k R (r ++ d) (u ++ c') b) *
          ((quiver R).whisker k u [] (chainLeft k R s c') * dotAt k R u s c' ^ j) ∈ M) :
    unbend k R x y (b * arc k R u s c e j) ∈ M := by
  rcases append_pair_cases hz.symm with ⟨e', rfl, rfl⟩ | ⟨u', hu, rfl⟩ | ⟨c₁, c₂, hy', hx', rfl⟩
  · refine hM (unbend_arc_top_mem s j rfl ?_ (by simpa using hb))
    simp only [List.length_append, List.length_cons, List.length_nil] at hy ⊢
    omega
  · refine hM (unbend_arc_bottom_mem s j hu.symm ?_ (by simpa using hb))
    have hl := congrArg List.length hu
    simp [swapReverse] at hl ⊢
    omega
  · obtain ⟨r, rfl⟩ : ∃ r : SignedSequence I, e = swapReverse r := ⟨swapReverse e, by simp⟩
    obtain ⟨d, rfl⟩ : ∃ d : SignedSequence I, c₂ = swapReverse d := ⟨swapReverse c₂, by simp⟩
    obtain rfl : x = r ++ [s] ++ d := by
      simpa using congrArg swapReverse hx'
    subst hy'
    have hcon := unbend_arc_straddle R P lam r d u c₁ s j (by simpa using hb)
    simpa using add_mem (hM (relations_le_shortSpan hcon)) (h r d c₁ rfl rfl rfl rfl)

/-- A diagram without crossings between two different sequences of at most `n` entries passes
through sequences with fewer than `n` entries. -/
theorem mem_shortSpan_of_crossingLE_zero (hx : x.length ≤ n) (hy : y.length ≤ n) (hne : x ≠ y)
    (ha : a ∈ crossingLE R P lam 0 x y) : a ∈ shortSpan R P lam n x y := by
  induction n generalizing x y lam a with
  | zero =>
    exact absurd ((List.length_eq_zero_iff.1 (Nat.le_zero.1 hx)).trans
      (List.length_eq_zero_iff.1 (Nat.le_zero.1 hy)).symm) hne
  | succ n ih =>
    refine mem_shortSpan_of_congr ?_ (unbend_bend R P lam (crossingLE_le_diagrams ha)).symm
    have hg : nestedCup k R x * (quiver R).whisker k [] (swapReverse x) a ∈
        crossingLE R P (lam + R.seqWeight x) 0 [] (y ++ swapReverse x) := by
      refine mul_mem_crossingLE (m := 0) (n := 0) (nestedCup_mem_crossingLE x) ?_
      simpa using whisker_mem_crossingLE (lam := lam + R.seqWeight x) [] (swapReverse x)
        (mu := lam) (by simp) ha
    suffices hle : generated R P (lam + R.seqWeight x) 0 (y ++ swapReverse x) ≤
        (shortSpan R P lam (n + 1) x y).comap (unbend k R x y) from
      hle (crossingLE_le_generated R P (lam + R.seqWeight x) 0 _ hg)
    refine generated_le (fun i g hi hg' => ?_)
      (fun r hr => relations_le_shortSpan (unbend_mem_relations hr))
    generalize hz : y ++ swapReverse x = z at hg'
    cases hg' with
    | nil _ =>
      obtain ⟨rfl, h₂⟩ := List.append_eq_nil_iff.1 hz
      exact absurd (by simpa [swapReverse] using h₂) hne
    | @insert u c e i g s j hg' =>
      obtain rfl : c = [] := List.length_eq_zero_iff.1 (by omega)
      show unbend k R x y (g * arc k R u s [] e j) ∈ shortSpan R P lam (n + 1) x y
      refine unbend_arc_mem hx hy le_rfl hz.symm
        (crossingLE_le_diagrams (hg'.mem_crossingLE (R := R) (P := P) (lam := lam)))
        fun r d c' hx' hy' hc he => ?_
      obtain ⟨rfl, rfl⟩ : c' = [] ∧ d = [] := by simpa [swapReverse] using hc.symm
      subst hx' hy' he
      have hb : unbend k R (r ++ []) (u ++ []) g ∈
          shortSpan R P (lam + R.seqWeight [s]) n r u := by
        simp only [List.append_nil]
        refine ih (by simpa using hx) (by simpa using hy) (fun e => hne (by simp [e]))
          (crossingLE_mono (show i ≤ 0 by simpa using hi) (unbend_mem_crossingLE ?_))
        simpa using hg'.mem_crossingLE (R := R) (P := P)
      have h₁ := whisker_mem_shortSpan [] [s] hb
      refine shortSpan_mul_right (y := u ++ [s]) (shortSpan_mul_left (y := r ++ [s]) ?_ ?_) ?_
      · simpa using whisker_mem_diagrams r [] (chain_mem (k := k) (R := R) s [])
      · simpa using h₁
      · refine mul_mem_diagrams (y := u ++ [s] ++ []) ?_ (pow_dotAt_mem_diagrams u s [] j)
        simpa using whisker_mem_diagrams u [] (chainLeft_mem (k := k) (R := R) s [])

end CategorifiedQuantumGroup

end Canon

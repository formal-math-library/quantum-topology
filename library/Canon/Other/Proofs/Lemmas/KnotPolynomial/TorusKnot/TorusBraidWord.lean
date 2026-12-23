import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.Braid.Closure.Writhe
import Canon.Other.Proofs.Lemmas.Knot.TorusLink.BraidClosure
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# The ascending word of a torus braid

The word `(0 1 ⋯ (n - 1)) ^ q` of positive letters on `n + 1` strands is ascending, has writhe
`n q`, and closes up to a diagram of the torus link of type `(n + 1, q)`.

## Main results

* `Canon.TorusKnotJones.isAscending_torusWord`
* `Canon.TorusKnotJones.represents_torusWord`
-/

noncomputable section

namespace Canon.TorusKnotJones

open BraidGroup BraidWord

/-- The word of positive letters `(0 1 ⋯ (n - 1)) ^ q` on `n + 1` strands. -/
def torusWord (n q : ℕ) : BraidWord (n + 1) :=
  (List.replicate q (List.ofFn fun i : Fin (n + 1 - 1) => (i, true))).flatten

theorem torusWord_succ (n q : ℕ) :
    torusWord n (q + 1) = (List.ofFn fun i : Fin (n + 1 - 1) => (i, true)) ++ torusWord n q := by
  simp [torusWord, List.replicate_succ]

/-- The word of one turn is ascending. -/
theorem isAscending_ofFn (n : ℕ) :
    BraidWord.IsAscending (n := n) (List.ofFn fun i : Fin (n - 1) => (i, true)) := by
  intro a x b h
  have hlen := congrArg List.length h
  simp at hlen
  have hx : (x.1 : ℕ) = a.length := by
    have := congrArg (fun l => l[a.length]?) h
    simp [show a.length < n - 1 by omega] at this
    rw [← this]
  rcases Nat.eq_zero_or_pos a.length with h0 | h0
  · exact Or.inl (hx.trans h0)
  refine Or.inr ⟨_, List.getElem_mem (show a.length - 1 < a.length by omega), ?_⟩
  have := congrArg (fun l => l[a.length - 1]?) h
  simp [show a.length - 1 < n - 1 by omega, show a.length - 1 < a.length by omega,
    List.getElem?_append_left] at this
  rw [← this, hx]
  simp only
  omega

/-- Ascending words make an ascending word when one follows the other. -/
theorem isAscending_append {n : ℕ} {u v : BraidWord n} (hu : u.IsAscending) (hv : v.IsAscending) :
    BraidWord.IsAscending (u ++ v) := by
  intro a x b h
  rcases List.append_eq_append_iff.1 h with ⟨c, rfl, h'⟩ | ⟨c, rfl, h'⟩
  · rcases hv c x b h' with h0 | ⟨y, hy, hxy⟩
    · exact Or.inl h0
    · exact Or.inr ⟨y, List.mem_append_right _ hy, hxy⟩
  · cases c with
    | nil =>
      simp only [List.nil_append] at h'
      rcases hv [] x b (by simpa using h'.symm) with h0 | ⟨y, hy, -⟩
      · exact Or.inl h0
      · simp at hy
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
      exact hu a x c rfl

/-- The word of a torus braid is ascending. -/
theorem isAscending_torusWord (n q : ℕ) : (torusWord n q).IsAscending := by
  induction q with
  | zero => intro a x b h; simp [torusWord] at h
  | succ q ih => rw [torusWord_succ]; exact isAscending_append (isAscending_ofFn (n + 1)) ih

/-- The braid of the word. -/
theorem ofWord_torusWord (n q : ℕ) :
    ofWord (torusWord n q) = (List.ofFn fun i : Fin (n + 1 - 1) => σ i).prod ^ q := by
  induction q with
  | zero => simp [torusWord, ofWord]
  | succ q ih =>
    rw [torusWord_succ, ofWord_append, ih, pow_succ']
    congr 1
    simp [ofWord, List.map_ofFn, Function.comp_def]

/-- The writhe of the closed-up diagram of the word. -/
theorem writhe_torusWord (n q : ℕ) :
    (torusWord n q).closureDiagram.writhe = (n * q : ℕ) := by
  rw [BraidWord.writhe_closureDiagram]
  have h : ∀ w : BraidWord (n + 1), (∀ l ∈ w, l.2 = true) →
      Multiplicative.toAdd (exponentSum (ofWord w)) = (w.length : ℤ) := by
    intro w hw
    induction w with
    | nil => simp [ofWord]
    | cons l v ih =>
      obtain ⟨i, b⟩ := l
      obtain rfl : b = true := hw (i, b) (by simp)
      rw [ofWord_cons, map_mul, toAdd_mul, ih fun l hl => hw l (List.mem_cons_of_mem _ hl),
        List.length_cons, cond_true, exponentSum_σ, toAdd_ofAdd]
      push_cast
      ring
  rw [h _ fun l hl => ?_]
  · simp [torusWord, mul_comm]
  · simp only [torusWord, List.mem_flatten, List.mem_replicate] at hl
    obtain ⟨_, ⟨-, rfl⟩, hl⟩ := hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    rfl

/-- The closed-up diagram of the word represents the torus link. -/
theorem represents_torusWord (n q : ℕ) :
    (torusWord n q).closureDiagram.Represents (Link.torusLink ((n + 1 : ℕ) : ℤ) (q : ℤ)) := by
  obtain ⟨g, hg⟩ := isConj_iff.1 (IsConj.pow q (isConj_parityProd_ascending (n + 1)))
  refine ⟨(torusWord n q).closedLink, (Link.isIsotopic_closedLink_oddEvenWord (n + 1) q).trans
    (isIsotopic_closedLink_conj g⁻¹ ?_), (torusWord n q).isProjectionOf_closedLink⟩
  rw [ofWord_torusWord, ofWord_oddEvenWord, inv_inv]
  exact hg.symm

/-- The closed-up diagram of the word is a knot diagram when `q` is prime to the strands. -/
theorem isKnotDiagram_torusWord {n q : ℕ} (hq : Nat.Coprime q (n + 1)) :
    (torusWord n q).closureDiagram.IsKnotDiagram :=
  (represents_torusWord n q).isKnotDiagram_iff.2 <| by
    show Int.gcd ((n + 1 : ℕ) : ℤ) (q : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact hq.symm

end Canon.TorusKnotJones

end

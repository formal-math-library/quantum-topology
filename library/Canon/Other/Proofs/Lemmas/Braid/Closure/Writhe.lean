import Canon.Other.Proofs.Braid.Closure

/-!
# The writhe of a closed braid

The writhe of the closed-up diagram of a word is the exponent sum of the braid that it spells.
-/

namespace Canon.BraidWord

open BraidGroup

theorem writhe_closureDiagram {n : ℕ} (w : BraidWord n) :
    w.closureDiagram.writhe = Multiplicative.toAdd (exponentSum (ofWord w)) := by
  have h : ∀ v : BraidWord n, (v.map fun l => if l.2 then (1 : ℤ) else -1).sum =
      Multiplicative.toAdd (exponentSum (ofWord v)) := by
    intro v
    induction v with
    | nil => simp
    | cons l v ih => rcases l with ⟨i, b⟩; cases b <;> simp [ih]
  rw [← h w]
  exact (Finset.sum_congr rfl fun c _ => rfl).trans
    (Fin.sum_univ_fun_getElem w fun l => if l.2 then (1 : ℤ) else -1)

end Canon.BraidWord

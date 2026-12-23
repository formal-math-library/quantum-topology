/-
The column of the diagonal of a square in the signed adjacency matrix.
-/
import Canon.Lemmas.Surface.SignedAdjacency.Flip

/-!
# The column of a diagonal

When two different triangles share the side labelled `k`, the signed count at `x` and `k` counts
the sides of the square that follow `k` in their triangle and stand for `x`, less those that
precede it; this holds with folded triangles too.

* `Surface.signedCount_apply_diag`: the column of the diagonal.
-/

namespace Surface

variable {F E : Type*} [DecidableEq E] [Fintype F] [DecidableEq F] {side : F → Fin 3 → E}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The column of a diagonal.**  For the diagonal `k` of the square of two different triangles
and the label `π x` that stands for `x`, the signed count at `x` and `k` is the number of the
sides after `k` labelled `π x` less the number of those before it. -/
theorem signedCount_apply_diag
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r)
    (hf : f₁ ≠ f₂) (h12 : side f₁ k₁ = side f₂ k₂) {x e : E}
    (he : enclosingEdges side x = {e}) :
    signedCount side x (side f₁ k₁) =
      ((if side f₁ (k₁ + 1) = e then 1 else 0) + (if side f₂ (k₂ + 1) = e then 1 else 0)) -
        ((if side f₁ (k₁ + 2) = e then 1 else 0) + (if side f₂ (k₂ + 2) = e then 1 else 0)) := by
  obtain ⟨ha, hb, hc, hd⟩ := square_ne_diag h0 hf h12
  simp only [signedCount, Matrix.of_apply, he, (enclosingEdges_diag h0 hf h12).1,
    Finset.sum_singleton]
  rw [skewAdjacency_eq_outer_add hf k₁ k₂,
    (outerTerm_eq_zero (diag_mem_square h0 hf h12) e).2]
  simp only [triangleTerm, ← h12, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_true]
  ring

end Surface

import Canon.Lemmas.StatementNotions.Supercohomology.TriangleProducts

/-!
# Phases on products of triangles and the twist

The phases of an operation on products of two triangles do not depend on the trivialisation of the
twist: it can be changed at one vertex after another, as the two simplices of dimension four are
faces of one of dimension five whose other faces have no phases.

## Main results

* `StatementNotions.PairOperation.onTriangles_withParity`: the change at one vertex.
-/

namespace StatementNotions.PairOperation

open Supercocycle Supersimplex OverEdges FurtherProofs.EmergentFermions

variable {D : PairOperation}

/-- In a simplex of dimension five in which a vertex is doubled, the other faces have a triangle on
which at most two vertices occur. -/
theorem twoValued_predAbove : ∀ (i : Fin 5) (j : Fin 6), j ≠ i.castSucc → j ≠ i.succ →
    (∃ a b, ∀ k : Fin 3, i.predAbove (![j.succAbove 0, j.succAbove 1, j.succAbove 2] k) = a ∨
      i.predAbove (![j.succAbove 0, j.succAbove 1, j.succAbove 2] k) = b) ∨
    ∃ a b, ∀ k : Fin 3, i.predAbove (![j.succAbove 2, j.succAbove 3, j.succAbove 4] k) = a ∨
      i.predAbove (![j.succAbove 2, j.succAbove 3, j.succAbove 4] k) = b := by
  decide +kernel

/-- If all but two successive terms of an alternating sum are zero and so is the sum, the two terms
agree. -/
theorem eq_of_alternating_sum {A : Type} [AddCommGroup A] {t : Fin 6 → A} (i : Fin 5)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → t j = 0)
    (ht : t 0 - t 1 + t 2 - t 3 + t 4 - t 5 = 0) : t i.castSucc = t i.succ := by
  match i with
  | 0 =>
    rw [h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide),
      h 5 (by decide) (by decide)] at ht
    simpa [sub_eq_zero] using ht
  | 1 =>
    rw [h 0 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide),
      h 5 (by decide) (by decide)] at ht
    simpa [neg_add_eq_zero] using ht
  | 2 =>
    rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 4 (by decide) (by decide),
      h 5 (by decide) (by decide)] at ht
    simpa [sub_eq_zero] using ht
  | 3 =>
    rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
      h 5 (by decide) (by decide)] at ht
    simpa [neg_add_eq_zero] using ht
  | 4 =>
    rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
      h 3 (by decide) (by decide)] at ht
    simpa [sub_eq_zero] using ht

variable (hD : D.IsPointed) (hD' : D.HasPhases)

include hD hD'

/-- The value on a product of triangles does not change with the trivialisation of the twist at one
vertex. -/
theorem onTriangles_withParity {x y : Supersimplex (Fin 5)} (hx : x.IsReduced) (hy : y.IsReduced)
    (h : y.parity = x.parity) (i : Fin 5) {γ : Fin 5 → Fin 5 → ZMod 2}
    (hγ : ∀ j k, j ≠ i → k ≠ i → γ j k = x.parity j k) :
    D.onTriangles (withParity γ x) (withParity γ y) 0 1 2 3 4 = D.onTriangles x y 0 1 2 3 4 := by
  let σ : Fin 6 → Fin 5 := i.predAbove
  let β (j k : Fin 6) : ZMod 2 := if j ≠ i.castSucc ∧ k ≠ i.castSucc then γ (σ j) (σ k) else
    x.parity (σ j) (σ k)
  let X := withParity β (pullback σ x)
  let Y := withParity β (pullback σ y)
  have hX : X.IsReduced := isReduced_withParity (isReduced_pullback hx σ) β
  have hY : Y.IsReduced := isReduced_withParity (isReduced_pullback hy σ) β
  have hXY : Y.parity = X.parity := (parity_withParity _ _).trans (parity_withParity _ _).symm
  let t (j : Fin 6) := D.onTriangles X Y (j.succAbove 0) (j.succAbove 1) (j.succAbove 2)
    (j.succAbove 3) (j.succAbove 4)
  have h0 (j : Fin 6) (hj : j ≠ i.castSucc) (hj' : j ≠ i.succ) : t j = 0 := by
    refine hD.onTriangles_eq_zero hXY ?_
    have h1 {z : Supersimplex (Fin 5)} (hz : z.IsReduced) (v : Fin 3 → Fin 6)
        (hv : ∃ a b, ∀ k, σ (v k) = a ∨ σ (v k) = b) :
        ∃ γ, pullback v (withParity β (pullback σ z)) = zeroWith γ :=
      ⟨_, (congrArg (withParity _) (hz.pullback_eq (v := fun k => σ (v k)) hv)).trans
        (withParity_zeroWith _ _)⟩
    exact (twoValued_predAbove i j hj hj').imp (h1 hx _) (h1 hy _)
  have hσ (z : Supersimplex (Fin 5)) (j : Fin 6) (hj : ∀ k, i.predAbove (j.succAbove k) = k) :
      pullback j.succAbove (withParity β (pullback σ z)) =
        withParity (fun k l => β (j.succAbove k) (j.succAbove l)) z := by
    rw [pullback_withParity]
    exact congrArg (fun φ : Fin 5 → Fin 5 => withParity _ (pullback φ z)) (funext hj)
  have ht (j : Fin 6) {x' y' : Supersimplex (Fin 5)} (hx' : pullback j.succAbove X = x')
      (hy' : pullback j.succAbove Y = y') : t j = D.onTriangles x' y' 0 1 2 3 4 := by
    rw [← hx', ← hy']
    exact (onTriangles_pullback _ X Y 0 1 2 3 4).symm
  have h1 : t i.castSucc = D.onTriangles (withParity γ x) (withParity γ y) 0 1 2 3 4 := by
    have h2 : ∀ i j : Fin 5, i.predAbove (i.castSucc.succAbove j) = j := by decide
    have h3 : (fun k l => β (i.castSucc.succAbove k) (i.castSucc.succAbove l)) = γ :=
      funext fun j => funext fun k => (if_pos ⟨Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩).trans
        (congrArg₂ γ (h2 i j) (h2 i k))
    exact ht _ ((hσ x _ (h2 i)).trans (congrArg (withParity · x) h3))
      ((hσ y _ (h2 i)).trans (congrArg (withParity · y) h3))
  have h2 : t i.succ = D.onTriangles x y 0 1 2 3 4 := by
    have h2 : ∀ i j : Fin 5, i.predAbove (i.succ.succAbove j) = j := by decide
    have h3 : ∀ i j : Fin 5, i.succ.succAbove j ≠ i.castSucc → j ≠ i := by decide
    have h4 : (fun k l => β (i.succ.succAbove k) (i.succ.succAbove l)) = x.parity := by
      funext j k
      refine Eq.trans ?_ (congrArg₂ x.parity (h2 i j) (h2 i k))
      refine ite_eq_right_iff.2 fun hjk => ?_
      rw [show σ (i.succ.succAbove j) = j from h2 i j, show σ (i.succ.succAbove k) = k from h2 i k]
      exact hγ j k (h3 i j hjk.1) (h3 i k hjk.2)
    exact ht _ ((hσ x _ (h2 i)).trans ((congrArg (withParity · x) h4).trans (withParity_parity x)))
      ((hσ y _ (h2 i)).trans ((congrArg (withParity · y) (h4.trans h.symm)).trans
        (withParity_parity y)))
  rw [← h1, ← h2]
  exact eq_of_alternating_sum i h0 (deltaFour_onTriangles hD hD' hX hY hXY 0 1 2 3 4 5)

end StatementNotions.PairOperation

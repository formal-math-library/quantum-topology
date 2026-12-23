import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquarePair

/-!
# Gauges and symmetries of a square

A symmetry carries gauge equivalent values to gauge equivalent values, so to prove a square rigid
it is enough to compare normal forms of the values.

## Main results

* `SmallIndexSubfactors.GradedSquare.Symmetry.gaugeEq_comp`.
* `SmallIndexSubfactors.GradedSquare.Symmetry.gaugeEq_comp_of_normal`: from normal forms.
* `SmallIndexSubfactors.GradedSquare.Symmetry.comp_eq_of_mem`: comparison on a list of the cells.
-/

noncomputable section

namespace SmallIndexSubfactors.GradedSquare.Symmetry

variable {X Y Z U : Type} {S : GradedSquare X Y Z U} (σ : S.Symmetry)

/-- A symmetry carries gauge equivalent values to gauge equivalent values. -/
theorem gaugeEq_comp {W W' : Cells X Y Z U} (h : GaugeEq W W') :
    GaugeEq (σ.comp W) (σ.comp W') := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨fun e => g (match e with
    | .inl (.inl (x, y)) => .inl (.inl (σ.σX x, σ.σY y))
    | .inl (.inr (z, u)) => .inl (.inr (σ.σZ z, σ.σU u))
    | .inr (.inl (x, z)) => .inr (.inl (σ.σX x, σ.σZ z))
    | .inr (.inr (y, u)) => .inr (.inr (σ.σY y, σ.σU u))), rfl⟩

/-- Values with normal forms that the symmetry exchanges are gauge equivalent up to the
symmetry. -/
theorem gaugeEq_comp_of_normal {W W' N N' : Cells X Y Z U} (h : GaugeEq W N) (h' : GaugeEq W' N')
    (hN : σ.comp N = N') : GaugeEq (σ.comp W) W' :=
  (σ.gaugeEq_comp h).trans (hN ▸ h'.symm)

/-- Biunitary values on the cells after a symmetry are equal to others as soon as they agree on a
list holding all cells. -/
theorem comp_eq_of_mem [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] [DecidableEq U] {W W' : Cells X Y Z U}
    (hW : S.toSquare.IsBiunitary W) (hW' : S.toSquare.IsBiunitary W')
    (l : List (X × U × Z × Y)) (hl : ∀ x u z y, S.IsCell x u z y → (x, u, z, y) ∈ l)
    (h : ∀ k ∈ l, σ.comp W k.1 k.2.1 k.2.2.1 k.2.2.2 = W' k.1 k.2.1 k.2.2.1 k.2.2.2) :
    σ.comp W = W' := by
  funext x u z y
  by_cases hc : S.IsCell x u z y
  · exact h _ (hl x u z y hc)
  · rw [hW'.eq_zero x u z y hc]
    refine hW.eq_zero _ _ _ _ ?_
    rwa [Square.IsCell, σ.left_eq, σ.bottom_eq, σ.top_eq, σ.right_eq]

end SmallIndexSubfactors.GradedSquare.Symmetry

end

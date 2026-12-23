import Canon.Lemmas.Grid.GradingCut

/-!
# The Alexander function of a grid diagram and its integral form

The lemmas on grid diagrams use an integer for each set of columns (`Grid.alexanderNum`). For the
columns of a component it is four times the Alexander function of that component.
-/

namespace SharedLemmasB

/-- The integer of the lemmas is four times the Alexander function of the component. -/
theorem alexanderNum_eq_four_mul {n : ℕ} (G : Grid.Diagram n) (x : Equiv.Perm (Fin n))
    (c : G.Component) :
    (Grid.alexanderNum G.O G.X x (G.columns c) : ℚ) = 4 * G.alexander x c := by
  rw [G.alexander_eq_mkRat, Rat.mkRat_eq_div]
  push_cast
  ring

end SharedLemmasB

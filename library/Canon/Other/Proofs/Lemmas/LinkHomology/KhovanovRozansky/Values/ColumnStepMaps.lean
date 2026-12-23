import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.AddingMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.ThirdStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.MorseColumnStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.MoveColumnStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.PlanarStep

/-!
# The maps of steps are maps of their columns

Over a column at whose disc just a step happens, the maps of the step are maps of the column of
the degree of the step. So the classes of the maps of swept steps are stable values.

## Main results

* `LinkCobordism.ColumnCut.columnRule_of_move`, `LinkCobordism.ColumnCut.columnRule_of_unmove`;
* `LinkHomology.KhovanovRozansky.isStableValue_stepClass`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing) {n : ℕ} {φ : GradedMap n X.diagram Y.diagram}

/-- Over the column of a move the maps of the move are maps of the column of degree zero. -/
theorem columnRule_of_move (hn : 0 < n) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
    {m : ReidemeisterMove X.diagram Y.diagram}
    (h : (MovieStep.move m).LiesInColumn T c r a b X.drawing Y.drawing)
    (hφ : IsStepMap n (.move m) φ) : columnRule n K 0 φ := by
  obtain ⟨r₀, hm, -, hmc⟩ := h
  obtain ⟨M, f, hM, hf, hind⟩ := hφ
  have hind' : M.Induces n 0 f φ := by simpa [MovieStep.degree] using hind
  refine K.columnRule_of_isMoveColumn hn hmc hX ?_ hM hf hind'
  cases m with
  | one m => exact K.isMadeBy_move_one hcol hrest hm hmc
  | two m => exact K.isMadeBy_move_two hcol hrest hm hmc
  | three m => exact K.isMadeBy_move_three hcol hrest hm hmc
  | mirrorThree m => exact K.isMadeBy_move_mirrorThree hcol hrest hm hmc

/-- Over the column of a move undone the maps of undoing it are maps of the column of degree
zero. -/
theorem columnRule_of_unmove (hn : 0 < n) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
    {m : ReidemeisterMove Y.diagram X.diagram}
    (h : (MovieStep.unmove m).LiesInColumn T c r a b X.drawing Y.drawing)
    (hφ : IsStepMap n (.unmove m) φ) : columnRule n K 0 φ := by
  obtain ⟨r₀, hm, -, hmc⟩ := h
  obtain ⟨M, f, hM, hf, hind⟩ := hφ
  have hind' : M.Induces n 0 f φ := by simpa [MovieStep.degree] using hind
  have hb : b ∈ Icc a b := right_mem_Icc.2 hcol.lt.le
  have hrest' : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ Y.link.image) := fun t ht z hz =>
    (hrest t ht z hz).trans ⟨fun h => hY.1.subset ((hrest b hb z hz).2 h),
      fun h => (hrest b hb z hz).1 (hY.1.superset h)⟩
  refine K.columnRule_of_isMoveColumn hn hmc hX ?_ hM hf hind'
  cases m with
  | one m => exact isMadeBy_unmove_one K hcol hrest hrest' hm hmc
  | two m => exact isMadeBy_unmove_two K hcol hrest hrest' hm hmc
  | three m => exact isMadeBy_unmove_three K hcol hrest hrest' hm hmc
  | mirrorThree m => exact isMadeBy_unmove_mirrorThree K hcol hrest hrest' hm hmc

end Canon.LinkCobordism.ColumnCut

namespace Canon.LinkHomology.KhovanovRozansky

/-- The class of a map of a swept step is a stable value of the maps of the columns. -/
theorem isStableValue_stepClass {n : ℕ} (hn : 0 < n) ⦃X Y : DrawnDiagram⦄
    (T : LinkCobordism X.link Y.link) ⦃D D' : LinkDiagram⦄ ⦃L L' : Link⦄ ⦃a b : ℝ⦄
    (V : D.Drawing L) (V' : D'.Drawing L') (step : MovieStep D D')
    (χ : (ColumnRule.theory (columnRule n)).obj ⟨L, D, V⟩ ⟶
      (ColumnRule.theory (columnRule n)).obj ⟨L', D', V'⟩)
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hstep : step.IsSweptOut T a b V V') (hχ : stepClass n ⟨L, D, V⟩ ⟨L', D', V'⟩ step χ) :
    (ColumnRule.theory (columnRule n)).IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ χ := by
  refine ColumnRule.isStableValue_stepClass _ (isLawful_columnRule hn)
    (fun L₀ L₁ G D D' L L' c r a b V V' M K φ hcol hX hY _ hout hcross hcirc hφ =>
      columnRule_of_relabel (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hn K hX hY
        (fun p hp hpt => hout p hp ?_) M hcross hcirc hφ)
    ?_ T V V' step χ hab hsub hL hL' hstep hχ
  · rcases hpt with e | e <;> simp [mem_singleton_iff.1 e, hcol.lt.le]
  intro L₀ L₁ T D D' L L' c r a b V V' step K φ hcol hX hY hrest h hφ
  cases step with
  | relabel M => exact h.elim
  | move m =>
    exact LinkCobordism.ColumnCut.columnRule_of_move (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K hn
      hcol hX hrest h hφ
  | unmove m =>
    exact LinkCobordism.ColumnCut.columnRule_of_unmove (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K hn
      hcol hX hY hrest h hφ
  | birth => exact K.columnRule_of_birth hn hcol hX hY hrest h hφ
  | death => exact K.columnRule_of_death hn hcol hX hY hrest h hφ
  | saddle band =>
    obtain ⟨r₀, h⟩ := h
    exact K.columnRule_of_saddle hn hcol hX hY hrest h hφ

end Canon.LinkHomology.KhovanovRozansky

end

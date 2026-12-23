/-
A cup passing a crossing on other strands, and the kink above a cup.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingFamilies
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation

/-!
# Cups and crossings

The library has the local moves of a cap on crossings.  The two moves of a cup that mirror them:

* `TopologicalFour.nonempty_stackComplex_farCup`: a crossing above a cup on other strands passes
  below it;
* `TopologicalFour.nonempty_homotopyEquiv_kink_cup`: the kink above a cup.
-/

open CategoryTheory BarNatan

noncomputable section

namespace TopologicalFour

open TemperleyLiebB (Diagram)
open ShiftedDotted (isSaddleHom_crossingEdge)

variable {R : Type} [CommRing R] {n i j j' : ℕ} {sh : ComplexShape ℤ}

/-- A cup elsewhere leaves two neighbouring strands straight: `j` below it, `j'` above. -/
theorem isStraightAt_cupDiagram (hi : i + 1 < n) (hj' : j' + 1 < n)
    (h : (j' + 1 < i ∧ j = j') ∨ (i + 1 < j' ∧ j + 2 = j')) :
    IsStraightAt (Smoothing.ofDiagram (cupDiagram n i hi)).aroundHole j j' where
  lt_bottom := by omega
  lt_top := hj'
  left := by
    refine congrArg Sum.inl (congrArg (boundaryEquiv (n - 2) n) ?_)
    rw [Equiv.symm_apply_apply]
    have hcap := capDiagram_apply_inl hi (show j' < n by omega)
      (⟨j, by omega⟩ : Fin (n - 2)) (by simp only; omega)
    have hinv := (capDiagram n i hi).2.1 (Sum.inl ⟨j', by omega⟩)
    rw [hcap] at hinv
    change Sum.swap ((capDiagram n i hi).1 (Sum.inr ⟨j, by omega⟩)) = _
    rw [hinv]
    rfl
  right := by
    refine congrArg Sum.inl (congrArg (boundaryEquiv (n - 2) n) ?_)
    rw [Equiv.symm_apply_apply]
    have hcap := capDiagram_apply_inl hi (show j' + 1 < n by omega)
      (⟨j + 1, by omega⟩ : Fin (n - 2)) (by simp only; omega)
    have hinv := (capDiagram n i hi).2.1 (Sum.inl ⟨j' + 1, hj'⟩)
    rw [hcap] at hinv
    change Sum.swap ((capDiagram n i hi).1 (Sum.inr ⟨j + 1, by omega⟩)) = _
    rw [hinv]
    rfl

/-- **A crossing passes a cup on other strands.** -/
theorem nonempty_stackComplex_farCup (hc : StepsByOne sh) (hi : i + 1 < n) (hj' : j' + 1 < n)
    (hj : j + 1 < n - 2) (h : (j' + 1 < i ∧ j = j') ∨ (i + 1 < j' ∧ j + 2 = j')) (o : Bool) (s : ℤ)
    {p q : ℤ} (hpq : sh.Rel p q) (r t : ℤ) (hX : boundedAbove (signedCrossing R j hj o s hpq))
    (hX' : boundedAbove (signedCrossing R j' hj' o s hpq)) :
    Nonempty (stackComplex hc (signedCrossing R j' hj' o s hpq) (oneSummand sh r (cupObj R i hi t))
        hX' (boundedAbove_oneSummand r _) ≅
      stackComplex hc (oneSummand sh r (cupObj R i hi t)) (signedCrossing R j hj o s hpq)
        (boundedAbove_oneSummand r _) hX) := by
  let O := Smoothing.ofDiagram (cupDiagram n i hi)
  have : IsEmpty O.Loop := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨e⟩ := nonempty_stackComplex_slide hc (isStraightAt_cupDiagram hi hj' h)
    O.aroundHole_isDrawable (twoTermOf (holeEdge R o s 0) hpq) (boundedAbove_twoTermOf _ hpq)
    (oneSummand sh r (ShiftedDotted.of R (Smoothing.circles 0) t)) (boundedAbove_oneSummand r _)
  obtain ⟨ej⟩ := nonempty_mapped_holeEdge_iso (R := R) hc j hj o s hpq
  obtain ⟨ej'⟩ := nonempty_mapped_holeEdge_iso (R := R) hc j' hj' o s hpq
  let eC := mapOneSummandIso (sh := sh) (oneHoleOp O.aroundHole O.aroundHole_isDrawable) r
      (ShiftedDotted.of R (Smoothing.circles 0) t) ≪≫
    oneSummandMapIso r (intoHoleEmptyIso (R := R) O t)
  exact ⟨(stackComplexMapIso hc _ _ hX' (boundedAbove_oneSummand r _) ej' eC).symm ≪≫ e ≪≫
    stackComplexMapIso hc _ _ (boundedAbove_oneSummand r _) hX eC ej⟩

/-- **The kink above a cup.** -/
theorem nonempty_homotopyEquiv_kink_cup (hc : StepsByOne sh) (o : Bool) (s : ℤ) {p q : ℤ}
    (hpq : sh.Rel p q) (h : i + 1 < n) (hX : boundedAbove (signedCrossing R i h o s hpq))
    {d v : ℤ} (hd : (bif o then p else q) = d) (hv : (bif o then s - 1 else s + 2) = v) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (signedCrossing R i h o s hpq) (oneSummand sh 0 (cupObj R i h 0)) hX
        (boundedAbove_oneSummand 0 _))
      (oneSummand sh d (cupObj R i h v))) := by
  subst hd hv
  obtain ⟨e⟩ := nonempty_stackComplex_oneSummand_bot (c := n) hc (cupObj R i h 0)
    (signedCrossing R i h o s hpq) hX (boundedAbove_oneSummand 0 _)
  refine Nonempty.map (fun E => ((HomotopyEquiv.ofIso e).trans E).trans
    (HomotopyEquiv.ofIso (singleIsoOneSummand _ _))) ?_
  have hd := fun b l => stackObj_of_diagrams (P := cupDiagram n i h) (l := l)
    (crossingObj_diagram (R := R) h o b (bif b then s + 1 else s)) (cupObj_diagram (R := R) h 0)
  have eG := mapTwoTermIso (stackBot n (cupObj R i h 0)) (crossingEdge R i h o s) hpq
    (hc.ne_of_rel hpq)
  cases o
  · have hX := hd false 0 ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have hZ := hd true 1 (cupDiagram_comp_cupCap h)
    obtain ⟨W, hW⟩ := exists_twoSummands_inl
      ((stackBot n (cupObj R i h 0)).map (crossingEdge R i h false s))
      ((isSaddleHom_crossingEdge i h false s).stackLeft (cupObj R i h 0) (cupObj_diagram h 0).2
        (Or.inl hX.2))
      _ hX hZ (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj,
        ShiftedDotted.shift_of])
    obtain ⟨E⟩ := nonempty_homotopyEquiv_twoTerm_inl hc _ hpq W hW
    exact nonempty_homotopyEquiv_single_of_diagram eG E hX (cupObj_diagram h _)
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj,
        ShiftedDotted.shift_of]; ring)
  · have hX := hd true 0 ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have hZ := hd false 1 (cupDiagram_comp_cupCap h)
    obtain ⟨W, hW⟩ := exists_twoSummands_snd
      ((stackBot n (cupObj R i h 0)).map (crossingEdge R i h true s))
      ((isSaddleHom_crossingEdge i h true s).stackLeft (cupObj R i h 0) (cupObj_diagram h 0).2
        (Or.inr hX.2))
      _ hX hZ (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj,
        ShiftedDotted.shift_of])
    obtain ⟨E⟩ := nonempty_homotopyEquiv_twoTerm_snd hc _ hpq W hW
    exact nonempty_homotopyEquiv_single_of_diagram eG E hX (cupObj_diagram h _)
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj,
        ShiftedDotted.shift_of])

end TopologicalFour

end

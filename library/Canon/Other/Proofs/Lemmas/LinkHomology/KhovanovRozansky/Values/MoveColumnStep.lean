import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveTangles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MoveStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Strips
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.EquivalenceGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MadeByEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.ColumnMaps

/-!
# The maps of moves as maps of their columns

Where the replacement of a column that matches the passing arcs is made by a move, an equivalence
for the move gives one of that replacement, which is one of the column's replacement as well. Over
an isotopy window the piece at the first time has a generator to itself, which the equivalence
carries to the piece at the last time, so it is not null.

## Main results

* `LinkCobordism.ColumnCut.columnRule_of_isHomotopyEquivalence`;
* `LinkCobordism.ColumnCut.columnRule_of_isMoveColumn`;
* `LinkCobordism.ColumnCut.exists_isHomotopyEquivalence_of_passingReplacement`;
* `LinkCobordism.ColumnCut.hasGenerator_tangle_self`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology.KhovanovRozansky.MarkingMatching

variable {D D' : LinkDiagram} {μ : LinkMarking D} {μ' : LinkMarking D'} {n : ℕ} {p : ZMod 2}

/-- An equivalence stays one where less is matched, and it induces the same maps there. -/
lemma isHomotopyEquivalence_of_le {M N : MarkingMatching μ μ'} (hle : M ≤ N)
    (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k)
    {f : μ.Chain →ₗ[ℚ] μ'.Chain} (hf : (N.toReplacement h h').IsHomotopyEquivalence n p f)
    {φ : GradedMap n D D'} (hφ : (N.toReplacement h h').Induces n 0 f φ) :
    (M.toReplacement h h').IsHomotopyEquivalence n p f ∧
      (M.toReplacement h h').Induces n 0 f φ :=
  ⟨DiagramMatching.IsHomotopyEquivalence.restrict (L := N.toReplacement h h') hf
    (hσ := hle.1) (hslot := (M.toReplacement h h').slot_eq)
    (harc := (M.toReplacement h h').arc_eq) hle.2.1 hle.2.2, hφ⟩

end LinkHomology.KhovanovRozansky.MarkingMatching

namespace LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing) {n : ℕ}

/-- At the first time of an isotopy window the piece over the disc has a generator to itself. -/
theorem hasGenerator_tangle_self (hn : 0 < n) (hwin : T.IsIsotopyWindow c r a b)
    (hX : T.IsSliceAt a X.link) :
    HasGenerator n (K.tangle K.discHole) (K.tangle K.discHole) 0 := by
  obtain ⟨D₀, D, Bs, -, hcr, hfree, hBs, hchain, hmove⟩ :=
    K.exists_crossingless_presentation hwin hX
  have : IsEmpty (Fin D₀.numCrossings) := hcr ▸ Fin.isEmpty'
  have h₀ : HasGenerator n D₀ D₀ 0 := by
    simpa [hfree] using hasGenerator_of_partner_eq (n := n) hn (D := D₀) (D' := D₀) rfl rfl
  exact (h₀.stripChain hn hBs hchain hchain).moveEquiv hn (hmove.symm _ _) (hmove.symm _ _)

/-- An equivalence of a replacement made by a step that makes the column's replacement with the
passing arcs matched gives one of the column's replacement that induces the same map. -/
theorem exists_isHomotopyEquivalence_of_passingReplacement {p : ZMod 2}
    (hp : resolutionParity X.diagram + p = resolutionParity Y.diagram)
    {step : MovieStep X.diagram Y.diagram} (hK : K.passingReplacement.IsMadeBy step)
    {M : DiagramMatching X.diagram Y.diagram} (hM : M.IsMadeBy step)
    {f : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hf : M.IsHomotopyEquivalence n p f)
    {φ : GradedMap n X.diagram Y.diagram} (hφ : M.Induces n 0 f φ) :
    ∃ g, K.replacement.IsHomotopyEquivalence n p g ∧ K.replacement.Induces n 0 g φ := by
  obtain ⟨g, hg, hgφ⟩ :=
    DiagramMatching.exists_isHomotopyEquivalence_of_isMadeBy hK hM hf hp hφ
  obtain ⟨hg', hgφ'⟩ := MarkingMatching.isHomotopyEquivalence_of_le
    (K.matchingWith_mono (Marking.minimal _) (Marking.minimal _) (fun _ => Nat.one_pos)
      (fun _ => Nat.one_pos) (MarkingMatching.bot_le (MarkingMatching.sameArcs _ _))) _ _ hg hgφ
  exact ⟨g, hg', hgφ'⟩

/-- An equivalence of a replacement made by a step that makes the column's replacement with the
passing arcs matched gives a map of the column of degree zero, if the first piece over the disc
has a generator to itself and the links have as many components. -/
theorem columnRule_of_isHomotopyEquivalence (hn : 0 < n)
    (hk : X.link.numComponents = Y.link.numComponents)
    (hG : HasGenerator n (K.tangle K.discHole) (K.tangle K.discHole) 0)
    {step : MovieStep X.diagram Y.diagram} (hK : K.passingReplacement.IsMadeBy step)
    {M : DiagramMatching X.diagram Y.diagram} (hM : M.IsMadeBy step)
    {f : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    (hf : M.IsHomotopyEquivalence n (resolutionParity Y.diagram - resolutionParity X.diagram) f)
    {φ : GradedMap n X.diagram Y.diagram} (hφ : M.Induces n 0 f φ) : columnRule n K 0 φ := by
  obtain ⟨g, hr, hgφ'⟩ :=
    K.exists_isHomotopyEquivalence_of_passingReplacement (add_sub_cancel _ _) hK hM hf hφ
  have hp : resolutionParity Y.diagram - resolutionParity X.diagram =
      ((K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings : ZMod 2) := by
    rw [K.resolutionParity_sub_eq, X.drawing.isProjectionOf.numComponents_eq,
      Y.drawing.isProjectionOf.numComponents_eq, hk, Nat.cast_add, CharTwo.add_self_eq_zero,
      zero_add]
  have hr' := hr
  rw [hp] at hr'
  have hG' : HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) 0 :=
    K.innerTangle.hasGenerator_of_isHomotopyEquivalence hn (K.isInward_tangle_eq _) hr' hG
  unfold columnRule
  rw [mul_zero]
  exact ⟨hG', g, hr.1, K.innerTangle.not_isNullHomotopic_of_isHomotopyEquivalence hG' hr, hgφ'⟩

/-- Over the column of a move whose replacement with passing arcs matched is made by a step, the
maps induced by equivalences made by the step are maps of the column of degree zero. -/
theorem columnRule_of_isMoveColumn (hn : 0 < n) {r₀ : ℝ}
    (h : T.IsMoveColumn c r₀ r a b X.drawing Y.drawing) (hX : T.IsSliceAt a X.link)
    {step : MovieStep X.diagram Y.diagram} (hK : K.passingReplacement.IsMadeBy step)
    {M : DiagramMatching X.diagram Y.diagram} (hM : M.IsMadeBy step)
    {f : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    (hf : M.IsHomotopyEquivalence n (resolutionParity Y.diagram - resolutionParity X.diagram) f)
    {φ : GradedMap n X.diagram Y.diagram} (hφ : M.Induces n 0 f φ) : columnRule n K 0 φ := by
  obtain ⟨γ, -⟩ := h.exists_sweep
  exact K.columnRule_of_isHomotopyEquivalence hn
    (by simpa using Fintype.card_congr γ.final) (K.hasGenerator_tangle_self hn h.window hX) hK hM
    hf hφ

end LinkCobordism.ColumnCut

end Canon

end

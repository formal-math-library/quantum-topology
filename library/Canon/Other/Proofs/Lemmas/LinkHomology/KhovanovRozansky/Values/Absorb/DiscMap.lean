import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.DiscValue
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RegularColumnMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Renumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.ColumnMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Ends

/-!
# Values of columns inside an elementary column

Where the columns inside the disc of an elementary column have, between sections, classes of maps
of the kind of their times, so does every value by such columns. Over the whole time a map of
that kind is a map of the column, and as the pieces over the disc have a generator the value is
the class of the column.

## Main results

* `LinkCobordism.ColumnCut.hasGenerator_of_isotopyWindow`;
* `LinkCobordism.ColumnCut.exists_isInducedByKindMap_of_inner`;
* `LinkCobordism.ColumnCut.eq_upToFactor_of_inner`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ} {n : ℕ}
  {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- The pieces over the disc of an isotopy window of a fine surface have a generator of
characteristic zero. -/
theorem hasGenerator_of_isotopyWindow (hn : 0 < n) (hT : T.IsFine) (hcol : T.IsColumn c r a b)
    (hw : T.IsIsotopyWindow c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) :
    HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) 0 := by
  have hfill := K.isFilling K.discHole
  rw [K.region_hole_disc] at hfill
  have hG := hw.hasGenerator (n := n) hn hX hcol.generic_start
    (⟨_, _, _, _, K.isPlanar _, hfill⟩ : X.link.HoleFilling (.disc c r) (K.hole K.discHole))
  exact hG.moveEquiv hn (.refl _) (K.moveEquiv_of_regular hT hcol hX hY fun p hp hpt hpc =>
    hw.regular p (hcol.mem_columnPiece hpc hpt) hpc)

/-- Values of columns inside the disc of a column with at most one critical point, each with
classes of the kind of its time, are classes of the kind of the whole time. -/
theorem exists_isInducedByKindMap_of_inner (hn : 0 < n) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    (allowed : ∀ {c' : ℝ × ℝ} {r' s t : ℝ}, P c' r' s t → 0 < r' → a ≤ s → t ≤ b →
      roundDisc c' r' ⊆ openRoundDisc c r ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r')
    (step : ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), P c' r' s t →
      T.IsElementaryColumn c' r' s t d' → roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
        IsInducedByKindMap n d S S' φ)
    {g : UpToFactor.of n X.diagram ⟶ UpToFactor.of n Y.diagram}
    (hg : (ColumnRule.theory (columnRule n)).HasValueWithin T P a X b Y g) :
    ∃ φ, IsInducedByKindMap n d (K.start hcol hX) (K.finish hcol hY) φ ∧ g = φ.upToFactor :=
  K.discInduction (Θ := ColumnRule.theory (columnRule n))
    (isLawful_columnRule hn) hcol hX hY
    (fun S S' f => ∃ ψ, IsInducedByKindMap n d S S' ψ ∧ f = ψ.upToFactor)
    (fun S S' S'' f f' hst htu ⟨ψ, hψ, hf⟩ ⟨χ, hχ, hf'⟩ => ⟨_, hψ.comp hone hst htu hχ,
      by rw [hf, hf', GradedMap.upToFactor_comp]⟩)
    (fun S S' _ hM _ ⟨ψ, hψ, hf⟩ => ⟨ψ, S.isInducedByKindMap_redraw S' hM hψ, hf⟩)
    (fun S S' hcol' hgen K' hout _ ⟨ψ, hψ, hf⟩ => ⟨ψ, S.isInducedByKindMap_of_missed S'
      hcol hX hgen hcol' K' (fun p hp hpt => hout p hp (by
        rcases hpt with e | e <;> simp [show p.2 = _ from e, hcol'.lt.le])) hψ, hf⟩)
    (fun S S' hP hel' hin K' _ ⟨ψ, hψ, hf⟩ => ⟨ψ, step S S' hP hel' hin K' hψ, hf⟩)
    allowed hg

/-- Values of columns inside the disc, each with classes of the kind of its time, are the class
of the column. -/
theorem eq_upToFactor_of_inner (hn : 0 < n) (hT : T.IsFine) (hel : T.IsElementaryColumn c r a b d)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    (allowed : ∀ {c' : ℝ × ℝ} {r' s t : ℝ}, P c' r' s t → 0 < r' → a ≤ s → t ≤ b →
      roundDisc c' r' ⊆ openRoundDisc c r ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r')
    (step : ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), P c' r' s t →
      T.IsElementaryColumn c' r' s t d' → roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
        IsInducedByKindMap n d S S' φ)
    {φ : GradedMap n X.diagram Y.diagram} (hφ : columnRule n K d φ)
    {g : UpToFactor.of n X.diagram ⟶ UpToFactor.of n Y.diagram}
    (hg : (ColumnRule.theory (columnRule n)).HasValueWithin T P a X b Y g) :
    g = φ.upToFactor := by
  have hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q := fun p hp q hq hpc hqc =>
    hel.critical_unique hpc hp.2.2 hqc hq.2.2
  obtain ⟨ψ, hψ, rfl⟩ :=
    K.exists_isInducedByKindMap_of_inner hn hel.toIsColumn hX hY hone allowed step hg
  obtain ⟨e, f, he, hf, -, hfi⟩ := hψ
  have hchain := hf.isChainMap he
  obtain rfl : e = d := by
    rcases he with ⟨hreg, rfl⟩ | ⟨-, rfl⟩
    · exact (hel.degree_eq_zero fun p hp hpt hpc =>
        hreg p (hel.toIsColumn.mem_columnPiece hpc hpt) hpc).symm
    · rfl
  have hnull : ¬ K.replacement.IsNullHomotopic n
      (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - n) * e) f := by
    rcases he with ⟨hreg, rfl⟩ | ⟨hcrit, -⟩
    · rw [mul_zero]
      exact K.innerTangle.not_isNullHomotopic_of_isHomotopyEquivalence hφ.1 (hf.1 hreg)
    · exact (hf.2 hcrit).2
  obtain ⟨q, hq, rfl⟩ := K.exists_eq_smul_of_columnRule
    (K.resolutionParity_sub_of_isElementaryColumn hT hel hX hY) hφ ⟨hφ.1, f, hchain, hnull, hfi⟩
  exact (GradedMap.upToFactor_eq_iff.2 ⟨q, hq, rfl⟩).symm

end Canon.LinkCobordism.ColumnCut

end

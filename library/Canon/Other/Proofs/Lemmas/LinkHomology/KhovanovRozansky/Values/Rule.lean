import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.EventlessSection
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MissedDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.TotalRenaming
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Theory

/-!
# The maps of the columns

A pair of cuts of a column gives a replacement, with inside what is over the disc. The maps of the
pair in degree `d` are those induced by the morphisms relative to the outside that are not
null-homotopic, of the parity by which the resolutions change and of degree `(1 - n) d`. There
are such maps only where the pieces over the disc have a generator of characteristic `d`, so that
they differ by factors.

## Main definitions

* `LinkHomology.KhovanovRozansky.columnRule`.

## Main results

* `LinkHomology.KhovanovRozansky.isLawful_columnRule`: the theory of these maps is lawful.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory LinkCobordism

/-- The maps of a pair of cuts of a column in degree `d`. -/
def columnRule (n : ℕ) : ColumnRule n := fun {_ _ _ _ _ _ _ X Y} K d φ =>
  HasGenerator n (K.tangle (Fin.castAdd K.numOutside 0))
      (K.tangle' (Fin.castAdd K.numOutside 0)) d ∧
  ∃ f, K.replacement.IsChainMap n (resolutionParity Y.diagram - resolutionParity X.diagram)
      ((1 - n) * d) f ∧
    ¬ K.replacement.IsNullHomotopic n (resolutionParity Y.diagram - resolutionParity X.diagram)
      ((1 - n) * d) f ∧
    K.replacement.Induces n ((1 - n) * d) f φ

variable {n : ℕ}

/-- The maps of a pair of cuts do not see the motion beyond what it does to the cuts. -/
theorem columnRule_withMotion {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁}
    {S : LinkCobordism K₀ K₁} {centre : ℝ × ℝ} {radius a b : ℝ} {X Y : DrawnDiagram}
    {K : T.ColumnCut centre radius a b X.drawing Y.drawing} {d : ℤ} {φ : _}
    (N : S.ColumnMotion centre radius (0, 0) K.largeRadius a b)
    (hplane : ∀ x, N.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
    (hspace : ∀ i j, N.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
    (hcircle : ∀ j, N.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j)
    (h : columnRule n K d φ) : columnRule n (K.withMotion N hplane hspace hcircle) d φ :=
  h

/-- The pieces over a disc that the surface misses at both times are empty, so they have a
generator of characteristic zero. -/
theorem hasGenerator_of_missed {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ}
    {radius a b : ℝ} {X Y : DrawnDiagram} (hn : 0 < n)
    (K : T.ColumnCut centre radius a b X.drawing Y.drawing) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({a, b} : Set ℝ) → shadowPoint p ∉ roundDisc centre radius) :
    HasGenerator n (K.tangle (Fin.castAdd K.numOutside 0))
      (K.tangle' (Fin.castAdd K.numOutside 0)) 0 := by
  have hfill := K.isFilling (Fin.castAdd K.numOutside 0)
  have hfill' := K.isFilling' (Fin.castAdd K.numOutside 0)
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left,
      PictureHole.map] at hfill hfill'
  obtain ⟨_, hf⟩ := isEmpty_crossings_of_missed hX
    (fun p hp hpt => hout p hp (Or.inl hpt)) hfill
  obtain ⟨_, hf'⟩ := isEmpty_crossings_of_missed hY
    (fun p hp hpt => hout p hp (Or.inr hpt)) hfill'
  have : IsEmpty (Fin (K.numEnds (Fin.castAdd K.numOutside 0))) := ⟨fun j => by
    have he := hfill.isPiece.isRimList
    obtain ⟨i, s, hs, -⟩ := he.1 j
    refine hout _ (hX.1.ge (mem_iUnion.2 ⟨i, s, rfl⟩) :
      ((X.link.curve i s, a) : SpaceTime) ∈ _) (Or.inl rfl) ?_
    show _ ≤ radius ^ 2
    rw [hs]
    exact (he.sq_add_sq j).le⟩
  have key := hasGenerator_of_partner_eq (n := n) hn
    (K.isInward_tangle_eq (Fin.castAdd K.numOutside 0)) (funext fun z => isEmptyElim z)
  simpa [hf, hf'] using key

/-- Over a missed disc without events the renaming gives a map of degree zero. -/
theorem exists_columnRule_of_missed (hn : 0 < n) {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
    {centre : ℝ × ℝ} {radius a b : ℝ} {X Y : DrawnDiagram} (hcol : T.IsColumn centre radius a b)
    (ha : T.IsSliceAt a X.link) (hb : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc centre radius)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    (K : T.ColumnCut centre radius a b X.drawing Y.drawing) : ∃ φ, columnRule n K 0 φ := by
  obtain ⟨M, -, -⟩ := K.motion.exists_relabelling hgen hcol ha hb K.isPiece.proper.radius_pos
    (fun p hp hpt => K.shadow_mem ha hcol.lt.le hp hpt) X.drawing Y.drawing
  have hp := resolutionParity_relabel M
  have hT := K.isTotal_replacement_of_missed ha hb fun p hp hpt => hout p hp (by
    rcases hpt with e | e <;> simp [mem_singleton_iff.1 e, hcol.lt.le])
  obtain ⟨φ, hφ⟩ := (hT.isChainMap_renameChains n).exists_induces
    (by rw [hp, add_zero] : resolutionParity X.diagram + 0 = resolutionParity Y.diagram)
  refine ⟨φ, hasGenerator_of_missed hn K ha hb (fun p hp hpt => hout p hp (by
    rcases hpt with e | e <;> simp [mem_singleton_iff.1 e, hcol.lt.le])),
    (LinkMarking.renameChains hT.relabelling).toLinearMap, ?_⟩
  rw [hp, sub_self, mul_zero]
  exact ⟨hT.isChainMap_renameChains n, hT.not_isNullHomotopic_renameChains n, hφ⟩

/-- The theory of the maps of columns is lawful. -/
theorem isLawful_columnRule (hn : 0 < n) : (ColumnRule.theory (columnRule n)).IsLawful :=
  ColumnRule.isLawful_theory _ columnRule_withMotion (exists_columnRule_of_missed hn)

end Canon.LinkHomology.KhovanovRozansky

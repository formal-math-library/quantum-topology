import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.DiscMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.KindStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.SaddleSection

/-!
# The maps of columns absorb small columns

Small columns over the time of an elementary column compose to a map over its disc that is an
equivalence if no critical point takes place there and, if one does, of its degree and not null.
As the pieces over the disc have a generator of that degree this is the map of the column up to a
factor, so columns absorb small columns: the hypothesis `habsorb` of `functorial_of_local`.

## Main results

* `LinkCobordism.ColumnCut.Section.hasGenerator_of_passed`;
* `LinkCobordism.IsFine.columnsAbsorb_columnRule`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology.KhovanovRozansky

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ} {n : ℕ}
  {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ}
  {W W' : DrawnDiagram}

/-- A generator over the disc of the two ends is one of two sections between which the only
critical point takes place. -/
theorem ColumnCut.Section.hasGenerator_of_passed (hn : 0 < n) (hT : T.IsFine)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hG : HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) d) (S : K.Section s W)
    (S' : K.Section t W') (hbefore : ∀ p ∈ T.carrier, p.2 ∈ Icc a s → ¬ T.IsCriticalPoint p)
    (hafter : ∀ p ∈ T.carrier, p.2 ∈ Icc t b → ¬ T.IsCriticalPoint p) :
    HasGenerator n (S.tangle K.discHole) (S'.tangle K.discHole) d :=
  hG.moveEquiv hn ((K.start hcol hX).moveEquiv hT hcol hX S (by rwa [uIcc_of_le S.time_mem.1]))
    ((K.finish hcol hY).moveEquiv hT hcol hX S' (by rwa [uIcc_of_ge S'.time_mem.2]))

/-- **The maps of columns of a fine surface absorb those of small columns.** -/
theorem IsFine.columnsAbsorb_columnRule (hn : 0 < n) (hT : T.IsFine) :
    (ColumnRule.theory (columnRule n)).ColumnsAbsorb T := by
  rintro c r a b d hel X Y hX hY K _ ⟨φ, hφ, rfl⟩
  have hcol := hel.toIsColumn
  obtain ⟨δ₁, hδ₁, hinner⟩ := hcol.exists_small_inner hT
  obtain ⟨δ₂, hδ₂, hmorse⟩ := hT.exists_small_morseTangles
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, 0, fun g hg => ?_⟩
  refine K.eq_upToFactor_of_inner hn hT hel hX hY
    (fun hP hr has htb => hinner (hP.mono (min_le_left _ _) le_rfl) hr has htb) ?_ hφ hg
  intro s t c' r' d' W W' S S' hP hel' hin K' ψ hψ
  refine S.isInducedByKindMap_step hn hT hcol hX S' hel' hin
    ((hmorse (hP.mono (min_le_right _ _) le_rfl)).imp_right fun h => h hel') ?_ K' hψ
  rintro ⟨p, -, hpt, hpc⟩
  have hab : Icc s t ⊆ Icc a b := Icc_subset_Icc S.time_mem.1 S'.time_mem.2
  have hpI : p ∈ T.carrier := (hcol.mem_columnPiece hpc (hab hpt)).1
  have hne : p.2 ≠ s ∧ p.2 ≠ t :=
    ⟨fun e => (S.isGenericOver.1 p ⟨hpI, e, mem_univ _⟩).1 hpc,
      fun e => (S'.isGenericOver.1 p ⟨hpI, e, mem_univ _⟩).1 hpc⟩
  have hbefore : ∀ q ∈ T.carrier, q.2 ∈ Icc a s → ¬ T.IsCriticalPoint q := fun q _ hqt hqc => by
    obtain rfl := hel.critical_unique hpc (hab hpt) hqc
      ⟨hqt.1, hqt.2.trans (hel'.lt.le.trans S'.time_mem.2)⟩
    exact hne.1 (le_antisymm hqt.2 hpt.1)
  have hafter : ∀ q ∈ T.carrier, q.2 ∈ Icc t b → ¬ T.IsCriticalPoint q := fun q _ hqt hqc => by
    obtain rfl := hel.critical_unique hpc (hab hpt) hqc
      ⟨(S.time_mem.1.trans hel'.lt.le).trans hqt.1, hqt.2⟩
    exact hne.2 (le_antisymm hpt.2 hqt.1)
  refine ⟨hel'.degree_eq hel hpc hpt (hab hpt),
    S.hasGenerator_of_passed hn hT hcol hX hY hφ.1 S' hbefore hafter, ?_⟩
  rintro rfl
  exact S.rim_and_hasNonNullScalars hn hT hel hX hY (.inl hbefore)

end LinkCobordism

end Canon

end

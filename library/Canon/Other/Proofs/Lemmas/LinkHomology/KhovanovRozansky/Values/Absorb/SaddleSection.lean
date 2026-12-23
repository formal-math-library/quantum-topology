import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EscapingComponents
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RegularColumnMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CircleFreeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.BoundaryScalars

/-!
# The pieces over the disc of a saddle column

An elementary saddle column begins and ends with descending arcs over its disc. A section on
either side of the saddle is joined to an end by a regular time, so its piece over the disc has no
free circle, all its strands reach the rim, and it has non-null scalars of degree `n - 1`.

## Main results

* `LinkCobordism.IsElementaryColumn.isSteadilyDescendingOver_of_saddle`;
* `LinkCobordism.ColumnCut.Section.moveEquiv`,
  `LinkCobordism.ColumnCut.Section.rim_and_hasNonNullScalars`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- At both ends of an elementary saddle column the slice over the disc is of descending arcs. -/
theorem IsElementaryColumn.isSteadilyDescendingOver_of_saddle
    (h : T.IsElementaryColumn c r a b (-1)) :
    T.IsSteadilyDescendingOver a c r 0 ∧ T.IsSteadilyDescendingOver b c r 0 := by
  rcases h.kind with ⟨hd, -⟩ | ⟨hM, hkind⟩
  · exact absurd hd (by decide)
  obtain ⟨p, hp, hnd, -, hcases⟩ := hM.exists_critical
  have hs : ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
      ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
    rcases hkind p hp hnd.1 with ⟨hd, -⟩ | ⟨-, hs⟩
    exacts [absurd hd (by decide), hs]
  rcases hcases with ⟨hmin, -⟩ | ⟨hmax, -⟩ | ⟨-, -, ha, hb⟩
  exacts [absurd hmin hs.1, absurd hmax hs.2, ⟨ha, hb⟩]

namespace ColumnCut.Section

variable {X Y : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ}
  {W W' : DrawnDiagram}

/-- The piece over the disc is the tangle of the slice there. -/
private theorem isTangleIn (S : K.Section s W) :
    W.link.IsTangleIn c r (S.tangle K.discHole) (S.point K.discHole) (S.ends K.discHole)
      (K.holeAt s K.discHole) (S.innerCircle K.discHole) := by
  have h := S.isFilling K.discHole
  rw [congrArg (fun R => R.hole K.discHole) (K.regionAt_eq s)] at h
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole, Fin.append_left] at h
  exact ⟨h.isPiece, h.isPositive_eq, h.isInward_eq⟩

/-- Sections with no critical point between them have equivalent pieces over the disc. -/
theorem moveEquiv (hT : T.IsFine) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (S : K.Section s W) (S' : K.Section t W')
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ uIcc s t → ¬ T.IsCriticalPoint p) :
    (S.tangle K.discHole).MoveEquiv (S'.tangle K.discHole) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (S.columnCut S' hcol hX hst).moveEquiv_of_regular hT (S.isColumn hcol hst S')
      S.isSliceAt S'.isSliceAt (by rwa [uIcc_of_le hst.le] at hreg)
  · exact (S.isSliceAt.isTangleIn_congr S'.isSliceAt S.isTangleIn).moveEquiv S'.isTangleIn
  · exact .symm _ _ ((S'.columnCut S hcol hX hts).moveEquiv_of_regular hT
      (S'.isColumn hcol hts S) S'.isSliceAt S.isSliceAt (by rwa [uIcc_of_ge hts.le] at hreg))

/-- **The piece over the disc of a section of a saddle column**, with no critical point between
it and one of the ends: no free circle, every strand reaches the rim, and non-null scalars. -/
theorem rim_and_hasNonNullScalars {n : ℕ} (hn : 0 < n) (hT : T.IsFine)
    (hel : T.IsElementaryColumn c r a b (-1)) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) (S : K.Section s W)
    (hreg : (∀ p ∈ T.carrier, p.2 ∈ Icc a s → ¬ T.IsCriticalPoint p) ∨
      ∀ p ∈ T.carrier, p.2 ∈ Icc s b → ¬ T.IsCriticalPoint p) :
    IsEmpty (Fin (S.tangle K.discHole).numFreeCircles) ∧
      (∀ z, ∃ o, generatedSetoid (S.tangle K.discHole).edge (S.tangle K.discHole).opposite z
        (Sum.inr o)) ∧
      HasNonNullScalars n (S.tangle K.discHole) := by
  have hcol := hel.toIsColumn
  suffices key : ∀ (u : ℝ) (Z : DrawnDiagram), u ∈ Icc a b → T.IsSteadilyDescendingOver u c r 0 →
      K.Section u Z → (∀ p ∈ T.carrier, p.2 ∈ uIcc u s → ¬ T.IsCriticalPoint p) →
      IsEmpty (Fin (S.tangle K.discHole).numFreeCircles) ∧
        (∀ z, ∃ o, generatedSetoid (S.tangle K.discHole).edge (S.tangle K.discHole).opposite z
          (Sum.inr o)) ∧
        HasNonNullScalars n (S.tangle K.discHole) by
    obtain ⟨ha, hb⟩ := hel.isSteadilyDescendingOver_of_saddle
    rcases hreg with h | h
    · exact key a X (left_mem_Icc.2 hcol.lt.le) ha (K.start hcol hX)
        (by rwa [uIcc_of_le S.time_mem.1])
    · exact key b Y (right_mem_Icc.2 hcol.lt.le) hb (K.finish hcol hY)
        (by rwa [uIcc_of_ge S.time_mem.2])
  intro u Z hu hdesc S₀ hreg'
  obtain ⟨m, ⟨A⟩⟩ := hdesc.exists_descendingArcs S₀.isSliceAt hcol.radius_pos
    (fun p hp hpt => hcol.rim_transverse p hp (hpt.symm ▸ hu))
    (fun p hp q hq hpt => hcol.rim_injective p hp q hq (hpt.symm ▸ hu))
  have hesc := hcol.exists_notMem_of_regular hu S.time_mem hreg' S₀.isSliceAt S.isSliceAt
    A.exists_notMem
  exact ⟨S.isTangleIn.isFilling.isEmpty_freeCircles hesc, S.isTangleIn.isFilling.exists_rim hesc,
    (hasNonNullScalars_descendingArcs hn A Z.drawing.generic S₀.isTangleIn).moveEquiv hn
      (S₀.moveEquiv hT hcol hX S hreg')⟩

end ColumnCut.Section

end Canon.LinkCobordism

end

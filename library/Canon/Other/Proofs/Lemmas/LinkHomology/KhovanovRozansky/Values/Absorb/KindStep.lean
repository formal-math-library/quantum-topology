import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.InnerKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Kinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.ColumnMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.SectionWidening
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.RegularColumn

/-!
# The step of a small column inside a disc

Between two sections of a pair of cuts, with a small elementary column inside the disc, the maps of
the small column are induced by pure maps over the disc of the kind of the time: without a critical
point by equivalences, and with one, where the small column has the tangles of a Morse event and
the pieces over the disc have a generator of its degree, by maps that are not null.

## Main results

* `LinkCobordism.ColumnCut.Section.isInducedByKindMap_step`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut.Section

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ} {d d' : ℤ}
  {n : ℕ} {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- **A small elementary column inside the disc steps by a map of the kind of its time.** -/
theorem isInducedByKindMap_step (hn : 0 < n) (hT : T.IsFine) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (S : K.Section s W) (S' : K.Section t W')
    (hel : T.IsElementaryColumn c' r' s t d') (hin : roundDisc c' r' ⊆ openRoundDisc c r)
    (hmorse : (∀ p ∈ T.carrier, p.2 ∈ Icc s t → ¬ T.IsCriticalPoint p) ∨
      T.HasMorseTangles c' r' s t d')
    (hbig : (∃ p ∈ T.carrier, p.2 ∈ Icc s t ∧ T.IsCriticalPoint p) → d' = d ∧
      HasGenerator n (S.tangle K.discHole) (S'.tangle K.discHole) d ∧
      (d = -1 → IsEmpty (Fin (S.tangle K.discHole).numFreeCircles) ∧
        (∀ z, ∃ o, generatedSetoid (S.tangle K.discHole).edge (S.tangle K.discHole).opposite z
          (Sum.inr o)) ∧ HasNonNullScalars n (S.tangle K.discHole)))
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {φ : GradedMap n W.diagram W'.diagram}
    (hφ : columnRule n K' d' φ) : IsInducedByKindMap n d S S' φ := by
  have hS := S.isSliceAt
  have hS' := S'.isSliceAt
  obtain ⟨H⟩ := S.nonempty_widening S' hcol hX hel.toIsColumn hin K'
  have hpar := K'.resolutionParity_sub_of_isElementaryColumn hT hel hS hS'
  have hD := add_sub_cancel (resolutionParity W.diagram) (resolutionParity W'.diagram)
  have hrule := hφ
  obtain ⟨hG, f, hf, hfne, hfφ⟩ := hφ
  by_cases hcrit : ∃ p ∈ T.carrier, p.2 ∈ Icc s t ∧ T.IsCriticalPoint p
  · obtain ⟨p, hp, hpt, hpc⟩ := id hcrit
    obtain ⟨rfl, hG', hsaddle⟩ := hbig hcrit
    obtain ⟨h₀, h₁, hdir, hkind⟩ := hmorse.resolve_left (fun h => h p hp hpt hpc) hS hS' K'
    have hodd : resolutionParity W'.diagram - resolutionParity W.diagram = 1 := by
      rw [hpar, Nat.eq_zero_of_not_pos fun h => (h₀.false ⟨0, h⟩).elim,
        Nat.eq_zero_of_not_pos fun h => (h₁.false ⟨0, h⟩).elim]
      rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have : IsEmpty (Fin (K'.discCut.tangle K'.discHole).numCrossings) := h₀
    have : IsEmpty (Fin (K'.discCut'.tangle K'.discHole).numCrossings) := h₁
    rw [hodd] at hf hfne hD
    obtain ⟨F, hF, hFne, hFp, hFi⟩ := H.exists_not_isNullHomotopic_of_morse hn
      hdir.symm hkind
      ((Marking.minimal _).not_isStateNull_id_of_hasGenerator n hG' (Marking.minimal _))
      ((Marking.minimal _).not_isStateNull_id_of_hasGenerator' n hG' (Marking.minimal _))
      hsaddle hG hD hf hfne hfφ
    have hp' := (S.isColumn hcol hel.lt S').mem_columnPiece hpc hpt
    refine ⟨d', F, .inr ⟨⟨p, hp', hpc⟩, rfl⟩, ⟨fun h => absurd hpc (h p hp'), fun _ => ?_⟩,
      hFp, hFi⟩
    rw [hodd]
    exact ⟨hF, hFne⟩
  · push Not at hcrit
    obtain rfl : d' = 0 := hel.degree_eq_zero hcrit
    rw [Int.cast_zero, zero_add] at hpar
    have hw : T.IsIsotopyWindow c' r' s t := hel.kind.elim (·.2) fun ⟨hM, _⟩ =>
      have ⟨p, hp, hnd, _⟩ := hM.exists_critical
      absurd hnd.1 (hcrit p hp.1 hp.2.2)
    obtain ⟨f₀, hf₀, hf₀φ⟩ :=
      K'.exists_isHomotopyEquivalence_of_columnRule hn hT hel.toIsColumn hw hS hS' hrule
    obtain ⟨F, hF, hFp, hFi⟩ := H.exists_isPure_equivalence_of_generator hG hpar hD hf₀ hf₀φ
    have hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p :=
      fun p hp => hcrit p hp.1 hp.2.2
    refine ⟨0, F, .inl ⟨hreg, rfl⟩, ⟨fun _ => hF, fun ⟨p, hp, hpc⟩ => absurd hpc (hreg p hp)⟩,
      hFp, ?_⟩
    rwa [mul_zero]

end Canon.LinkCobordism.ColumnCut.Section

end

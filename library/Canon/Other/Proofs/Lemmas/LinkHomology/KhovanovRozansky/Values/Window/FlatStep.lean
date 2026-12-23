import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.FlatEvents
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.HandleColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerRefinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatColumnValue
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatMorse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.SectionWidening
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.TransportCollapse

/-!
# The maps of small columns in flat windows

A small column inside a flat window that does not miss the picture is about one saddle, one birth
or one death, and the side of the window excludes one of the last two. A chain map over its disc
that is not null goes on to the disc of the window as a map of the flat kind of that side. One
that misses the picture gives a renumbering. So all values over columns in flat windows are of
these kinds.

## Main results

* `LinkHomology.KhovanovRozansky.InnerTangle.exists_isFlatClass_of_kinds`;
* `LinkCobordism.IsFlatWindow.exists_small_flatStep`;
* `LinkHomology.KhovanovRozansky.hasFlatKindValues`.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking TotalClasses

variable {D D' : LinkDiagram} {b b₀ n : ℕ} {T T' : VirtualTangleDiagram b}
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
  {U U' : VirtualTangleDiagram b₀} [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin U'.numCrossings)]
  {L L₁ L₀ : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'}
  {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
  {I₀ : InnerTangle L (minimal U) (minimal U')}
  {J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν'} {K : InnerTangle L₁ ν ν'}

namespace InnerTangle

variable {I : InnerTangle L₀ (minimal T) (minimal T')}
  {a : LinkMarking.Carrier L₀.marking L₁.marking}
  {c : LinkMarking.Carrier L₀.marking' L₁.marking'} {side : Bool} {d : ℤ}

/-- **Where a chain map over a small disc goes on to a larger one with one arc**, and over the
small one a circle is born on the side without deaths, or one dies on the other, or four ends are
joined in the two ways, it goes on as a map of the flat kind of the side. -/
theorem exists_isFlatClass_of_kinds (hn : 1 ≤ n) (ht : IsTransport n I₀ J K I a c)
    (hone : numArcs T.isInward = 1) (hinT : T'.isInward = T.isInward)
    (hD : resolutionParity D + 1 = resolutionParity D') (hin : U'.isInward = U.isInward)
    (hcircles : IsEmpty (Fin b₀) →
      T'.numFreeCircles + U.numFreeCircles = T.numFreeCircles + U'.numFreeCircles)
    (hkind : (d = 1 ∧ IsEmpty (Fin b₀) ∧ U.numFreeCircles = (if side then 0 else 1) ∧
        U'.numFreeCircles = if side then 1 else 0) ∨
      d = -1 ∧ U.numFreeCircles = 0 ∧ U'.numFreeCircles = 0 ∧
        ∃ i, U'.stateOtherEnd ∅ i ≠ U.stateOtherEnd ∅ i ∧
          ∀ x, x = i ∨ x = U.stateOtherEnd ∅ i ∨ x = U'.stateOtherEnd ∅ i ∨
            x = U.stateOtherEnd ∅ (U'.stateOtherEnd ∅ i))
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {φ : GradedMap n D D'}
    (hf : L.IsChainMap n 1 ((1 - n) * d) f) (hfne : ¬ L.IsNullHomotopic n 1 ((1 - n) * d) f)
    (hφ : L.Induces n ((1 - n) * d) f φ) :
    ∃ F, ∃ hF : L₀.IsChainMap n 1 ((1 - n) * d) F, I.source.IsPure I.target F ∧
      L₀.Induces n ((1 - n) * d) F φ ∧
      IsFlatClass hn side ((1 - n) * d) (I.totalClass hF) := by
  rcases hkind with ⟨rfl, _, h₀, h₁⟩ | ⟨rfl, h₀, h₁, i, hne, hcover⟩
  · simp only [mul_one] at hf hfne hφ ⊢
    cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at h₀ h₁
    · exact exists_isFlatClass_of_death ht hn hone hinT hD h₀ h₁
        (by have := hcircles ‹_›; omega) hf hfne hφ
    · exact exists_isFlatClass_of_birth ht hn hone hinT hD h₀ h₁
        (by have := hcircles ‹_›; omega) hf hfne hφ
  · rw [show (1 - (n : ℤ)) * -1 = (n : ℤ) - 1 by ring] at hf hfne hφ ⊢
    exact exists_isFlatClass_of_saddle ht hn hone hinT hD side h₀ h₁ hin hne hcover hf hfne hφ

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

namespace Canon.LinkCobordism.IsFlatWindow

open LinkHomology LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b u v : ℝ}
  {X Y : DrawnDiagram} {n : ℕ}

open Set

/-- **Small columns inside a flat window give maps of the flat kind of its side.** -/
theorem exists_small_flatStep (h : T.IsFlatWindow c r a b) (hn : 1 ≤ n) (hT : T.IsFine)
    {side : Bool} (hside : T.HasSide side c r a b) (huv : Icc u v ⊆ Icc a b)
    (hcol : T.IsColumn c r u v) (hX : T.IsSliceAt u X.link)
    (K : T.ColumnCut c r u v X.drawing Y.drawing) (hends : K.numEnds K.discHole = 2) :
    ∃ δ > 0, ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), T.IsSmallColumn δ 0 c' r' s t →
      T.IsElementaryColumn c' r' s t d' → roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
        IsInducedByFlatMap hn side S S' φ := by
  classical
  have hside' : ∀ p ∈ T.columnPiece c r a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p := fun p hp => by
    by_cases hc : T.IsCriticalPoint p
    · exact hside p hp hc
    · cases side
      · exact not_isLocalMinOn_time hp.1 hc (h.inner hp.2.2).1
      · exact not_isLocalMaxOn_time hp.1 hc (h.inner hp.2.2).2
  obtain ⟨δ, hδ, hkinds⟩ := h.exists_small_kinds hT hside'
  refine ⟨δ, hδ, fun {s t c' r' d' W W'} S S' hsmall hel hin K' {φ} hφ => ?_⟩
  have hst : Icc s t ⊆ Icc a b := (Icc_subset_Icc S.time_mem.1 S'.time_mem.2).trans huv
  have hc' : c' ∈ roundDisc c r :=
    le_of_lt (α := ℝ) (hin (by simp [roundDisc, sq_nonneg]))
  rcases hkinds hsmall hel hst hc' S.isSliceAt S'.isSliceAt K' with hmiss | ⟨hU, hU', hkind⟩
  · have hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ univ := fun τ hτ => by
      refine ((hel.generic_outside τ hτ).union ⟨?_, ?_, ?_⟩).mono
        (fun x _ => (Classical.em (x ∈ openRoundDisc c' r')).symm)
      all_goals exact fun p hp => absurd (le_of_lt (α := ℝ) hp.2.2) (hmiss p hp.1 (hp.2.1 ▸ hτ))
    obtain rfl : d' = 0 := by
      rcases hel.kind with ⟨rfl, -⟩ | ⟨hM, -⟩
      · rfl
      · obtain ⟨p, hp, -⟩ := hM.exists_critical
        exact absurd hp.2.1 (hmiss p hp.1 hp.2.2)
    exact .of_isRenumberingMap h huv hends
      (S.isRenumberingMap_of_missed S' hcol hX hgen hel.toIsColumn K' (fun p hp hpt =>
        hmiss p hp (by rcases hpt with e | e <;>
          simp [show p.2 = _ from e, hel.toIsColumn.lt.le])) hφ)
      fun _ hχ => hasEulerChar_below_of_regular hel.toIsColumn.lt.le hel.toIsColumn.subset
        (fun p hp hpt => ((hgen _ hpt).1 p ⟨hp, rfl, mem_univ _⟩).1) hχ
  have : IsEmpty (Fin S.discCut.disc.numCrossings) := h.isEmpty_section huv S
  have : IsEmpty (Fin S'.discCut.disc.numCrossings) := h.isEmpty_section huv S'
  obtain ⟨m, ξ, E, -, cE, cE', -, -, -, hroot, -, hkeep₀, -⟩ :=
    S.exists_innerRefinement S' hcol hX hel.toIsColumn hin K'
  obtain ⟨H⟩ := S.nonempty_widening S' hcol hX hel.toIsColumn hin K'
  obtain ⟨A, B, ht⟩ := H.exists_isTransport n
  have hcircles : ∀ z, z = K'.discHole → IsEmpty (Fin (K'.numEnds z)) →
      (S'.tangle K.discHole).numFreeCircles + (K'.tangle z).numFreeCircles =
        (S.tangle K.discHole).numFreeCircles + (K'.tangle' z).numFreeCircles := by
    intro z hz he
    obtain rfl : ξ K.discHole 0 = z := hroot.trans hz.symm
    have : IsEmpty (Fin (K'.tangle (ξ K.discHole 0)).numCrossings) := by
      rw [hroot]
      exact hU
    have : IsEmpty (Fin (K'.tangle' (ξ K.discHole 0)).numCrossings) := by
      rw [hroot]
      exact hU'
    exact (cE K.discHole).numFreeCircles_add (cE' K.discHole) fun j hj =>
      (K'.unchanged_crossing (hkeep₀ j hj)).1.symm
  have : IsEmpty (Fin K'.discCut.disc.numCrossings) := hU
  have : IsEmpty (Fin K'.discCut'.disc.numCrossings) := hU'
  have hD : resolutionParity W'.diagram - resolutionParity W.diagram = 1 := by
    rw [K'.resolutionParity_sub_of_isElementaryColumn hT hel S.isSliceAt S'.isSliceAt,
      show (K'.tangle K'.discHole).numCrossings = 0 from
        Nat.eq_zero_of_not_pos fun e => hU.elim ⟨0, e⟩,
      show (K'.tangle' K'.discHole).numCrossings = 0 from
        Nat.eq_zero_of_not_pos fun e => hU'.elim ⟨0, e⟩]
    rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp
    · simp [ZMod.neg_eq_self_mod_two]
  obtain ⟨-, f, hf, hfne, hfi⟩ := hφ
  rw [hD] at hf hfne
  have hp : resolutionParity W.diagram + 1 = resolutionParity W'.diagram := by rw [← hD]; abel
  obtain ⟨g, hg, -, hnull, hind, -⟩ := H.exists_up hf hp
  obtain ⟨F, hF, hpure, hFi, hFc⟩ := InnerTangle.exists_isFlatClass_of_kinds
    (I := DiscCut.innerTangle (S.sharesPieces S')) hn ht (numArcs_eq_one_of_two hends)
    (S.sharesPieces S').2 hp (K'.isInward_tangle_eq _) (hcircles _ rfl) hkind hg
    (fun hg' => hfne (hnull.1 hg')) ((hind φ).2 hfi)
  have hclass : ∀ p, p = 1 → ∀ hc : (S.replacement S').IsChainMap n p ((1 - n) * d') F,
      TotalClasses.IsFlatClass hn side ((1 - n) * d')
        ((DiscCut.innerTangle (S.sharesPieces S')).totalClass hc) := by
    rintro p rfl hc
    exact hFc
  have hFp : (S.replacement S').IsChainMap n
      (resolutionParity W'.diagram - resolutionParity W.diagram) ((1 - n) * d') F := by
    rw [hD]
    exact hF
  exact ⟨d', F, ⟨⟨hFp, hpure⟩, hclass _ hD hFp⟩, fun χ hχ => hel.hasEulerChar_below hT hχ, hFi⟩

end Canon.LinkCobordism.IsFlatWindow

namespace Canon.LinkHomology.KhovanovRozansky

open LinkCobordism Set

/-- **Values over columns in flat windows are of the flat kinds** where small columns have values
and absorb. -/
theorem hasFlatKindValues {n : ℕ} (hn : 1 ≤ n) {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
    (hT : T.IsFine) (hE : (ColumnRule.theory (columnRule n)).HasSmallValues T)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb T) : HasFlatKindValues hn T :=
  hasFlatKindValues_of_steps hn hT hE hL fun _ _ _ _ _ h hside _ _ hau hvb _ _ K hcol hX hends =>
    h.exists_small_flatStep hn hT hside (Icc_subset_Icc hau hvb) hcol hX K hends

end Canon.LinkHomology.KhovanovRozansky

end

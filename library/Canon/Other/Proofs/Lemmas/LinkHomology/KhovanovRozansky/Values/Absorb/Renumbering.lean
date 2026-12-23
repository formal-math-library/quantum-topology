import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.EventlessSection
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RenumberedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Kinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.PlanarStep

/-!
# Changes of drawing and missed columns between sections

Between two sections over a time without events, the step maps of a relabelling that follows the
motion are induced by equivalences relative to matchings of all pieces, so by maps of the kind of
that time. So changes of drawing give such maps, and so
do the maps of small columns that miss the picture.

## Main definitions

* `LinkHomology.KhovanovRozansky.DiscCut.IsRenumberingMap`: induced by an equivalence relative to
  a matching of all pieces, that over the disc included.

## Main results

* `LinkCobordism.ColumnCut.Section.isRenumberingMap_redraw`,
  `LinkCobordism.ColumnCut.Section.isRenumberingMap_of_missed`;
* `LinkCobordism.ColumnCut.Section.isInducedByKindMap_redraw`;
* `LinkCobordism.ColumnCut.Section.isInducedByKindMap_of_missed`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology.KhovanovRozansky

namespace DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' : LinkDiagram}
  {C : DiscCut A D} {C' : DiscCut A D'} {n : ℕ}

/-- The replacement of a matching of the pieces of two diagrams cut alike. -/
abbrev replacementWith (h : C.SharesPieces C')
    (M : ∀ i, MarkingMatching (C.pieceMarkings i) (C'.pieceMarkings i)) :
    DiagramMatching D D' :=
  (C.filling.lift C'.filling h.isInward_tangle_eq (funext fun o => o.elim0) M).toReplacement
    C.filling.circleMarks_pos C'.filling.circleMarks_pos

/-- A map in homology induced by an equivalence of degree zero relative to a matching of all of
both diagrams cut alike, which goes on that of the pieces off the disc; their resolutions have
one parity. -/
def IsRenumberingMap (h : C.SharesPieces C') (φ : GradedMap n D D') : Prop :=
  resolutionParity D' - resolutionParity D = 0 ∧
  ∃ (M : ∀ i, MarkingMatching (C.pieceMarkings i) (C'.pieceMarkings i)),
    (∀ i, pieceMatchings h i ≤ M i) ∧ (∀ i, (M i).MatchesAll ∧ (M i).symm.MatchesAll) ∧
      ∃ f, (replacementWith h M).IsHomotopyEquivalence n 0 f ∧
        (replacementWith h M).Induces n 0 f φ

variable {h : C.SharesPieces C'} {M : ∀ i, MarkingMatching (C.pieceMarkings i) (C'.pieceMarkings i)}

/-- With all pieces matched nothing is inside. -/
theorem isTotal_replacementWith (hall : ∀ i, (M i).MatchesAll ∧ (M i).symm.MatchesAll) :
    (replacementWith h M).IsTotal := by
  refine MarkingMatching.isTotal_toReplacement _ _
    (FilledMarking.matchesAll_lift _ _ _ _ fun i => (hall i).1) ?_
  rw [FilledMarking.symm_lift]
  exact FilledMarking.matchesAll_lift _ _ _ _ fun i => (hall i).2

variable (hle : ∀ i, pieceMatchings h i ≤ M i)

include hle in
/-- An equivalence relative to a larger matching is one relative to the outside of the disc. -/
theorem isHomotopyEquivalence_of_replacementWith {f} {p : ZMod 2}
    (hf : (replacementWith h M).IsHomotopyEquivalence n p f) :
    (replacement h).IsHomotopyEquivalence n p f :=
  have hl := C.filling.lift_mono C'.filling h.isInward_tangle_eq (funext fun o => o.elim0) hle
  hf.restrict (L := replacementWith h M) (hσ := hl.1) (hslot := (replacement h).slot_eq)
    (harc := (replacement h).arc_eq) hl.2.1 hl.2.2

include hle in
/-- An equivalence of degree zero relative to a matching of all is pure over the disc. -/
theorem isPure_of_replacementWith (hall : ∀ i, (M i).MatchesAll ∧ (M i).symm.MatchesAll) {f}
    (hf : (replacementWith h M).IsHomotopyEquivalence n 0 f) :
    (innerTangle h).source.IsPure (innerTangle h).target f := by
  obtain ⟨a, -, rfl⟩ := (isTotal_replacementWith hall).exists_eq_smul_renameChains hf
  have hl := C.filling.lift_mono C'.filling h.isInward_tangle_eq (funext fun o => o.elim0) hle
  let L₁ := replacementWith h M
  have hT := isTotal_replacementWith (h := h) hall
  refine TangleEmbedding.IsPure.smul ?_ a
  exact InnerTangle.isPure_of_le (innerTangle h) (σ := L₁.crossings) (τ := L₁.marks)
    (α := L₁.arcs) (hσ := L₁.isPositive_eq) (hslot := L₁.slot_eq) (harc := L₁.arc_eq) hl.1 hl.2.1
    hl.2.2 (fun x => Option.isSome_iff_ne_none.1 (hT.crossings x))
    (fun x => Option.isSome_iff_ne_none.1 (hT.marks x))
    (fun x => Option.isSome_iff_ne_none.1 (hT.arcs x))
    (hT.isHomotopyEquivalence_renameChains n).1.1
    ⟨_, (LinkMarking.renameChains_baseChain hT.relabelling).trans
      (innerTangle h).target.extend_vacuum.symm⟩

/-- Such a map is induced by a pure equivalence relative to the outside of the disc. -/
theorem IsRenumberingMap.exists_isPure {φ : GradedMap n D D'} (hφ : IsRenumberingMap h φ) :
    ∃ f, (replacement h).IsHomotopyEquivalence n (resolutionParity D' - resolutionParity D) f ∧
      (innerTangle h).source.IsPure (innerTangle h).target f ∧
      (replacement h).Induces n 0 f φ :=
  let ⟨hp, _, hle, hall, f, hf, hi⟩ := hφ
  ⟨f, hp.symm ▸ isHomotopyEquivalence_of_replacementWith hle hf,
    isPure_of_replacementWith hle hall hf, hi⟩

end DiscCut

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut.Section

open BarNatan LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  {K : T.ColumnCut c r a b X.drawing Y.drawing} {n : ℕ} {d : ℤ} {s t : ℝ} {W W' : DrawnDiagram}
  (S : K.Section s W) (S' : K.Section t W')

/-- Sections whose pieces differ by renumberings along a map of space that a relabelling follows,
the step maps of the relabelling are those of renumberings. -/
theorem isRenumberingMap_of_renumbered
    {ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hψimg : ∀ x, x ∈ W.link.image → ψ x ∈ W'.link.image)
    {σ : ∀ i, Fin (S.tangle i).numCrossings ≃ Fin (S'.tangle i).numCrossings}
    {τ : ∀ i, Fin (S.tangle i).numFreeCircles ≃ Fin (S'.tangle i).numFreeCircles}
    (hσ : ∀ i, UnorientedVirtualTangleDiagram.IsRenumbering (D := S.cut.pieces i)
      (D' := S'.cut.pieces i) (σ i))
    (hsign : ∀ i x, (S'.tangle i).isPositive (σ i x) = (S.tangle i).isPositive x)
    (hinner : ∀ i q, S'.innerCircle i (τ i q) = ψ '' S.innerCircle i q)
    (hc' : ∀ z, W'.drawing.circleSet (S'.cut.circle z) =
      W'.link.filledCircle S'.ends (fun i j => Prod.map ψ id (K.holeAt s i j)) (fun o => o.elim0)
        (fun q => ψ '' K.circleAt s q) S'.innerCircle (Equiv.sumAssoc _ _ _ z))
    {Rl : W.diagram.Relabelling W'.diagram}
    (hcircle : ∀ f, W'.drawing.circleSet (Rl.circle f) = ψ '' W.drawing.circleSet f)
    (hcross : ∀ i x, Rl.crossing (S.cut.crossing ⟨i, x⟩) = S'.cut.crossing ⟨i, σ i x⟩)
    {φ : GradedMap n W.diagram W'.diagram} (hφ : IsStepMap n (.relabel Rl) φ) :
    DiscCut.IsRenumberingMap (S.sharesPieces S') φ := by
  let C : ∀ i, Marking.CodeMatch (S.tangle i) (S'.tangle i) := fun i =>
    ⟨σ i, τ i, hsign i, (S.isInward_tangle_eq S' i).symm, fun x => by
      simpa [UnorientedVirtualTangleDiagram.renumberPlace] using! hσ i x⟩
  have hν : S.discCut.pieceMarkings = fun i => Marking.minimal (S.tangle i) := funext fun i => by
    induction i using Fin.addCases with
    | left z => obtain rfl : z = 0 := Subsingleton.elim _ _; exact atDisc_disc _ _
    | right x => exact atDisc_outside _ _ x
  have hν' : S'.discCut.pieceMarkings = fun i => (C i).marking (Marking.minimal (S.tangle i)) :=
    funext fun i => by
      rw [Marking.CodeMatch.marking_minimal]
      induction i using Fin.addCases with
      | left z => obtain rfl : z = 0 := Subsingleton.elim _ _; exact atDisc_disc _ _
      | right x => exact atDisc_outside _ _ x
  let M : ∀ i, MarkingMatching (S.discCut.pieceMarkings i) (S'.discCut.pieceMarkings i) := fun i =>
    cast (congrArg₂ MarkingMatching (congrFun hν i).symm (congrFun hν' i).symm)
      (MarkingMatching.ofRelabelling ((C i).relabelling (Marking.minimal (S.tangle i))))
  obtain ⟨f, hf, -, hind⟩ :=
    W.drawing.exists_isHomotopyEquivalence_of_renumbered W'.drawing S.discCut.filling
      S'.discCut.filling (S.isInward_tangle_eq S') C hν hν' (M := M)
          (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩) hinner
      (fun i j => by
        obtain ⟨u, v, huv⟩ := S.isPiece.exists_curve_eq (.inl ⟨i, j⟩)
        exact ⟨u, v, huv⟩)
      hψimg S.circleSet_cut hc' hcircle hcross S.discCut.filling.circleMarks_pos
      S'.discCut.filling.circleMarks_pos hφ
  refine ⟨by rw [resolutionParity_relabel Rl, sub_self], M, fun i => ?_, fun i =>
      MarkingMatching.matchesAll_cast _
    (congrFun hν i) (congrFun hν' i) _ (MarkingMatching.matchesAll_ofRelabelling _), f, hf, hind⟩
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [DiscCut.pieceMatchings, atDisc_disc]
    exact MarkingMatching.cast_bot_le (atDisc_disc _ _) (atDisc_disc _ _) _ _
  | right x =>
    rw [DiscCut.pieceMatchings, atDisc_outside]
    have : Subsingleton (Fin (S.tangle (Fin.natAdd 1 x)).numCrossings) := by
      rw [(S.outside_crossing (i := Fin.natAdd 1 x) fun e => by
        simpa [ColumnCut.discHole] using congrArg Fin.val e).1]
      infer_instance
    have : IsEmpty (Fin (S.tangle (Fin.natAdd 1 x)).numFreeCircles) := by
      rw [(S.outside_crossing (i := Fin.natAdd 1 x) fun e => by
        simpa [ColumnCut.discHole] using congrArg Fin.val e).2]
      infer_instance
    exact MarkingMatching.cast_minimal_le (C _) _ (atDisc_outside _ _ x) (atDisc_outside _ _ x)
      _ _

/-- With no critical point between, such a map is of the kind of the time. -/
theorem isInducedByKindMap_of_isRenumberingMap
    (hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p)
    {φ : GradedMap n W.diagram W'.diagram}
    (hφ : DiscCut.IsRenumberingMap (S.sharesPieces S') φ) :
    IsInducedByKindMap n d S S' φ := by
  obtain ⟨f, hf, hpure, hind⟩ := hφ.exists_isPure
  refine ⟨0, f, .inl ⟨hreg, rfl⟩, ⟨fun _ => hf, fun ⟨p, hp', hpc⟩ =>
    absurd hpc (hreg p hp')⟩, hpure, ?_⟩
  rw [mul_zero]
  exact hind

/-- **A change of drawing** gives maps of renumberings. -/
theorem isRenumberingMap_redraw (S : K.Section s W) (S' : K.Section s W')
    {M : W.diagram.Relabelling W'.diagram} (hM : IsRedrawing W W' M)
    {φ : GradedMap n W.diagram W'.diagram} (hφ : IsStepMap n (.relabel M) φ) :
    DiscCut.IsRenumberingMap (S.sharesPieces S') φ := by
  choose σ τ hpoint hends hinner hsign hσ using fun i =>
    (S.isSliceAt.isFilling_congr S'.isSliceAt (S.isFilling i)).exists_renumbering (S'.isFilling i)
  refine S.isRenumberingMap_of_renumbered S' (ψ := Homeomorph.refl _) (τ := τ)
    (fun x hx => hM.image_eq ▸ hx) hσ hsign (fun i q => by simp [hinner]) ?_
    (fun f => by simpa using hM.circleSet_eq f) (fun i x => ?_) hφ
  · simp only [Homeomorph.refl_apply, id_eq, Prod.map_id, image_id']
    exact S'.circleSet_cut
  · refine W'.drawing.crossingPoint_injective ?_
    exact ((hM.crossingPoint_eq _).trans (S.crossingPoint_cut i x)).trans
      ((hpoint i x).symm.trans (S'.crossingPoint_cut i _).symm)

/-- A change of drawing gives maps of the kind of a time without events. -/
theorem isInducedByKindMap_redraw (S : K.Section s W) (S' : K.Section s W')
    {M : W.diagram.Relabelling W'.diagram} (hM : IsRedrawing W W' M)
    {φ : GradedMap n W.diagram W'.diagram} (hφ : IsStepMap n (.relabel M) φ) :
    IsInducedByKindMap n d S S' φ :=
  S.isInducedByKindMap_of_isRenumberingMap S'
    (fun p hp => (S.isGenericOver.1 p ⟨hp.1, le_antisymm hp.2.2.2 hp.2.2.1, mem_univ _⟩).1)
    (S.isRenumberingMap_redraw S' hM hφ)

/-- **A column that misses the picture** during a time without events has, in degree zero, the
class of the map of a renumbering. -/
theorem isRenumberingMap_of_missed (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ univ) {c' : ℝ × ℝ} {r' : ℝ}
    (hcol' : T.IsColumn c' r' s t) (K' : T.ColumnCut c' r' s t W.drawing W'.drawing)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({s, t} : Set ℝ) → shadowPoint p ∉ roundDisc c' r')
    {φ : GradedMap n W.diagram W'.diagram} (hφ : columnRule n K' 0 φ) :
    DiscCut.IsRenumberingMap (S.sharesPieces S') φ := by
  have hst := hcol'.lt
  let C := S.columnCut S' hcol hX hst
  have hcolC := S.isColumn hcol hst S'
  obtain ⟨Rl, hcross, hcircle⟩ := C.motion.exists_relabelling hgen hcolC
    S.isSliceAt S'.isSliceAt K.isPiece.proper.radius_pos
    (fun p hp hpt => K.shadow_mem hX hcol.lt.le hp
      (Icc_subset_Icc S.time_mem.1 S'.time_mem.2 hpt)) W.drawing W'.drawing
  have hstep : IsStepMap n (.relabel Rl) φ := by
    have hcross' : ∀ x, W'.drawing.crossingPoint (Rl.crossing x) =
        K'.motion.planeMap (W.drawing.crossingPoint x) := fun x => (hcross x).trans
      (C.motion.planeMap_crossingPoint_eq K'.motion hgen S.isSliceAt hst.le W.drawing x)
    have hcircle' : ∀ z, W'.drawing.circleSet (Rl.circle z) =
        K'.motion.spaceMap '' W.drawing.circleSet z := fun z => (hcircle z).trans
      (C.motion.spaceMap_image_curve_eq K'.motion hgen S.isSliceAt hst.le _)
    have hL := K'.isMadeBy_relabel_of_missed S.isSliceAt S'.isSliceAt hout Rl hcross' hcircle'
    obtain ⟨-, f, hf, hfn, hfi⟩ := hφ
    have hp : resolutionParity W'.diagram - resolutionParity W.diagram = 0 := by
      rw [resolutionParity_relabel Rl, sub_self]
    rw [hp, mul_zero] at hf hfn
    rw [mul_zero] at hfi
    obtain ⟨q, hq⟩ := hL.isTotal.exists_eq_smul hf.1 hf.2.1
    have hq0 : q ≠ 0 := fun h => hfn (by
      rw [hq, h, zero_smul]
      exact K'.replacement.isNullHomotopic_zero 0 0)
    exact (isStepMap_relabel_iff n).2 ⟨_, f, hL,
      hq ▸ (hL.isTotal.isHomotopyEquivalence_renameChains n).smul hq0, hfi⟩
  obtain ⟨σ, τ, h⟩ := C.exists_renumberings hcolC S.isSliceAt S'.isSliceAt hgen
  refine S.isRenumberingMap_of_renumbered S' (ψ := C.motion.spaceMap) (τ := τ)
    (fun x hx => (C.motion.spaceMap_mem_image_iff hst S.isSliceAt S'.isSliceAt (.inr hgen)).2 hx)
    (fun i => (h i).2.2.2.2) (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.1) C.circleSet_cut'
    hcircle (fun i x => W'.drawing.crossingPoint_injective ?_) hstep
  exact (hcross _).trans ((congrArg _ (S.crossingPoint_cut i x)).trans
    (((h i).1 x).symm.trans (S'.crossingPoint_cut i _).symm))

/-- A column that misses the picture has the class of a map of the kind of that time. -/
theorem isInducedByKindMap_of_missed (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ univ) {c' : ℝ × ℝ} {r' : ℝ}
    (hcol' : T.IsColumn c' r' s t) (K' : T.ColumnCut c' r' s t W.drawing W'.drawing)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({s, t} : Set ℝ) → shadowPoint p ∉ roundDisc c' r')
    {φ : GradedMap n W.diagram W'.diagram} (hφ : columnRule n K' 0 φ) :
    IsInducedByKindMap n d S S' φ :=
  S.isInducedByKindMap_of_isRenumberingMap S'
    (fun _ hp => ((hgen _ hp.2.2).1 _ ⟨hp.1, rfl, mem_univ _⟩).1)
    (S.isRenumberingMap_of_missed S' hcol hX hgen hcol' K' hout hφ)

end LinkCobordism.ColumnCut.Section

end Canon

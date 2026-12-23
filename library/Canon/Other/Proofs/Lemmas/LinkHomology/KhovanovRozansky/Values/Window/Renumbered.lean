import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RenumberedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Theory
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Held

/-!
# Cuts of one drawing along one picture

The identity is an equivalence of a cut diagram to itself relative to the outside of the disc, and
two cuts of one drawing along one listed outer picture are joined by an equivalence that induces
the identity up to a factor.

## Main results

* `DiscCut.isHomotopyEquivalence_id`, `DiscCut.induces_id`;
* `OuterPicture.ListedSection.exists_isHomotopyEquivalence_renumbered`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology.KhovanovRozansky.DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D : LinkDiagram} (C : DiscCut A D)
  (n : ℕ)

/-- The identity is an equivalence of a cut diagram to itself relative to the outside of the
disc. -/
theorem isHomotopyEquivalence_id :
    (replacement (SharesPieces.refl C)).IsHomotopyEquivalence n 0 LinearMap.id := by
  let R := replacement (SharesPieces.refl C)
  have hs := symm_matching (SharesPieces.refl C)
  have hσ : R.crossings ≤ R.crossings.trans R.crossings.symm :=
    ((congrArg R.crossings.trans (congrArg (·.crossings) hs)).trans
      (crossings_trans_replacement _ _)).ge
  have hτ : R.marks ≤ R.marks.trans R.marks.symm :=
    ((congrArg R.marks.trans (congrArg (·.marks) hs)).trans (marks_trans_replacement _ _)).ge
  have hα : R.arcs ≤ R.arcs.trans R.arcs.symm :=
    ((congrArg R.arcs.trans (congrArg (·.arcs) hs)).trans (arcs_trans_replacement _ _)).ge
  have hσ' : R.symm.crossings ≤ R.crossings := (congrArg (·.crossings) hs).le
  have hτ' : R.symm.marks ≤ R.marks := (congrArg (·.marks) hs).le
  have hα' : R.symm.arcs ≤ R.arcs := (congrArg (·.arcs) hs).le
  have hnull : ∀ M : DiagramMatching D D, M.IsNullHomotopic n 0 0 0 := fun M =>
    M.isNullHomotopic_zero 0 0
  refine ⟨(DiagramMatching.source_isChainMap_id (L := R)).restrict (L := R.source) (hσ := hσ)
    (hslot := R.slot_eq) (harc := R.arc_eq) hτ hα, LinearMap.id,
    (DiagramMatching.source_isChainMap_id (L := R)).restrict (L := R.source)
      (σ := R.symm.crossings) (τ := R.symm.marks) (α := R.symm.arcs) (hσ := hσ'.trans hσ)
      (hslot := R.symm.slot_eq) (harc := R.symm.arc_eq) (hτ'.trans hτ) (hα'.trans hα),
    cast (congrArg (R.source.IsNullHomotopic n 0 0)
      (sub_self (LinearMap.id : R.marking.Chain →ₗ[ℚ] R.marking.Chain)).symm) (hnull _),
    cast (congrArg (R.symm.source.IsNullHomotopic n 0 0)
      (sub_self (LinearMap.id : R.marking'.Chain →ₗ[ℚ] R.marking'.Chain)).symm) (hnull _)⟩

/-- It induces the identity. -/
theorem induces_id :
    (replacement (SharesPieces.refl C)).Induces n 0 LinearMap.id (GradedMap.id n D) :=
  DiagramMatching.induces_id (L := replacement (SharesPieces.refl C))

/-- It is pure. -/
theorem isPureMap_id : IsPureMap n 0 (SharesPieces.refl C) LinearMap.id :=
  ⟨by rw [sub_self]; exact (C.isHomotopyEquivalence_id n).1,
    TangleEmbedding.isPure_id (innerTangle (SharesPieces.refl C)).source⟩

end LinkHomology.KhovanovRozansky.DiscCut

namespace OuterPicture.ListedSection

open BarNatan LinkHomology LinkHomology.KhovanovRozansky

variable {n m : ℕ} {P : OuterPicture m} {l : P.Listing} {c : ℝ × ℝ} {r ρ : ℝ} {W : DrawnDiagram}
  (S S' : P.ListedSection l c r ρ W)

/-- Two cuts of one drawing along an outer picture with crossings for holes are joined by an
equivalence relative to the outside of the disc that is pure and induces the identity up to a
factor. -/
theorem exists_isHomotopyEquivalence_renumbered (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) :
    ∃ f, (DiscCut.replacement (S.sharesPieces_discCut S')).IsHomotopyEquivalence n 0 f ∧
      DiscCut.IsPureMap n 0 (S.sharesPieces_discCut S') f ∧
      ∃ χ, (DiscCut.replacement (S.sharesPieces_discCut S')).Induces n 0 f χ ∧
        χ.upToFactor = (GradedMap.id n W.diagram).upToFactor := by
  choose σ τ hpoint hends hinner hsign hσ using fun i : Fin (1 + P.numHoles) =>
    (S.fits.parts S.filling (P.discFirst i)).isFilling.exists_renumbering
      (S'.fits.parts S'.filling (P.discFirst i)).isFilling
  have hone : ∀ j : Fin (P.numHoles + 1), j ≠ 0 →
      (S.fits.parts S.filling j).code.numCrossings = 1 ∧
        (S.fits.parts S.filling j).code.numFreeCircles = 0 :=
    Fin.cases (fun h => (h rfl).elim) fun i _ => by
      obtain ⟨Q, hQ⟩ := hcr i
      rcases (S.fits.isFilling i).refines with ⟨_, _, hH, -⟩ | ⟨hk, h0⟩
      · simp [hQ] at hH
      · exact ⟨hk.eq_one, h0⟩
  have hout : ∀ x : Fin P.numHoles, P.discFirst (Fin.natAdd 1 x) ≠ 0 := fun x => by
    rw [P.discFirst_natAdd]
    exact Fin.succ_ne_zero x
  let h := S.sharesPieces_discCut S'
  let C : ∀ i, Marking.CodeMatch (S.discCut.tangle i) (S'.discCut.tangle i) := fun i =>
    ⟨σ i, τ i, hsign i, (h.isInward_tangle_eq i).symm, fun x => by
      simpa [UnorientedVirtualTangleDiagram.renumberPlace] using! hσ i x⟩
  have hν : S.discCut.pieceMarkings = fun i => Marking.minimal (S.discCut.tangle i) :=
    funext fun i => by
      induction i using Fin.addCases with
      | left z => obtain rfl : z = 0 := Subsingleton.elim _ _; exact atDisc_disc _ _
      | right x => exact atDisc_outside _ _ x
  have hν' : S'.discCut.pieceMarkings =
      fun i => (C i).marking (Marking.minimal (S.discCut.tangle i)) :=
    funext fun i => by
      rw [Marking.CodeMatch.marking_minimal]
      induction i using Fin.addCases with
      | left z => obtain rfl : z = 0 := Subsingleton.elim _ _; exact atDisc_disc _ _
      | right x => exact atDisc_outside _ _ x
  let Rl : W.diagram.Relabelling W.diagram :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  obtain ⟨φ, hφ, -⟩ := exists_isStepMap_relabel n Rl
  obtain ⟨f, hf, hind⟩ :=
    W.drawing.exists_isHomotopyEquivalence_of_renumbered W.drawing S.discCut.filling
      S'.discCut.filling h.isInward_tangle_eq C hν hν'
      (M := DiscCut.pieceMatchings h) (fun i => by
        induction i using Fin.addCases with
        | left z =>
          obtain rfl : z = 0 := Subsingleton.elim _ _
          rw [DiscCut.pieceMatchings, atDisc_disc]
          exact MarkingMatching.cast_bot_le (atDisc_disc _ _) (atDisc_disc _ _) _ _
        | right x =>
          rw [DiscCut.pieceMatchings, atDisc_outside]
          obtain ⟨h₁, h₀⟩ := hone _ (hout x)
          have : Subsingleton (Fin (S.discCut.tangle (Fin.natAdd 1 x)).numCrossings) := by
            show Subsingleton (Fin (S.fits.parts S.filling _).code.numCrossings)
            rw [h₁]
            infer_instance
          have : IsEmpty (Fin (S.discCut.tangle (Fin.natAdd 1 x)).numFreeCircles) := by
            show IsEmpty (Fin (S.fits.parts S.filling _).code.numFreeCircles)
            rw [h₀]
            infer_instance
          exact MarkingMatching.cast_minimal_le (C _) _ (atDisc_outside _ _ x)
            (atDisc_outside _ _ x) _ _)
      (ψ := Homeomorph.refl _) (hole := fun i => P.lists (P.discFirst i))
      (inner := fun i => (S.fits.parts S.filling (P.discFirst i)).circle)
      (inner' := fun i => (S'.fits.parts S'.filling (P.discFirst i)).circle)
      (circle := fun q => P.circle (l.reindexing.free q))
      (ends := fun i => (S.fits.parts S.filling (P.discFirst i)).ends)
      (ends' := fun i => (S'.fits.parts S'.filling (P.discFirst i)).ends)
      (fun i q => by simpa using! hinner i q)
      (fun i j => by
        obtain ⟨u, v, huv⟩ := S.fits.isPiece.exists_curve_eq (.inl ⟨P.discFirst i, j⟩)
        exact ⟨u, v, huv⟩)
      (fun x hx => hx) S.circleSet_cut (fun z => by simpa using! S'.circleSet_cut z)
      (Rl := Rl) (fun f => by simp [Rl])
      (fun i x => W.drawing.crossingPoint_injective ((S.crossingPoint_cut i x).trans
        ((hpoint i x).symm.trans (S'.crossingPoint_cut i _).symm)))
      S.discCut.filling.circleMarks_pos S'.discCut.filling.circleMarks_pos hφ
  obtain ⟨q, hq, rfl⟩ := IsStepMap.exists_eq_smul_id rfl rfl hφ
  exact ⟨f, hf, ⟨by rw [sub_self]; exact hf.1, hind.1 (DiscCut.innerTangle h)⟩, _, hind.2,
      (GradedMap.upToFactor_eq_iff.2 ⟨q, hq, rfl⟩).symm⟩

end OuterPicture.ListedSection

end Canon

end

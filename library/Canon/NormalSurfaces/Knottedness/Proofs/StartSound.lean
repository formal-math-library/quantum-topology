import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.RelabelVertices
import Canon.NormalSurfaces.Knottedness.Proofs.TubeNodup
import Canon.NormalSurfaces.Knottedness.Proofs.StartExterior
import Canon.NormalSurfaces.Knottedness.Proofs.StartProgram
import Canon.NormalSurfaces.Knottedness.Proofs.TubeListing
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.OfDiagram
import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Triangulation

/-!
# The start is sound

The first stage computed from the code of a knot diagram is the first stage of the tetrahedra of a
triangulation of the exterior of the knot, in some orientation, so it is useful for the
fundamental group only if the diagram is knotted.

## Main results

* `NormalSurfaces.Knottedness.startProgram_sound`.
-/

namespace NormalSurfaces.Knottedness

open Canon Diagram

/-- For an unknotted planar knot diagram no start is useful for the fundamental group. -/
theorem not_isPiUseful_of_startProgram {D : UnorientedDiagram} (hD : D.IsPlanar)
    (hu : D.IsUnknotted) {v : List ℕ}
    (h : IsStageData (StageList.vertices
      (StageList.oriented (RunTube.tetrahedra D.layoutRuns) v))) : ¬ h.start.IsPiUseful := by
  obtain ⟨hk, L, hL, hLu⟩ := hu
  obtain ⟨f, hf, hfs, hfd, hfK⟩ := Knot.exists_isSmoothTube ⟨L, hL.numComponents_eq.symm.trans hk⟩
  let σ : SolidTorus → SphereThree := fun p => f (p.1, p.2)
  have hσ : IsSmoothTube σ := ⟨f, hf, hfs, hfd, fun _ => rfl⟩
  have hσK : tubeCore σ = L.sphereImage :=
    (congrArg Set.range (funext fun _ => rfl)).trans hfK
  have hunknot : IsUnknotInSphere (tubeCore σ) := by
    rw [hσK, IsUnknotInSphere,
      ← (Knot.sphereImage_unknot : (Link.unlink 1).sphereImage = standardCircle)]
    exact hLu.areAmbientIsotopic_sphereImage.symm
  have hspec := (UnorientedDiagram.layoutRuns_spec hD).2
  obtain ⟨T, hT, -⟩ := RunTube.exists_triangulation_exterior (R := D.layoutRuns)
    (fun r hr => (hspec r hr).1) fun r hr => (hspec r hr).2
  obtain ⟨e⟩ := hL.nonempty_homeomorph_exterior_layoutRuns hD hk hσ hσK
  let T' : Triangulation (knotExterior σ) := { T with homeo := T.homeo.trans e }
  have hts := fun t (ht : t ∈ RunTube.tetrahedra D.layoutRuns) => RunTube.tetrahedra_increasing ht
  obtain ⟨w, hw, hiff⟩ := exists_isListing_oriented T' (K := RunTube.poleVertex D.layoutRuns + 1)
    (ts := RunTube.tetrahedra D.layoutRuns) hT (fun t ht => (hts t ht).1)
    (fun t ht => (hts t ht).2.1) (fun t ht => (hts t ht).2.2)
    (RunTubeList.nodup_tetrahedra _) v
  have h' := h.relabel hiff
  rw [← IsStageData.start_relabel hiff h h']
  exact h'.not_isPiUseful_start_of_isUnknotInSphere (τ := σ) ⟨f, hf, fun _ => rfl⟩ hunknot T' hw

/-- **The start is sound**: what it makes of the code of a knot diagram is the table of a sound
stage that is useful for the fundamental group only if the diagram is knotted. -/
theorem startProgram_sound (D : PD) (v : List ℕ) (t : DartTable)
    (h : startProgram D.toUnoriented.code v = some t) :
    ∃ C : PatternedComplex, C.table = t ∧ C.IsSoundStage ∧
      (C.IsPiUseful → ¬ D.IsUnknotted) := by
  obtain ⟨hstage, rfl⟩ := startProgram_eq_some_iff.1 h
  refine ⟨_, rfl, hstage.isSoundStage_start, fun hC hu => ?_⟩
  clear h
  revert hstage hC
  rw [Canon.Complexity.runsIn_code]
  exact fun hstage hC =>
    not_isPiUseful_of_startProgram D.isPlanar_toUnoriented (PD.isUnknotted_iff_toUnoriented.1 hu)
      hstage hC

end NormalSurfaces.Knottedness

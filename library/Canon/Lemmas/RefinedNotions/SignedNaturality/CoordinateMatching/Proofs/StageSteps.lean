/-
Diagrams of one manifold have the same homology for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerApplications.Signs.DiagramCoordinates
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Stages
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.CircleSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.Bends
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.Fingers
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.LowerSlides
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.Slides

/-!
# Coordinate systems along a chain of stages

Two strongly admissible diagrams of one manifold are joined by a chain of stages one move apart.
Each move matches the homology `HF⁻` over the integers for coordinate systems of orientations, so
the two diagrams have isomorphic homology for these systems (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Theorem 11.1).

## Main results

* `RefinedNotions.SignedNaturality.coordinateMatched_of_isStrongStep`: one move.
* `RefinedNotions.SignedNaturality.exists_integralHomology_equiv`: two diagrams.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerAnalysis.FlavourLevels
open FarFloer.Signs FloerTheory
open FloerTheory.AbsoluteGrading (exists_diffeomorph_isImageSet_spinSet)
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : Canon.ClosedOrientedManifold 3} {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- Two stages whose diagrams are matched for coordinate systems on the generators of a
structure. -/
abbrev AreCoordinateMatched (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A B : Stage M) :
    Prop :=
  CoordinateMatched .minus A.diagram B.diagram (A.spinSet s) (B.spinSet s)

variable [ConnectedSpace M.carrier] {A B : Stage M}

/-- The generators of a strongly admissible structure of a stage have a strong antichain. -/
theorem hasStrongDomainAntichain_spinSet {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    (hA : A.IsAdmissibleFor o .minus s) : HasStrongDomainAntichain A.diagram (A.spinSet s) :=
  (admitsFlavour_spinSet hA).resolve_right fun h => not_bddBelow_Iio 0 h.2

/-- **Isotopic circles** of one stage. -/
theorem coordinateMatched_of_isotopic {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
    (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o .minus s)
    (hg' : g'.stage.IsAdmissibleFor o .minus s)
    (Ha : IsSmoothCircleIsotopy (range C.diagram.w) a a')
    (Hb : IsSmoothCircleIsotopy (range C.diagram.w) b b') :
    AreCoordinateMatched s g.stage g'.stage :=
  (isIsotopyRelation_of_fingers (o := o) (f := .minus) (s := s)
    (R := fun a b a' b' => ∀ (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      AreCoordinateMatched s g.stage g'.stage) hg.1
    (fun _ _ _ _ h g' g => (h g g').symm)
    (fun _ _ _ _ _ _ _ g₂ _ _ _ _ h h' g g'' =>
      (h g g₂).trans (h' g₂ g'') (g₂.stage.k_eq_one ▸ one_pos))
    (fun _ _ _ _ g g' Φ hg _ hΦ ha hb _ _ => coordinateMatched_of_isPointedDiffeomorphism (Φ 1)
      (isPointedDiffeomorphism_of_carries g g' hΦ ha hb) C.k_eq_one
      (isImageSet_spinSet_of_carries (A := C) hg.1 g g' hΦ ha hb)
      (Stage.isClassClosed_spinSet hg.1 s) (hasStrongDomainAntichain_spinSet hg))
    (isGuardedFingerInvariant_coordinateMatched hg.1)).of_isotopic g g' hg hg' Ha Hb g g'

/-- **One move** between strongly admissible stages matches their diagrams for coordinate
systems. -/
theorem coordinateMatched_of_isStrongStep
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .minus s)
    (hB : B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .minus s)
    (h : Stage.IsStrongStep (_root_.Manifold.Orientation.ofOther M.orientation) s A B) :
    AreCoordinateMatched s A B := by
  have hcarried {A B : Stage M}
      (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .minus s)
      (h : Stage.IsCarried A B) : AreCoordinateMatched s A B := by
    obtain ⟨φ, hφ, himg⟩ := h.exists_isImageSet_spinSet
    exact coordinateMatched_of_isPointedDiffeomorphism φ hφ A.k_eq_one (himg s)
      (Stage.isClassClosed_spinSet hA.1 s) (hasStrongDomainAntichain_spinSet hA)
  have hone {A B : Stage M}
      (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .minus s)
      (hB : B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .minus s)
      (h : Stage.IsStrongElementaryStep (_root_.Manifold.Orientation.ofOther M.orientation) s A B) :
      AreCoordinateMatched s A B := by
    rcases h with hc | hc | hc
    · exact hcarried hA hc
    · exact rel_of_isCircleStep .symm (fun {_ B _} _ _ h h' => h.trans h' (B.k_eq_one ▸ one_pos))
        (fun hA _ hside e hmap he => hcarried hA ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞,
          realDiffeomorph e, .refl, he, (image_id _).trans hside.symm, hmap⟩)
        coordinateMatched_of_isotopic
        (fun C _ _ _ _ g g' hg hg' => coordinateMatched_of_isSmoothHandleslide
          (coordinateMatched_of_isotopic C) g g' hg hg')
        (fun C _ _ _ _ g g' hg hg' => coordinateMatched_of_isSmoothHandleslide_lower
          (coordinateMatched_of_isotopic C) g g' hg hg') hA hB hc
    · exact coordinateMatched_of_isBendStep hc.1 hA.1 hc.2.1.2.1
        (hasStrongDomainAntichain_spinSet hA) (hasStrongDomainAntichain_spinSet hB) .minus
  exact h.elim (hone hA hB) fun h => (hone hB hA h).symm

variable {D D' : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}

/-- A diagram is matched with the stage under it. -/
theorem coordinateMatched_of_isDiagramOverStage (h : IsDiagramOverStage D A)
    (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissibleFor .minus s) :
    CoordinateMatched .minus (pointed D hd) A.diagram (D.spinGenerators s) (A.spinSet s) := by
  obtain ⟨φ, hφ, himg⟩ := exists_diffeomorph_isImageSet_spinSet (s := s) h hd
  exact coordinateMatched_of_isPointedDiffeomorphism φ hφ rfl himg
    (isClassClosed_spinGenerators hd s)
    ((admitsFlavour_pointed hD hd).resolve_right fun h => not_bddBelow_Iio 0 h.2)

/-- Two diagrams are matched. -/
theorem coordinateMatched_diagrams (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (hD : D.IsAdmissibleFor .minus s) (hD' : D'.IsAdmissibleFor .minus s) :
    CoordinateMatched .minus (pointed D hd) (pointed D' hd') (D.spinGenerators s)
      (D'.spinGenerators s) := by
  suffices key : ∀ E : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation),
      Relation.ReflTransGen (IsStageStep M .minus s) D E → ∀ he : 0 < E.genus + 1 - 1,
        CoordinateMatched .minus (pointed D hd) (pointed E he) (D.spinGenerators s)
          (E.spinGenerators s) from
    key D' (reflTransGen_isStageStep (by omega) (by omega) hD hD') hd'
  have hk (A : Stage M) : 0 < A.diagram.k := A.k_eq_one ▸ one_pos
  intro E hE
  induction hE with
  | refl =>
    obtain ⟨A, -, hA, -⟩ := exists_stage_isDiagramOverStage D (by omega)
    have h := coordinateMatched_of_isDiagramOverStage hA hd hD
    exact fun _ => h.trans h.symm (hk A)
  | @tail E E' _ hstep ih =>
    intro he
    obtain ⟨hEa, hE'a, A, B, hA, hB, hAB⟩ := hstep
    have hdE : 0 < E.genus + 1 - 1 := by have := hA.genus_pos; omega
    exact (ih hdE).trans ((coordinateMatched_of_isDiagramOverStage hA hdE hEa).trans
      ((coordinateMatched_of_isStrongStep ((hA.isAdmissibleFor_iff hA.isSide).1 hEa)
        ((hB.isAdmissibleFor_iff hB.isSide).1 hE'a) hAB).trans
          (coordinateMatched_of_isDiagramOverStage hB he hE'a).symm (hk B)) (hk A)) one_pos

omit [ConnectedSpace M.carrier] in
/-- **Coordinate systems of two diagrams** of one manifold, strongly admissible for a structure,
have isomorphic homology over the integers at generic paths. -/
theorem exists_integralHomology_equiv {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {D D' : AnalyticDiagram o} (hg : 0 < D.genus)
    (hg' : 0 < D'.genus) (hD : D.IsAdmissibleFor .minus t) (hD' : D'.IsAdmissibleFor .minus t)
    {c : D.Orientations} {c' : D'.Orientations} (hc : IsCoordinateOrientation c)
    (hc' : IsCoordinateOrientation c') :
    ∃ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop), D.HoldsForGenericPath P ∧
      D'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' →
        Nonempty (D.integralHomology c J .minus (D.spinGenerators t) ≃ₗ[ℤ[X]]
          D'.integralHomology c' J' .minus (D'.spinGenerators t)) := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  obtain ⟨os, hos, rfl⟩ := hc
  obtain ⟨os', hos', rfl⟩ := hc'
  let N : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace N.carrier := inferInstanceAs (ConnectedSpace Y)
  obtain ⟨G, G', hG, hG', e⟩ := coordinateMatched_diagrams (M := N) hd hd' hD hD' os os' hos hos'
    (AnalyticBridge.data D hd) (AnalyticBridge.data D' hd')
  refine ⟨_, _, AnalyticDiagram.holdsForGenericPath_and
      (AnalyticBridge.holdsForGenericPath_of_data D hd hG)
      (AnalyticBridge.holdsForGenericPath_isRegular D hd), AnalyticDiagram.holdsForGenericPath_and
      (AnalyticBridge.holdsForGenericPath_of_data D' hd' hG')
      (AnalyticBridge.holdsForGenericPath_isRegular D' hd'), fun J J' hJ hJ' => ?_⟩
  have h := integralHomology_eq_tamedCount (f := .minus)
    (restrictPaths os fun _ h => D.isTamedPath h) os (fun _ _ _ _ _ _ _ _ _ => rfl) hJ.2
    (admitsFlavour_pointed hD hd).hasDomainAntichain
  have h' := integralHomology_eq_tamedCount (f := .minus)
    (restrictPaths os' fun _ h => D'.isTamedPath h) os' (fun _ _ _ _ _ _ _ _ _ => rfl) hJ'.2
    (admitsFlavour_pointed hD' hd').hasDomainAntichain
  exact (congrArg₂ (fun A B : ModuleCat.{0} ℤ[X] => Nonempty (A ≃ₗ[ℤ[X]] B)) h h').mpr
    (e J J' hJ.1 hJ'.1 (0 : Fin 1) (0 : Fin 1))

end RefinedNotions.SignedNaturality

end

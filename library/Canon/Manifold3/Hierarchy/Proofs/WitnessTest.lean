/-
The witness test is exact, and what passes it is a stage of the hierarchy.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CutPoints
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides
import Canon.Manifold3.Hierarchy.Proofs.StageSound
import Canon.Manifold3.Hierarchy.Proofs.StageStep
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CompressingDisc
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CutSides
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.FlatDiscs
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.PieceTorsion
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Test
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Transfer
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.WitnessFaces

/-!
# The witness test decides the step of a stage

Coordinates that pass the test give, on an irreducible orientable manifold without involutions
in its fundamental groups, a recorded witness surface, and the cut list is again such a
manifold, the given one cut along the surface. The coordinates of every connected flat witness
surface pass.

## Main results

* `NormalSurfaces.Haken.Hierarchy.stage_of_witnessTest`, `isExactTest_witnessTest`.
-/

open Set Function Topology Metric NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- The data of a stage: the cut, the sides and how the test reads them. -/
theorem exists_stageSides {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V y ν)
    (hconn : IsConnected (flatSet V y)) :
    IsTetrahedronList (cutList d (coordinateList y)) ∧
      Canon.IsOrientableManifold 3 (tetrahedraSpace (cutList d (coordinateList y))) ∧
      TopManifold.IsProperSubmanifold 3 2 (flatSet V y) ∧ IsTwoSided (flatSet V y) ∧
      IsRecordedIn d (recordList d (coordinateList y)) (flatSet V y) ∧
      ∃ C : Canon.TwoSidedCut (tetrahedraSpace d), C.surface = flatSet V y ∧
        IsCutAlong C.surface (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ ∧
        ∃ h : tetrahedraSpace (cutList d (coordinateList y)) ≃ₜ
            ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ,
          (hasNoExactPiece (oldSides (cutList d (coordinateList y))
              (cutBoundaryPairs d (coordinateList y))) true = true ↔
            ∀ p : ↥(Canon.manifoldBoundary 3 (tetrahedraSpace d) \
              C.collar '' (univ ×ˢ Ioo (-1) 1)),
              IsEmpty (connectedComponent p ≃ₜ closedBall (0 : ℂ) 1)) ∧
          (hasNoExactPiece (newSides (cutList d (coordinateList y))
              (cutBoundaryPairs d (coordinateList y))) false = true ↔
            IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          (Subtype.val ⁻¹' avoidedLines ((cutList d (coordinateList y)).1 + 1)
              (cutBoundaryPairs d (coordinateList y)) ⊆
            Canon.manifoldBoundary 3 (tetrahedraSpace (cutList d (coordinateList y)))) ∧
          (∀ p : tetrahedraSpace (cutList d (coordinateList y)),
            (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ∈ avoidedLines _
              (cutBoundaryPairs d (coordinateList y)) →
            (h p : tetrahedraSpace d) ∈ Canon.manifoldBoundary 3 (tetrahedraSpace d)) ∧
          (Manifold3.IsPi1Injective {q : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ |
              (q : tetrahedraSpace d) ∈ C.collar '' (univ ×ˢ {-1, 1}) \
                Canon.manifoldBoundary 3 (tetrahedraSpace d)} →
            Manifold3.IsPi1Injective (openRim (cutList d (coordinateList y))
              (cutBoundaryPairs d (coordinateList y)))) := by
  obtain ⟨hcl, hcX, hS, h2, hrec, C, hCS, hcut, hCZ⟩ := exists_flatStage hd hX hV hy hν
  obtain ⟨h, hold, hnew, hz, -, havoid, hinj⟩ := exists_cutSides hX hV hy hcX C
    (hCS ▸ hS) hCZ
  have := hX.1.t2Space
  have := compactSpace_tetrahedraSpace (d := d)
  refine ⟨hcl, hcX, hS, h2, hrec, C, hCS, hcut, h, ?_, ?_, hz, havoid, hinj⟩
  · exact (hasNoExactPiece_iff_of_sides
      (B := Canon.manifoldBoundary 3 (tetrahedraSpace d) \ C.collar '' (univ ×ˢ Ioo (-1) 1))
      (fun u hu => (List.mem_filter.1 hu).1) (fun _ hp => hp.2) h
      (fun p => (hold p).trans ⟨fun hp => ⟨hp, (h p).2⟩, And.left⟩)
      (isTopologicalManifoldWithBoundary_boundary_compl hX C (hCS ▸ hS))).1
  · have hdis : C.collar '' (univ ×ˢ {-1, 1}) ⊆ (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ := by
      rintro _ ⟨⟨s, σ⟩, ⟨-, hσ⟩, rfl⟩
      rw [mem_compl_iff, C.isOpenEmbedding.injective.mem_set_image]
      rcases hσ with rfl | rfl <;> simp
    exact (hasNoExactPiece_iff_of_sides (fun u hu => (List.mem_filter.1 hu).1) hdis h hnew
      (isTopologicalManifoldWithBoundary_faces C (hCS ▸ hS))).2.trans
        (forall_isEmpty_component_faces_iff C (hCS ▸ hconn))

/-- **The test is sound.** -/
theorem stage_of_witnessTest (d : ℕ × List (List ℕ)) (l : List ℕ) (hd : IsTetrahedronList d)
    (hP : Canon.IsOrientableManifold 3 (tetrahedraSpace d) ∧
      Manifold3.IsIrreducible (tetrahedraSpace d) ∧
      ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x), g * g = 1 → g = 1)
    (ht : witnessTest d l = true) :
    IsTetrahedronList (cutList d l) ∧
      (Canon.IsOrientableManifold 3 (tetrahedraSpace (cutList d l)) ∧
        Manifold3.IsIrreducible (tetrahedraSpace (cutList d l)) ∧
        ∀ (x : tetrahedraSpace (cutList d l))
          (g : FundamentalGroup (tetrahedraSpace (cutList d l)) x), g * g = 1 → g = 1) ∧
      ((cutPoints d l).length = (cutList d l).1 + 1 ∧
        ∀ a ∈ cutPoints d l, a.length = d.1 + 1 ∧ 0 < a.sum) ∧
      ∃ S Z : Set (tetrahedraSpace d), IsTopologicalHaken.IsWitness S ∧
        IsRecordedIn d (recordList d l) S ∧ IsCutAlong S Z ∧
          ∃ f : tetrahedraSpace (cutList d l) ≃ₜ Z, ∀ x,
            ((f x : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) =
              pointMap d.1 (cutPoints d l) (cutList d l).1 x := by
  simp only [witnessTest, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hnum, hside, hconn⟩, ⟨hold, hnew⟩, hrim⟩ := ht
  obtain ⟨hX, hirr, hno⟩ := hP
  obtain ⟨V, hV, -⟩ := exists_cornerLabels hd
  obtain ⟨y, rfl⟩ := exists_coordinateList_eq (l := l) (n := (tetraList d).length) (by
    simp only [isNumberList, Bool.and_eq_true, decide_eq_true_iff] at hnum
    exact hnum.1)
  have hy := (isNumberList_coordinateList_iff hd hV).1 hnum
  obtain ⟨ν, hν⟩ := (hasEdgeSides_iff hV hy).1 hside
  have hconn' := (isConnectedFlat_iff hV hy hd).1 hconn
  obtain ⟨hcl, hcX, hS, -, hrec, C, hCS, hcut, h, hold', hnew', hz, havoid, -⟩ :=
    exists_stageSides hd hX hV hy hν hconn'
  have := compactSpace_tetrahedraSpace (d := d)
  have hconnC : IsConnected C.surface := hCS ▸ hconn'
  have hsph := hnew'.1 hnew
  have hnoZ := eq_one_of_mul_self_band_compl hX hirr hno C hconnC (hCS ▸ hS) hsph
  have hnoc := eq_one_of_mul_self_of_homeomorph h hnoZ
  have hw : IsTopologicalHaken.IsWitness C.surface := by
    refine isWitness_of_loops hX C hconnC (hCS ▸ hS) hsph (hold'.1 hold)
      fun γ hγ hne hnull => ?_
    have hb : ∀ p, p ∈ Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ →
        h.symm p ∈ Canon.manifoldBoundary 3 (tetrahedraSpace (cutList d (coordinateList y))) :=
      fun p hp => (Canon.image_manifoldBoundary h.symm).subset ⟨p, hp, rfl⟩
    have hb' : ∀ q, q ∈ Canon.manifoldBoundary 3 (tetrahedraSpace (cutList d (coordinateList y))) →
        h q ∈ Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ :=
      fun q hq => (Canon.image_manifoldBoundary h).subset ⟨q, hq, rfl⟩
    let i : C(Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ,
        Canon.manifoldBoundary 3 (tetrahedraSpace (cutList d (coordinateList y)))) :=
      ⟨fun p => ⟨h.symm p.1, hb _ p.2⟩,
        (h.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let i' : C(Canon.manifoldBoundary 3 (tetrahedraSpace (cutList d (coordinateList y))),
        Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) :=
      ⟨fun p => ⟨h p.1, hb' _ p.2⟩, (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine not_nullhomotopic_of_forall_isPassingRim hcl hcX hnoc hz hrim (γ := i.comp γ)
      (fun t ht => (hγ t).2 ?_) (fun hn => hne ?_)
      (hnull.comp_right ⟨h.symm, h.symm.continuous⟩)
    · simpa [i] using havoid _ ht
    · have := hn.comp_right i'
      rwa [show i'.comp (i.comp γ) = γ from ContinuousMap.ext fun t =>
        Subtype.ext (h.apply_symm_apply (γ t).1)] at this
  have hirrZ := isIrreducible_of_isCutAlong hX hirr hconnC hw hcut
  obtain ⟨-, -, -, -, -, C₀, hC₀, hcut₀, hC₀Z⟩ := exists_flatStage hd hX hV hy hν
  obtain ⟨f, hf⟩ := exists_homeomorph_cutPoints hV hy
  let E := (IsEmbedding.subtypeVal.homeomorphImage (C₀.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ).trans
    (Homeomorph.setCongr hC₀Z)
  exact ⟨hcl, ⟨hcX, hirrZ.of_isOpenEmbedding_of_isClosed_range h.isOpenEmbedding
      h.isClosedEmbedding.isClosed_range, hnoc⟩,
    length_cutPoints hV, _, _, hCS ▸ hw, hrec, hC₀ ▸ hcut₀, f.trans E.symm,
    fun x => (congrArg Subtype.val (E.apply_symm_apply (f x))).trans (hf x)⟩

/-- **The test is exact.** -/
theorem isExactTest_witnessTest : IsExactTest witnessTest := by
  rintro d _ ⟨hd, hX, hirr, V, y, S, hV, hy, rfl, hS, hw, hconn⟩
  obtain rfl : S = flatSet V y := by
    ext p
    rw [← Subtype.val_injective.mem_set_image, hS]
    simp only [mem_iUnion, Set.mem_image]
    rfl
  obtain ⟨ν, hν⟩ := exists_isEdgeSideChoice_of_isTwoSided hd hV hy hw.2.1
  obtain ⟨hcl, hcX, -, -, -, C, hCS, -, h, hold, hnew, -, -, hinj⟩ :=
    exists_stageSides hd hX hV hy hν hconn
  have := compactSpace_tetrahedraSpace (d := d)
  obtain ⟨hfaces, hdisc⟩ := faces_of_isWitness hX hirr C (hCS ▸ hconn) (hCS ▸ hw)
  simp only [witnessTest, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨(isNumberList_coordinateList_iff hd hV).2 hy, (hasEdgeSides_iff hV hy).2 ⟨ν, hν⟩,
    (isConnectedFlat_iff hV hy hd).2 hconn⟩, ⟨hold.2 hdisc, hnew.2 ⟨fun φ => ?_⟩⟩,
    forall_isPassingRim_of_isPi1Injective hcl hcX (hinj hfaces)⟩
  obtain ⟨p, hp⟩ := hconn.nonempty
  refine hw.2.2.2.2.2.2.2.1 p hp ?_
  rw [hconn.isPreconnected.connectedComponentIn hp]
  exact ⟨(Homeomorph.setCongr hCS.symm).trans φ⟩

end NormalSurfaces.Haken.Hierarchy

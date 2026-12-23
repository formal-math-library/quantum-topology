/-
Shifted turned starts on the pieces of a cut, in the frames of the necks.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.RotationFlow
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.PieceOperator
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TurnedShift

/-!
# Turned starts in the frames of the necks

The pieces of a cut with necks come with frames which are rotations of the frames of the data.
Read in them, the segments from small shifts of the turned start to an adapted monopole keep a
gap, have no kernel at the ends, and their parity is the sign of the monopole.

## Main results

* `SeibergWitten.Cylinder.linearizationField_of_identification`: the part of order zero.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_turnedShift_pieceFrame`: the shifts.
* `SeibergWitten.TorsionSide.TorusCut.Neck.memLp_linearizationField_pieceFrame`,
  `SeibergWitten.TorsionSide.TorusCut.Neck.memLp_shiftedDefect_pieceFrame`: bounded terms.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion ENNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- **The part of order zero** agrees where the frames, the directions and the configurations
do. -/
theorem linearizationField_of_identification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
    {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
    {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}
    {j : OpenPartialHomeomorph N M} (hj : IsFrameIdentification e' e j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x))
    {c : M → ℍ[ℝ] × (Fin 3 → ℝ)} {c' : N → ℍ[ℝ] × (Fin 3 → ℝ)} {x : N} (hx : x ∈ j.source)
    (hc : c' x = c (j x)) :
    linearizationField he' u' c' x = linearizationField he u c (j x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [linearizationField, _root_.add_apply, baseAt_apply, hdir x hx, hc,
    linearizationSymbol_of_identification hj hu hdir hx]

end SeibergWitten.Cylinder

/-- A continuous field of maps which vanishes off a compact set is bounded. -/
private theorem memLp_of_eq_zero {X V W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [SecondCountableTopologyEither X (V →L[ℝ] W)]
    {F : X → V →L[ℝ] W} (hF : Continuous F) {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∉ K, F x = 0) : MemLp F ∞ μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine memLp_top_of_bound hF.aestronglyMeasurable (max C 0) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [h x hx]
    exact ContinuousLinearMap.opNorm_zero.trans_le (le_max_right _ _)

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) (h : C.IsMatched d r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))

/-- A turned defect is rotated with the frame. -/
private theorem turnedDefect_rotation (a : ι) (Q : (P a).OutwardField) (z : (P a).carrier)
    (p : TripleSpace) :
    defectTerm (N.isFrame_piece a) (direction (N.isFrame_piece a) ((d a).turnedField Q)) z
        (tripleConj (tripleRotation (frameMatrix (d a).isFrame (N.pieceFrame a) z)) p) =
      tripleConj (tripleRotation (frameMatrix (d a).isFrame (N.pieceFrame a) z))
        (defectTerm (d a).isFrame (direction (d a).isFrame ((d a).turnedField Q)) z p) := by
  have hA := N.frameMatrix_mul_transpose a
  have hq : direction (N.isFrame_piece a) ((d a).turnedField Q) = fun y =>
      frameMatrix (d a).isFrame (N.pieceFrame a) y *ᵥ
        direction (d a).isFrame ((d a).turnedField Q) y :=
    funext fun y => direction_eq_mulVec (d a).isFrame (N.isFrame_piece a) (hA y) _
  rw [hq, defectTerm_tripleRotation (N.isFrame_piece a) hA (N.det_frameMatrix a)
    ((d a).contMDiff_direction_turnedField Q)
    (fun y => dotProduct_direction_self (d a).isFrame _ ((d a).turnedField_ne_zero Q y))]

/-- A turned defect with a shift is rotated with the frame. -/
private theorem shiftedDefect_rotation (a : ι) (Q : (P a).OutwardField) (ε : ℝ)
    (z : (P a).carrier) (p : TripleSpace) :
    (defectTerm (N.isFrame_piece a) (direction (N.isFrame_piece a) ((d a).turnedField Q)) z +
        ε • tripleScale 4)
        (tripleConj (tripleRotation (frameMatrix (d a).isFrame (N.pieceFrame a) z)) p) =
      tripleConj (tripleRotation (frameMatrix (d a).isFrame (N.pieceFrame a) z))
        ((defectTerm (d a).isFrame (direction (d a).isFrame ((d a).turnedField Q)) z +
          ε • tripleScale 4) p) := by
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, tripleScale_tripleRotation,
    N.turnedDefect_rotation a Q]

/-- **The shifted defect of a piece is bounded** in the frame of the necks. -/
theorem memLp_shiftedDefect_pieceFrame (a : ι) (Q : (P a).OutwardField) (ε : ℝ) :
    MemLp (fun z => defectTerm (N.isFrame_piece a)
      (direction (N.isFrame_piece a) ((d a).turnedField Q)) z + ε • tripleScale 4) ∞
      (frameVolume (N.pieceFrame a)) := by
  refine memLp_add_smul_tripleScale ?_ ε
  set D := defectTerm (N.isFrame_piece a) (direction (N.isFrame_piece a) ((d a).turnedField Q))
  have hc : Continuous D :=
    continuous_const.clm_comp (continuous_const.clm_comp
      ((continuous_turnDefect (N.isFrame_piece a)
        (SeibergWitten.contMDiff_direction (N.isFrame_piece a) _
          ((d a).contMDiff_turnedField Q) ((d a).turnedField_ne_zero Q))).clm_comp
        continuous_const))
  refine memLp_of_eq_zero (V := TripleSpace) (W := TripleSpace) hc
    ((d a).isCompact_le (TorusManifold.PreData.turnDepth Q + 1)) fun z hz => ?_
  have hA := N.frameMatrix_mul_transpose a z
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  have key := N.turnedDefect_rotation a Q z
    (tripleEquiv (rotTriple (frameMatrix (d a).isFrame (N.pieceFrame a) z)ᵀ v))
  rw [(d a).defectTerm_turnedField_eq_zero Q (not_le.1 hz)] at key
  rw [_root_.zero_apply, map_zero] at key
  simpa [tripleConj_apply, tripleRotation_apply,
    rotTriple_rotTriple_of_mul_eq_one hA] using key

include h in
/-- **Parts of order zero bounded on the manifold with the middle tori removed** are bounded on
the pieces. -/
theorem memLp_linearizationField_pieceFrame [CompactSpace M.carrier]
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
    (a : ι) [Nonempty (P a).carrier] {v : (P a).Field}
    (hvu : ∀ z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) v z)
    {G : endPiece hU → C₇} (hG : MemLp (linearizationField hU.isLocalFrameOn_endFrame
      (fun y : endPiece hU => (u (y : M.carrier) : E₃)) G) ∞ (frameVolume (endFrame hU)))
    {G' : (P a).carrier → C₇}
    (hG' : ∀ z, G' z = G ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) :
    MemLp (linearizationField (N.isFrame_piece a) v G') ∞ (frameVolume (N.pieceFrame a)) := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
  have hkey : ∀ z, linearizationField (N.isFrame_piece a) v G' z =
      linearizationField hU.isLocalFrameOn_endFrame
        (fun y : endPiece hU => (u (y : M.carrier) : E₃)) G (j z) := fun z =>
    linearizationField_of_identification hid (hU.contMDiff_endField hu)
      (fun y _ => by rw [hU.direction_endFrame, hj, hvu]) (hsrc ▸ mem_univ z)
      (by rw [hG']; exact congrArg G (Subtype.ext (hj z).symm))
  have hind := (hid.memLp_indicator_comp (W := V₈ →L[ℝ] TripleSpace) hG).1
  refine MemLp.ae_eq (ε := V₈ →L[ℝ] TripleSpace) (ae_of_all _ fun z => ?_) hind
  rw [indicator_of_mem (hsrc ▸ mem_univ z), comp_apply, hkey]

include h hU in
/-- **The shifts of the turned start of a piece** in the frame of the necks. -/
theorem exists_turnedShift_pieceFrame [CompactSpace M.carrier] (a : ι) (Q : (P a).OutwardField)
    {v : (P a).Field} {f : (P a).carrier → C₇}
    (hv : IsEndField (d a).isFrame (d a).endField v)
    (hvd : ∀ z, 1 < (d a).exhaustion z →
      direction (d a).isFrame v z = direction (d a).isFrame (d a).endField z)
    (hmon : IsEndMonopole (d a).isFrame v ((d a).form v) (d a).reference f)
    (hflim : Tendsto f (comap (d a).exhaustion atTop)
      (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))) :
    ∃ (ε₀ : ℝ) (S : Set ℝ) (g : ℝ), 0 < ε₀ ∧ S.Countable ∧ 0 < g ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ → ε ∉ S →
        ∀ (hρ' : MemLp (linearizationField (N.isFrame_piece a) v
            (rotatedConfiguration (d a).isFrame (N.pieceFrame a) v
              (fun y => ((d a).turnedConfiguration Q y).1)
              (fun y => ((d a).turnedConfiguration Q y).2))) ∞ (frameVolume (N.pieceFrame a)))
          (hf' : MemLp (linearizationField (N.isFrame_piece a) v
            (rotatedConfiguration (d a).isFrame (N.pieceFrame a) v (fun y => (f y).1)
              (fun y => (f y).2))) ∞ (frameVolume (N.pieceFrame a)))
          (hA' : MemLp (fun z => defectTerm (N.isFrame_piece a)
            (direction (N.isFrame_piece a) ((d a).turnedField Q)) z + ε • tripleScale 4) ∞
            (frameVolume (N.pieceFrame a))),
          (∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl (N.isFrame_piece a))
            (perturbedSegment hρ' hf' hA' s) g) ∧
          Function.Injective (perturbedSegment hρ' hf' hA' 0) ∧
          Function.Injective (perturbedSegment hρ' hf' hA' 1) ∧
          (SpectralFlow.segmentFlow (tripleIncl (N.isFrame_piece a))
            (perturbedSegment hρ' hf' hA') 0 1).negOnePow = (d a).pieceSign Q v f := by
  have hlim : Tendsto (fun x => f x - (d a).reference x) (comap (d a).exhaustion atTop) (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.2 hflim).congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).comap (d a).exhaustion] with x hx
    rw [(d a).reference_eq hx, h.strength_eq a]
  obtain ⟨ε₀, S, g, hε₀, hS, hg, hshift⟩ :=
    (d a).toPreData.exists_turnedShift Q hv hvd hmon.contMDiff.continuous hlim
  refine ⟨ε₀, S, g, hε₀, hS, hg, fun ε hε hεS hρ' hf' hA' => ?_⟩
  have hρ := (d a).toPreData.memLp_top_linearizationField_of_tendsto hvd hv
    ((d a).continuous_turnedConfiguration Q) ((d a).tendsto_turnedConfiguration Q)
  have hf := (d a).toPreData.memLp_top_linearizationField_of_tendsto hvd hv
    hmon.contMDiff.continuous hflim
  obtain ⟨hgap, hinj, hpar⟩ := hshift ε hε hεS hρ hf
    (memLp_add_smul_tripleScale ((d a).memLp_defectTerm_turnedField Q) ε)
  obtain ⟨B, hB⟩ := (d a).exists_bound_structureFunction
  obtain ⟨B', hB'⟩ := N.exists_bound_structureFunction_pieceFrame h hU a
  obtain ⟨hrot, hflow⟩ := perturbedSegment_rotation (N.frameMatrix_mul_transpose a)
    (N.det_frameMatrix a) hB hB' ⟨hv.contMDiff, hv.ne_zero⟩ (N.shiftedDefect_rotation a Q ε)
    (fun _ => rfl) (fun _ => rfl) hρ hf _ hρ' hf' hA' hg hgap
  refine ⟨fun s hs => (hrot s hs).1, (hrot 0 (left_mem_Icc.2 zero_le_one)).2 hinj, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun J hJ => ?_
    rw [perturbedSegment, lineMap_apply_one] at hJ
    refine eq_zero_of_rotated_linearizationSymbol_eq_zero (d a).isFrame (N.isFrame_piece a)
      (N.frameMatrix_mul_transpose a) (N.det_frameMatrix a) hB hB' hv.contMDiff hv.ne_zero
      (c := f) (ae_of_all _ fun _ => rfl) ((d a).regular v f hv hmon) J ?_
    filter_upwards [coeFn_boundedLinearization hf' J,
      Lp.coeFn_zero TripleSpace 2 (frameVolume (N.pieceFrame a))] with x hx hx0
    rw [hJ, hx0] at hx
    exact tripleEquiv.injective (hx.symm.trans (map_zero _).symm)
  · rw [hflow]
    exact hpar

end SeibergWitten.TorsionSide.TorusCut.Neck

end

/-
The pieces of a cut in the stretched manifolds.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.SeibergWitten.Cylinder.NeckRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndPiece
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Neck

/-!
# The pieces in the stretched manifold

The collar of all seams of a cut manifold with necks can be stretched.  In the frame stretched by
a capped profile every piece, pushed, is identified with its image off a thin strip around the
middle tori, frame for frame.  So near the seams the frame of a piece is a turn of a flat frame.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.isCollar`: the collar.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_identification`: the identification.
* `SeibergWitten.TorsionSide.TorusCut.Neck.isTurningRegion_piece`: the ends of the pieces.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

omit N in
/-- A pushed point is off the middle tori. -/
theorem seamHeight_pushed_ne_zero (h : C.IsMatched d r) (a : ι) (z : (P a).carrier)
    (hz : C.pushed d a z ∈ C.seamRegion d 1) : C.seamHeight d (C.pushed d a z) ≠ 0 := fun h0 => by
  have hmem : C.pushed d a z ∈ ⋃ a, range (C.pushed d a) := mem_iUnion.2 ⟨a, mem_range_self z⟩
  rw [IsMatched.iUnion_range_pushed] at hmem
  exact hmem (h.mem_seamMiddle_iff.2 ⟨hz, h0⟩)

omit N in
/-- A point off the collar is a pushed point. -/
theorem exists_pushed_eq_of_notMem {x : M.carrier} (hx : x ∉ C.seamRegion d 1) :
    ∃ a z, C.pushed d a z = x := by
  have hm : x ∈ ⋃ a, range (C.pushed d a) := by
    rw [IsMatched.iUnion_range_pushed]
    exact fun hm => hx (seamMiddle_subset_seamRegion one_pos hm)
  obtain ⟨a, z, hz⟩ := mem_iUnion.1 hm
  exact ⟨a, z, hz⟩

/-- **The collar of all seams can be stretched.** -/
theorem isCollar (h : C.IsMatched d r) :
    IsCollar N.isFrame N.field (C.seamRegion d 1) (C.seamHeight d) where
  toIsRotatedFlatRegion := N.isRotatedFlatRegion
  contMDiffOn := h.contMDiffOn_seamHeight
  frameDeriv_eq _ hx := N.frameDeriv_seamHeight h hx
  isClosed_core := h.isClosed_seamRegion_inter (by norm_num)

/-- **A piece in the stretched manifold**, off a strip around the middle tori. -/
theorem exists_identification (h : C.IsMatched d r) (a : ι) [Nonempty (P a).carrier] {m : ℝ}
    (hm : 2 ≤ m) :
    ∃ j : OpenPartialHomeomorph (P a).carrier M.carrier, ⇑j = C.pushed d a ∧
      j.source = C.pushed d a ⁻¹'
        (C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ ∧
      IsFrameIdentification (N.pieceFrame a)
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame) j := by
  set S := C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Icc (-(1 / m)) (1 / m)
  have h1 : 1 / m < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hS : IsOpen (C.pushed d a ⁻¹' Sᶜ) :=
    (h.isClosed_seamRegion_inter h1).isOpen_compl.preimage (C.pushed d a).continuous
  have hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ (C.pushed d a) := (C.isLocalDiffeomorph_pushed d a).contMDiff
  set j₀ := (C.isOpenEmbedding_pushed d a).toOpenPartialHomeomorph (C.pushed d a)
  set j := j₀.restrOpen (C.pushed d a ⁻¹' Sᶜ) hS
  have hsrc : j.source = C.pushed d a ⁻¹' Sᶜ := by simp [j, j₀]
  refine ⟨j, rfl, hsrc, ⟨hφ.contMDiffOn, fun y hy => ?_, fun z hz i => ?_⟩⟩
  · exact (j.contMDiffAt_symm_of_bijective_mfderiv hy (by simp) (hφ _)
      (((C.isLocalDiffeomorph_pushed d a) _).mfderivToContinuousLinearEquiv
        (by simp)).bijective).contMDiffWithinAt
  · rw [hsrc] at hz
    refine (N.mfderiv_pushed a z i).trans ?_
    have he : neckScale (C.seamRegion d 1) (C.seamHeight d) endProfile (C.pushed d a z) =
        neckScale (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) (C.pushed d a z) := by
      by_cases hU : C.pushed d a z ∈ C.seamRegion d 1
      · rw [neckScale_of_mem hU, neckScale_of_mem hU, cappedProfile_eq (by linarith)]
        by_contra hc
        exact hz ⟨hU, abs_le.1 (not_le.1 hc).le⟩
      · simp [neckScale, indicator_of_notMem hU]
    show _ = stretchFactor (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) i
      (C.pushed d a z) • N.frame i (C.pushed d a z)
    simp only [stretchFactor, he]

omit N in
/-- Every point of a piece is off some strip. -/
theorem exists_notMem_strip (h : C.IsMatched d r) (a : ι) (z : (P a).carrier) :
    ∃ m : ℝ, 2 ≤ m ∧
      C.pushed d a z ∉ C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Icc (-(1 / m)) (1 / m) := by
  set t := C.seamHeight d (C.pushed d a z)
  by_cases hU : C.pushed d a z ∈ C.seamRegion d 1
  · have h0 : 0 < |t| := abs_pos.2 (seamHeight_pushed_ne_zero h a z hU)
    refine ⟨max 2 (2 / |t|), le_max_left _ _, fun hx => ?_⟩
    have h1 : |t| ≤ 1 / max 2 (2 / |t|) := abs_le.2 hx.2
    have h2 : 1 / max 2 (2 / |t|) ≤ |t| / 2 := by
      rw [← one_div_div 2 |t|]
      exact one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
    linarith
  · exact ⟨2, le_rfl, fun hx => hU hx.1⟩

/-- Every point of a piece has a neighbourhood identified with an open part of a stretched
manifold. -/
theorem exists_identification_at (h : C.IsMatched d r) (a : ι) (z : (P a).carrier) :
    ∃ (m : ℝ) (j : OpenPartialHomeomorph (P a).carrier M.carrier), 2 ≤ m ∧
      ⇑j = C.pushed d a ∧ z ∈ j.source ∧
      IsFrameIdentification (N.pieceFrame a)
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame) j := by
  obtain ⟨m, hm, hz⟩ := exists_notMem_strip h a z
  have : Nonempty (P a).carrier := ⟨z⟩
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_identification h a hm
  exact ⟨m, j, hm, hj, hsrc ▸ hz, hid⟩

/-- **The direction of the field is smooth** on the whole manifold. -/
theorem contMDiff_direction :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame N.field) := fun x => by
  by_cases hx : x ∈ C.seamRegion d 1
  · exact N.isRotatedFlatRegion.contMDiffOn_direction.contMDiffAt
      ((IsMatched.isOpen_seamRegion 1).mem_nhds hx)
  · obtain ⟨a, z, rfl⟩ := exists_pushed_eq_of_notMem hx
    refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff).1 ?_
    rw [show direction N.isFrame N.field ∘ C.pushed d a =
      direction (N.isFrame_piece a) (d a).endField from funext (N.direction_pushed a)]
    exact SeibergWitten.contMDiff_direction _ _ (d a).isEndField.contMDiff
      (d a).isEndField.ne_zero z

/-- It is everywhere a unit vector. -/
theorem sum_direction_sq (x : M.carrier) :
    ∑ i, direction N.isFrame N.field x i ^ 2 = 1 := by
  by_cases hx : x ∈ C.seamRegion d 1
  · exact N.isRotatedFlatRegion.sum_direction_sq x hx
  · obtain ⟨a, z, rfl⟩ := exists_pushed_eq_of_notMem hx
    rw [N.direction_pushed a z]
    exact sum_sq_direction _ _ ((d a).isEndField.ne_zero z)

/-- **The ends of a piece turn a flat frame**: the preimage of the collar. -/
theorem isTurningRegion_piece (h : C.IsMatched d r) (a : ι) :
    IsTurningRegion (N.isFrame_piece a) (d a).endField
      (C.pushed d a ⁻¹' C.seamRegion d 1) := by
  have hdir := N.contMDiff_direction
  have key : ∀ z ∈ C.pushed d a ⁻¹' C.seamRegion d 1, ∀ i k l,
      direction (N.isFrame_piece a) (d a).endField z 2 = 0 ∧
      turningForm (N.isFrame_piece a) (d a).endField 2 z = 0 ∧
      (i = 0 → k = 1 → structureFunction (N.isFrame_piece a) i k l z =
        turningForm (N.isFrame_piece a) (d a).endField l z) ∧
      ((i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 2) →
        structureFunction (N.isFrame_piece a) i k l z = 0) := by
    intro z hz i k l
    obtain ⟨m, j, hm, hj, hzj, hid⟩ := N.exists_identification_at h a z
    have hρ := isNeckProfile_cappedProfile m
    have hU := N.isCollar h
    set hes := hU.isLocalFrameOn_stretchFrame hρ
    have hds : direction hes N.field = direction N.isFrame N.field :=
      hU.direction_stretchFrame hρ
    have hdir' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction hes N.field) := by rwa [hds]
    have hT : IsTurningRegion hes N.field (C.seamRegion d 1) :=
      (hU.isRotatedFlatRegion_stretchFrame hρ).isTurningRegion hdir'
    have hjz : j z = C.pushed d a z := by rw [hj]
    have hdz : ∀ p, direction (N.isFrame_piece a) (d a).endField z p =
        direction hes N.field (j z) p := fun p => by
      rw [hjz, hds, N.direction_pushed]
    have hdd : ∀ p q, frameDeriv (N.pieceFrame a) p
        (fun y => direction (N.isFrame_piece a) (d a).endField y q) z =
          frameDeriv (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame)
            p (fun y => direction hes N.field y q) (j z) := fun p q => by
      rw [show (fun y => direction (N.isFrame_piece a) (d a).endField y q) =
        (fun y => direction hes N.field y q) ∘ j from funext fun y => by
          rw [comp_apply, hj, hds, N.direction_pushed]]
      exact hid.frameDeriv_comp hzj p
        ((contMDiff_pi_space.1 hdir' q).mdifferentiableAt (by simp))
    have ht : ∀ p, turningForm (N.isFrame_piece a) (d a).endField p z =
        turningForm hes N.field p (j z) := fun p => by
      simp only [turningForm, hdz, hdd]
    have hjU : j z ∈ C.seamRegion d 1 := hjz ▸ hz
    refine ⟨(hdz 2).trans (hT.direction_two _ hjU), (ht 2).trans (hT.turningForm_two _ hjU),
      fun hi hk => ?_, fun hik => ?_⟩
    · rw [hi, hk, hid.structureFunction_eq (he := hes) hzj, ht]
      exact hT.structureFunction_zero_one _ hjU l
    · rw [hid.structureFunction_eq (he := hes) hzj]
      rcases hik with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · rw [hi, hk]
        exact hT.structureFunction_zero_two _ hjU l
      · rw [hi, hk]
        exact hT.structureFunction_one_two _ hjU l
  exact ⟨(IsMatched.isOpen_seamRegion 1).preimage (C.pushed d a).continuous,
    fun z hz => (key z hz 0 0 0).1, fun z hz => (key z hz 0 0 0).2.1,
    fun z hz l => (key z hz 0 1 l).2.2.1 rfl rfl,
    fun z hz l => (key z hz 0 2 l).2.2.2 (Or.inl ⟨rfl, rfl⟩),
    fun z hz l => (key z hz 1 2 l).2.2.2 (Or.inr ⟨rfl, rfl⟩)⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end

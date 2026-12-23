/-
The linearised operator on the end piece at configurations from the pieces of a cut.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConstantSolution
import Canon.Lemmas.SeibergWitten.Cylinder.EndTransfer
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse
import Canon.Lemmas.SeibergWitten.FrameRotation.Bounds
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Identification
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData

/-!
# The operator on the piece with cylindrical ends of a cut manifold

The manifold without the middle tori of a cut is the disjoint union of the pieces, each in a
rotation of the frame of its datum.  Let a monopole with the field of the ends far out be given on
each piece, tending to the constant solution along the ends.  The configuration which they give on
the union in the rotated frames tends to the same constant, since far out the rotation does not
move the base gauge field.  By the regularity of the data its linearised operator has no kernel,
so on a compact manifold it is bounded below.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_compact_norm_sub_le`: the limit along the ends.
* `SeibergWitten.TorsionSide.TorusCut.Neck.eq_zero_of_linearizationSymbol_eq_zero`: the kernel.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_norm_le_boundedLinearization_endPiece`: the
  bound from below.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion ENNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) (h : C.IsMatched d r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))

include h in
/-- A pushed point lies in the piece with cylindrical ends. -/
theorem pushed_mem_endPiece (a : ι) (z : (P a).carrier) : C.pushed d a z ∈ endPiece hU :=
  hU.mem_endPiece.2 (seamHeight_pushed_ne_zero h a z)

include h in
/-- The piece with cylindrical ends consists of pushed points. -/
theorem exists_pushed_eq (x : endPiece hU) : ∃ a z, C.pushed d a z = (x : M.carrier) := by
  have hmem : (x : M.carrier) ∈ (C.seamMiddle d)ᶜ := fun hm =>
    hU.mem_endPiece.1 x.2 (h.mem_seamMiddle_iff.1 hm).1 (h.mem_seamMiddle_iff.1 hm).2
  rw [← IsMatched.iUnion_range_pushed] at hmem
  exact mem_iUnion.1 hmem

include h in
/-- **A piece is an open part of the piece with cylindrical ends**, in its rotated frame. -/
theorem exists_pieceIdentification (a : ι) [Nonempty (P a).carrier] :
    ∃ j : OpenPartialHomeomorph (P a).carrier (endPiece hU),
      (∀ z, (j z : M.carrier) = C.pushed d a z) ∧ j.source = univ ∧
      IsFrameIdentification (N.pieceFrame a) (endFrame hU) j := by
  set ψ : (P a).carrier → endPiece hU := fun z => ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩
  have hψc : Continuous ψ := (C.pushed d a).continuous.subtype_mk _
  have hψo : Topology.IsOpenEmbedding ψ :=
    .of_comp _ (endPiece hU).isOpen.isOpenEmbedding_subtypeVal
      (show Topology.IsOpenEmbedding (Subtype.val ∘ ψ) from C.isOpenEmbedding_pushed d a)
  have hsmooth : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := fun z => by
    refine contMDiffAt_iff_target.2 ⟨hψc.continuousAt, ?_⟩
    exact (contMDiffAt_iff_target.1
      ((C.isLocalDiffeomorph_pushed d a).contMDiff z)).2
  have hd : ∀ z, mfderiv (𝓡 3) (𝓡 3) ψ z = mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z := fun z => by
    have hc := mfderiv_comp z
      ((contMDiff_subtype_val (n := ∞) (I := 𝓡 3) (ψ z)).mdifferentiableAt (by simp))
      ((hsmooth z).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val] at hc
    exact hc.symm
  have hbij : ∀ z, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ z) := fun z => by
    rw [hd]
    exact ((C.isLocalDiffeomorph_pushed d a z).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨j, hj, hsrc, -, hid⟩ :=
    exists_identification_of_isOpenEmbedding (e := endFrame hU) hsmooth hψo hbij
  refine ⟨j, fun z => by rw [hj], hsrc, hid.contMDiffOn, hid.contMDiffOn_symm, fun z _ i => ?_⟩
  rw [hj, hd]
  exact N.mfderiv_pushed a z i

include h hU in
/-- **The frame of a piece has bounded structure functions**, those of the frame of the compact
manifold. -/
theorem exists_bound_structureFunction_pieceFrame [CompactSpace M.carrier] (a : ι) :
    ∃ B : ℝ, ∀ z i k l, |structureFunction (N.isFrame_piece a) i k l z| ≤ B := by
  have hc : Continuous fun x => ∑ i, ∑ k, ∑ l, |structureFunction N.isFrame i k l x| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => (contMDiff_structureFunction N.isFrame i k l).continuous.abs
  obtain ⟨B, hB⟩ := (isCompact_univ.image hc).bddAbove
  refine ⟨B, fun z i k l => ?_⟩
  have : Nonempty (P a).carrier := ⟨z⟩
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
  rw [hid.structureFunction_eq (he := hU.isLocalFrameOn_endFrame) (hsrc ▸ mem_univ z),
    hU.structureFunction_endFrame]
  refine le_trans ?_ (hB (mem_image_of_mem _ (mem_univ (j z : M.carrier))))
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ k))
  exact Finset.single_le_sum (f := fun l => |structureFunction N.isFrame i k l (j z : M.carrier)|)
    (fun l _ => by positivity) (Finset.mem_univ l)

include h in
/-- Far out a piece lies in the collar of the seams, close to its middle. -/
theorem _root_.SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_forall_mem_seamRegion (a : ι) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, R < (d a).exhaustion z →
      C.pushed d a z ∈ C.seamRegion d 1 ∧ |C.seamHeight d (C.pushed d a z)| ≤ 1 / 4 := by
  obtain ⟨s, hs⟩ := exists_seamPush_eq (by norm_num : (-(1 / 4) : ℝ) < 0)
  refine ⟨max s 1, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < (d a).exhaustion z := lt_of_le_of_lt (by positivity) hz
  obtain ⟨i, y, hy, rfl⟩ := (d a).exists_endMap_eq hz0
  rw [(d a).exhaustion_endMap i hy] at hz
  have hlt : -(1 / 4) < seamPush (y 2) := hs ▸ strictMono_seamPush ((le_max_left _ _).trans_lt hz)
  obtain ⟨k, w, hw, hwx⟩ := mem_iUnion.1 (h.pushed_endMap_mem_seamRegion a i hlt)
  have hw1 : w ∈ slab 1 := (show |w 2| < 1 / 4 from hw).trans (by norm_num)
  rw [← hwx, h.seamHeight_seamCollar k hw1]
  exact ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hw1⟩, le_of_lt hw⟩

variable {v : ∀ a, (P a).Field}
  (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
  (hvu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (v a) z)
  {T : ι → ℝ}
  (hdir : ∀ a z, T a < (d a).exhaustion z →
    direction (d a).isFrame (v a) z = direction (d a).isFrame (d a).endField z)

include h hU hv hvu hdir in
/-- **Far out the rotation of a piece does not move the base gauge field**: the constant spinor
solves the Dirac equation in both frames. -/
theorem exists_forall_frameRotationForm_eq_zero (a : ι) :
    ∃ R : ℝ, ∀ z, R < (d a).exhaustion z →
      ∀ l, frameRotationForm (d a).isFrame (N.pieceFrame a) (v a) l z = 0 := by
  obtain ⟨R₀, hR₀, hR⟩ := h.exists_forall_mem_seamRegion a
  refine ⟨max R₀ (max (T a) 0), fun z hz => ?_⟩
  have hz0 : 0 < (d a).exhaustion z :=
    ((le_max_right (T a) 0).trans (le_max_right _ _)).trans_lt hz
  have hzT : max (T a) 0 < (d a).exhaustion z := (le_max_right _ _).trans_lt hz
  have hA := N.frameMatrix_mul_transpose a
  set W := {z | R₀ < (d a).exhaustion z}
  have hWo : IsOpen W := isOpen_lt continuous_const (d a).contMDiff_exhaustion.continuous
  have : Nonempty (P a).carrier := ⟨z⟩
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
  -- the frame of the piece is flat up to rotation far out, as that of the ends
  have hflat : IsRotatedFlatRegion (N.isFrame_piece a) (v a) W :=
    hU.isRotatedFlatRegion_endFrame.of_identification hWo fun y hy => ⟨j, hid, hsrc ▸ mem_univ y,
      by rw [mem_preimage, hj]; exact (hR y hy).1,
      fun w _ => by rw [hU.direction_endFrame, hj, hvu]⟩
  have hold := (d a).isRotatedFlatRegion_of_direction_eq (hdir a)
  have hev : (d a).reference =ᶠ[𝓝 z] fun _ => (((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]), 0) :=
    eventually_of_mem ((isOpen_lt continuous_const (d a).contMDiff_exhaustion.continuous).mem_nhds
      hz0) fun y hy => (d a).reference_eq hy
  have hd0 : ∀ i, frameDeriv (d a).frame i (d a).reference z = 0 := fun i => by
    unfold frameDeriv
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl
  have hzero := (d a).reference_equation z hz0
  rw [show ((d a).reference z, fun i => frameDeriv (d a).frame i (d a).reference z) =
    ((((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)), (0 : Fin 3 → C₇)) from
    Prod.ext hev.self_of_nhds (funext hd0)] at hzero
  -- the constant solves the equations of the field of the piece as well
  have hc := ((d a).isRotatedFlatRegion.seibergWittenAt_constant_eq_zero_iff
    (d a).isEndField.contMDiff (d a).isEndField.ne_zero hz0).1 hzero
  have hzero' : seibergWittenAt (d a).isFrame (v a) ((d a).form (d a).endField) z
      ((((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)), (0 : Fin 3 → C₇)) = 0 :=
    (hold.seibergWittenAt_constant_eq_zero_iff (hv a).contMDiff (hv a).ne_zero hzT).2 fun k => by
      simp only [flatField, hdir a z ((le_max_left (T a) 0).trans_lt hzT)]
      exact hc k
  have hrot := congrArg Prod.fst (seibergWittenAt_rotatedJet (d a).isFrame (N.isFrame_piece a) hA
    (N.det_frameMatrix a) (hv a).contMDiff (hv a).ne_zero ((d a).form (d a).endField) z
    ((((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)), (0 : Fin 3 → C₇)))
  rw [hzero', Prod.fst_zero, rotQ_zero] at hrot
  have hjet : rotatedJet (d a).isFrame (N.pieceFrame a) (v a) z
      ((((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)), (0 : Fin 3 → C₇)) =
      ((((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]),
          fun m => ∑ l, frameMatrix (d a).isFrame (N.pieceFrame a) z m l *
            (0 - frameRotationForm (d a).isFrame (N.pieceFrame a) (v a) l z)),
        fun i => (0, ((rotatedJet (d a).isFrame (N.pieceFrame a) (v a) z
          ((((2 * Real.sqrt (d a).strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)),
            (0 : Fin 3 → C₇))).2 i).2)) := by
    refine Prod.ext (Prod.ext (rotQ_coe _ _) rfl) (funext fun i => Prod.ext ?_ rfl)
    simp only [rotatedJet, Pi.zero_apply, Prod.fst_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Quaternion.coe_commutes, sub_self, smul_zero, add_zero, rotQ_zero, smul_zero]
  rw [hjet] at hrot
  have hb := hflat.snd_eq_zero_of_dirac_eq_zero (hv a).contMDiff (hv a).ne_zero
    ((le_max_left _ _).trans_lt hz)
    (mul_pos two_pos (Real.sqrt_pos.2 (d a).strength_pos)).ne' hrot
  intro l
  have hmul : frameMatrix (d a).isFrame (N.pieceFrame a) z *ᵥ
      (fun l => 0 - frameRotationForm (d a).isFrame (N.pieceFrame a) (v a) l z) = 0 := hb
  have h' := congrArg ((frameMatrix (d a).isFrame (N.pieceFrame a) z)ᵀ *ᵥ ·) hmul
  simp only [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (hA z), Matrix.one_mulVec,
    Matrix.mulVec_zero] at h'
  simpa using congrFun h' l

variable {f : ∀ a, (P a).carrier → C₇} {c' : endPiece hU → C₇}
  (hc' : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), c' ⟨C.pushed d a z, hz⟩ =
    (rotQ (frameMatrix (d a).isFrame (N.pieceFrame a) z) (f a z).1,
      fun m => ∑ l, frameMatrix (d a).isFrame (N.pieceFrame a) z m l *
        ((f a z).2 l - frameRotationForm (d a).isFrame (N.pieceFrame a) (v a) l z)))

include h hv hc' in
/-- The configuration is continuous. -/
theorem continuous_pieceConfiguration (hf : ∀ a, Continuous (f a)) : Continuous c' := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
  have : Nonempty (P a).carrier := ⟨z⟩
  obtain ⟨j, hj, hsrc, -⟩ := N.exists_pieceIdentification h hU a
  obtain rfl : j z = x := Subtype.ext ((hj z).trans hz)
  rw [j.continuousAt_iff_continuousAt_comp_right (j.map_source (hsrc ▸ mem_univ z)),
    j.left_inv (hsrc ▸ mem_univ z)]
  have heq : c' ∘ j = fun w => (rotQ (frameMatrix (d a).isFrame (N.pieceFrame a) w) (f a w).1,
      fun m => ∑ l, frameMatrix (d a).isFrame (N.pieceFrame a) w m l *
        ((f a w).2 l - frameRotationForm (d a).isFrame (N.pieceFrame a) (v a) l w)) := funext fun w => by
    rw [comp_apply, show j w = ⟨C.pushed d a w, N.pushed_mem_endPiece h hU a w⟩ from
      Subtype.ext (hj w), hc']
  rw [heq]
  refine Continuous.continuousAt (Continuous.prodMk ?_ (continuous_pi fun m =>
    continuous_finsetSum _ fun l _ =>
      (contMDiff_frameMatrix (d a).isFrame (N.isFrame_piece a) m l).continuous.mul
        (((continuous_apply l).comp (continuous_snd.comp (hf a))).sub (contMDiff_frameRotationForm
          (d a).isFrame (N.isFrame_piece a) (hv a).contMDiff (hv a).ne_zero l).continuous)))
  simp only [rotQ_eq_reQL_add_rotImL]
  exact (reQL.continuous.comp (continuous_fst.comp (hf a))).add
    ((rotImL.continuous.comp (contMDiff_frameMatrix_pi (d a).isFrame
      (N.isFrame_piece a)).continuous).clm_apply (continuous_fst.comp (hf a)))

variable (hlim : ∀ a, Tendsto (f a) (comap (d a).exhaustion atTop)
  (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)))

include h hv hvu hdir hc' hlim in
/-- **The configuration tends to the constant solution**: off a compact part of the piece it is
as near as wanted, and there one is in the middle half of the collar. -/
theorem exists_compact_norm_sub_le [Finite ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (endPiece hU), IsCompact K ∧ ∀ x ∉ K,
      (x : M.carrier) ∈ C.seamRegion d 1 ∧ |C.seamHeight d x| ≤ 1 / 4 ∧
      ‖c' x - (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)‖ ≤ ε := by
  have key : ∀ a, ∃ R : ℝ, ∀ z, R < (d a).exhaustion z →
      C.pushed d a z ∈ C.seamRegion d 1 ∧ |C.seamHeight d (C.pushed d a z)| ≤ 1 / 4 ∧
      ∀ hz : C.pushed d a z ∈ endPiece hU,
        ‖c' ⟨C.pushed d a z, hz⟩ - (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)‖ ≤ ε := fun a => by
    obtain ⟨R₀, -, hR₀⟩ := h.exists_forall_mem_seamRegion a
    obtain ⟨R₁, hR₁⟩ := N.exists_forall_frameRotationForm_eq_zero h hU hv hvu hdir a
    have hev : ∀ᶠ z in comap (d a).exhaustion atTop,
        dist (f a z) (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) < ε / 3 :=
      Metric.tendsto_nhds.1 (hlim a) _ (by positivity)
    rw [eventually_comap, eventually_atTop] at hev
    obtain ⟨R₂, hR₂⟩ := hev
    refine ⟨max R₀ (max R₁ R₂), fun z hz => ?_⟩
    obtain ⟨hzU, hτ⟩ := hR₀ z ((le_max_left _ _).trans_lt hz)
    refine ⟨hzU, hτ, fun hzP => ?_⟩
    have hβ := hR₁ z (((le_max_left R₁ R₂).trans (le_max_right _ _)).trans_lt hz)
    have hfz := hR₂ _ (((le_max_right R₁ R₂).trans (le_max_right _ _)).trans hz.le) z rfl
    rw [dist_eq_norm] at hfz
    set s : ℝ := 2 * Real.sqrt r
    set A := frameMatrix (d a).isFrame (N.pieceFrame a) z
    set q : C₇ := f a z - (((s : ℝ) : ℍ[ℝ]), 0)
    have hent := abs_apply_le_one_of_orthogonal (N.frameMatrix_mul_transpose a z)
    have h1 : rotQ A (f a z).1 - (s : ℍ[ℝ]) = rotQ A q.1 := by
      rw [show q.1 = (f a z).1 - (s : ℍ[ℝ]) from rfl, rotQ_sub, rotQ_coe]
    have hq1 : ‖rotQ A q.1‖ ≤ ‖q‖ :=
      (norm_rotQ (N.frameMatrix_mul_transpose a z) q.1).trans_le
        (norm_fst_le q)
    have hq2 : ∀ m, ‖∑ l, A m l * q.2 l‖ ≤ 3 * ‖q‖ := fun m => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖q‖ fun l _ => ?_).trans
        (le_of_eq (by simp)))
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hent m l)).trans
        ((norm_le_pi_norm q.2 l).trans (norm_snd_le q))
    rw [hc' a z hzP, Prod.norm_def]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg hε.le).2 fun m => ?_)
    · rw [Prod.fst_sub, h1]
      linarith [hfz, hq1, norm_nonneg q]
    · rw [Prod.snd_sub, sub_zero]
      simp only [hβ, sub_zero]
      rw [show (f a z).2 = q.2 by simp [q]]
      linarith [hfz, hq2 m, norm_nonneg q]
  choose R hR using key
  refine ⟨⋃ a, (fun z => (⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ : endPiece hU)) ''
    {z | (d a).exhaustion z ≤ R a}, isCompact_iUnion fun a => ((d a).isCompact_le (R a)).image
      ((C.pushed d a).continuous.subtype_mk _), fun x hx => ?_⟩
  obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
  obtain rfl : (⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ : endPiece hU) = x :=
    Subtype.ext hz
  obtain ⟨h1, h2, h3⟩ := hR a z (not_le.1 fun hle => hx (mem_iUnion.2 ⟨a, z, hle, rfl⟩))
  exact ⟨h1, h2, h3 _⟩

include h hv hvu hdir hc' hlim in
/-- The configuration tends to the constant solution along the exhaustion of the ends. -/
theorem tendsto_pieceConfiguration [Finite ι] :
    Tendsto c' (comap (fun x : endPiece hU =>
        endExhaustion (C.seamRegion d 1) (C.seamHeight d) (x : M.carrier)) atTop)
      (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, hKε⟩ := N.exists_compact_norm_sub_le h hU hv hvu hdir hc' hlim (half_pos hε)
  obtain ⟨B, hB⟩ := (hK.image hU.contMDiff_endExhaustion.continuous).bddAbove
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop B)] with x hx
  rw [dist_eq_norm]
  exact ((hKε x fun hxK => not_le.2 hx (hB (mem_image_of_mem _ hxK))).2.2).trans_lt (half_lt_self hε)

variable (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
  (hmon : ∀ a, IsEndMonopole (d a).isFrame (v a) ((d a).form (v a)) (d a).reference (f a))

include h hv hvu hc' hu hmon in
/-- **The operator has no kernel**, by the regularity of the data of the pieces. -/
theorem eq_zero_of_linearizationSymbol_eq_zero [CompactSpace M.carrier] [Countable ι]
    (J : ↥(frameSobolevJets V₈ hU.isLocalFrameOn_endFrame))
    (hJ : ∀ᵐ x ∂frameVolume (endFrame hU),
      linearizationSymbol hU.isLocalFrameOn_endFrame (fun y : endPiece hU => (u (y : M.carrier) : E₃))
        x (c' x).1 (c' x).2 (J.1 x) = 0) : J = 0 := by
  have hu' := hU.contMDiff_endField hu
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  have key : ∀ a, ∀ᵐ (x : endPiece hU) ∂frameVolume (endFrame hU),
      (x : M.carrier) ∈ range (C.pushed d a) → J.1 x = 0 := fun a => by
    rcases isEmpty_or_nonempty (P a).carrier with hP | hP
    · exact ae_of_all _ fun x ⟨z, _⟩ => hP.elim z
    obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
    have hjdir : ∀ z ∈ j.source, direction (N.isFrame_piece a) (v a) z =
        direction hU.isLocalFrameOn_endFrame (fun y : endPiece hU => (u (y : M.carrier) : E₃)) (j z) :=
      fun z _ => by rw [hU.direction_endFrame, hj, hvu]
    obtain ⟨Q, -, hQ⟩ := hid.exists_cutJets (he := hU.isLocalFrameOn_endFrame)
      (he' := N.isFrame_piece a) (V := V₈) (χ := fun _ => (1 : ℝ)) (δ := 0) contMDiff_const
      (hsrc ▸ subset_univ _) le_rfl (fun _ => abs_one.le)
      (fun i z => by rw [frameDeriv_fun_const, abs_zero])
    have hQJ : ∀ᵐ z ∂frameVolume (N.pieceFrame a), (Q J).1 z = J.1 (j z) := by
      filter_upwards [hQ J] with z hz
      rw [hz]
      refine Prod.ext (one_smul ℝ _) (funext fun i => ?_)
      show (1 : ℝ) • _ + frameDeriv (N.pieceFrame a) i (fun _ => (1 : ℝ)) z • _ = _
      rw [frameDeriv_fun_const, zero_smul, add_zero, one_smul]
    obtain ⟨B, hB⟩ := (d a).exists_bound_structureFunction
    obtain ⟨B', hB'⟩ := N.exists_bound_structureFunction_pieceFrame h hU a
    have h0 : Q J = 0 := eq_zero_of_rotated_linearizationSymbol_eq_zero (d a).isFrame
      (N.isFrame_piece a) (N.frameMatrix_mul_transpose a) (N.det_frameMatrix a) hB hB'
      (hv a).contMDiff (hv a).ne_zero (c := f a) (c' := fun z => c' (j z))
      (ae_of_all _ fun z => by
        rw [show j z = ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ from Subtype.ext (hj z)]
        exact hc' a z _)
      ((d a).regular (v a) (f a) (hv a) (hmon a)) (Q J) (by
        filter_upwards [hQJ, hid.ae_eq_comp (F := fun x => linearizationSymbol
          hU.isLocalFrameOn_endFrame (fun y : endPiece hU => (u (y : M.carrier) : E₃))
            x (c' x).1 (c' x).2 (J.1 x)) (G := fun _ => 0) hJ] with z h1 h2
        rw [h1, linearizationSymbol_of_identification hid hu' hjdir (hsrc ▸ mem_univ z)]
        exact h2 (hsrc ▸ mem_univ z))
    have hback : ∀ᵐ z ∂frameVolume (N.pieceFrame a), J.1 (j z) = 0 := by
      rw [h0] at hQJ
      filter_upwards [hQJ, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume (N.pieceFrame a))]
        with z h1 h2
      rw [← h1]
      exact h2
    filter_upwards [hid.symm.ae_eq_comp (F := fun z => J.1 (j z)) (G := fun _ => 0) hback]
      with x hx hxa
    obtain ⟨z, hz⟩ := hxa
    have hxt : x ∈ j.target := by
      rw [show x = j z from Subtype.ext (hz.symm.trans (hj z).symm)]
      exact j.map_source (hsrc ▸ mem_univ z)
    simpa [j.right_inv hxt] using hx hxt
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero _ J ?_
  filter_upwards [ae_all_iff.2 key] with x hx
  obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
  rw [hx a ⟨z, hz⟩]
  rfl

include h hv hvu hdir hc' hlim hu hmon in
/-- **The linearised operator at the configuration of the pieces is bounded below.** -/
theorem exists_norm_le_boundedLinearization_endPiece [CompactSpace M.carrier] [Finite ι]
    (hr : 0 < r) :
    ∃ (hb : MemLp (linearizationField hU.isLocalFrameOn_endFrame
        (fun y : endPiece hU => (u (y : M.carrier) : E₃)) c') ∞ (frameVolume (endFrame hU)))
      (a₀ : ℝ), 0 ≤ a₀ ∧ ∀ J, ‖J‖ ≤ a₀ * ‖boundedLinearization hU.isLocalFrameOn_endFrame
        (fun y : endPiece hU => (u (y : M.carrier) : E₃)) c' hb J‖ := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  have hend := hU.isCylindricalEnd_endExhaustion
  have hu' := hU.contMDiff_endField hu
  have ht := N.tendsto_pieceConfiguration h hU hv hvu hdir hc' hlim
  have hb := memLp_top_linearizationField hend hu'
    (N.continuous_pieceConfiguration h hU hv hc' fun a => (hmon a).contMDiff.continuous) ht
  refine ⟨hb, exists_norm_le_of_injective hend (by positivity) hb ht
    ((injective_iff_map_eq_zero _).2 fun J hJ => ?_)⟩
  refine N.eq_zero_of_linearizationSymbol_eq_zero h hU hv hvu hc' hu hmon J ?_
  filter_upwards [coeFn_boundedLinearization hb J,
    Lp.coeFn_zero TripleSpace 2 (frameVolume (endFrame hU))] with x hx hx0
  rw [hJ, hx0] at hx
  exact tripleEquiv.injective (hx.symm.trans (map_zero _).symm)

end SeibergWitten.TorsionSide.TorusCut.Neck

end

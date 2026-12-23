/-
Monopoles of the manifold with the middle tori removed give monopoles of the pieces of a cut.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise
import Canon.Lemmas.SeibergWitten.FrameRotation.Bounds
import Canon.Lemmas.SeibergWitten.FrameRotation.TripleJets
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedConfiguration

/-!
# The pieces of a monopole of the manifold with ends

Let a field of a cut manifold have the direction of the field of the necks near the middle tori,
and let a monopole of it on the manifold with these tori removed differ by a square integrable jet
from a configuration which is the constant solution near them.  On each piece, read back in the
frame of the datum, it is a monopole of a field which has the direction of the end field far out,
and in the frame of the necks this is the monopole itself.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.form_eq_form_endField`: pieces have one perturbation.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_piece_of_isEndMonopole`: the monopole of a piece.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Module Manifold Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- Far out a piece lies in the collar of the seams, as close to its middle as one likes. -/
theorem exists_forall_abs_seamHeight_lt (h : C.IsMatched d r) (a : ι) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, R < (d a).exhaustion z →
      C.pushed d a z ∈ C.seamRegion d 1 ∧ |C.seamHeight d (C.pushed d a z)| < t := by
  obtain ⟨s, hs⟩ := exists_seamPush_eq (neg_lt_zero.2 ht)
  refine ⟨max s 1, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < (d a).exhaustion z := lt_of_le_of_lt (by positivity) hz
  obtain ⟨i, y, hy, rfl⟩ := (d a).exists_endMap_eq hz0
  rw [(d a).exhaustion_endMap i hy] at hz
  have hlt : -t < seamPush (y 2) := hs ▸ strictMono_seamPush ((le_max_left _ _).trans_lt hz)
  obtain ⟨k, w, hw, hwx⟩ := mem_iUnion.1 (h.pushed_endMap_mem_seamRegion a i hlt)
  have hw1 : w ∈ slab 1 := lt_of_lt_of_le (show |w 2| < t from hw) ht1
  rw [← hwx, h.seamHeight_seamCollar k hw1]
  exact ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hw1⟩, hw⟩

/-- **The pieces of a connected manifold with seams have one perturbation each.** -/
theorem form_eq_form_endField [ConnectedSpace M.carrier] (hseam : 0 < C.numSeams) (a : ι)
    (u : (P a).Field) : (d a).form u = (d a).form (d a).endField := by
  rcases eq_or_ne (P a).numEnds 0 with h0 | h0
  · rcases isEmpty_or_nonempty (P a).carrier with he | he
    · exact funext fun x => isEmptyElim x
    have := (P a).compactSpace_of_numEnds_eq_zero h0
    have hclopen : IsClopen (range (C.pushed d a)) :=
      ⟨(isCompact_range (C.pushed d a).continuous).isClosed,
        (C.isOpenEmbedding_pushed d a).isOpen_range⟩
    have huniv : range (C.pushed d a) = univ := hclopen.eq_univ (range_nonempty _)
    refine absurd (show C.seamCollar d ⟨0, hseam⟩ 0 ∈ ⋃ a', range (C.pushed d a') from
      mem_iUnion.2 ⟨a, huniv ▸ mem_univ _⟩) ?_
    rw [IsMatched.iUnion_range_pushed, mem_compl_iff, not_not]
    exact mem_iUnion.2 ⟨⟨0, hseam⟩, 0, rfl, rfl⟩
  · exact (d a).form_eq h0 u

variable (N : C.Neck d) (h : C.IsMatched d r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))

include h in
/-- A continuous function on a piece which far out is at most a square integrable function of the
manifold with the middle tori removed is square integrable. -/
theorem memLp_of_le_pushed (a : ι) {g : endPiece hU → ℝ}
    (hg : MemLp g 2 (frameVolume (endFrame hU))) {H : (P a).carrier → C₇} (hH : Continuous H)
    {T K : ℝ} (hle : ∀ z, T < (d a).exhaustion z →
      ‖H z‖ ≤ K * g ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) :
    MemLp H 2 (frameVolume (d a).frame) := by
  rcases isEmpty_or_nonempty (P a).carrier with hem | hne
  · rw [show H = 0 from funext fun z => isEmptyElim z]
    exact MemLp.zero
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
  have hg' : MemLp (fun z => K * g (j z)) 2 (frameVolume (d a).frame) := by
    have h1 := (hid.memLp_indicator_comp hg).1
    rw [hsrc, indicator_univ,
      frameVolume_eq_of_det_eq_one (d a).isFrame (N.isFrame_piece a) (N.det_frameMatrix a)] at h1
    exact h1.const_mul K
  have := isLocallyFiniteMeasure_frameVolume (d a).isFrame
  obtain ⟨B₀, hB₀⟩ := (((d a).isCompact_le T).image hH.norm).bddAbove
  refine (hg'.norm.add (memLp_indicator_const 2
    ((d a).isCompact_le T).isClosed.measurableSet (max B₀ 0)
    (Or.inr ((d a).isCompact_le T).measure_lt_top.ne))).mono' hH.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]
  by_cases hz : (d a).exhaustion z ≤ T
  · rw [indicator_of_mem (show z ∈ {z | (d a).exhaustion z ≤ T} from hz)]
    exact ((hB₀ (mem_image_of_mem _ hz)).trans (le_max_left _ _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  · rw [indicator_of_notMem (show z ∉ {z | (d a).exhaustion z ≤ T} from hz), add_zero,
      show j z = ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ from Subtype.ext (hj z)]
    exact (hle z (not_le.1 hz)).trans (Real.le_norm_self _)

variable [CompactSpace M.carrier]

include h in
/-- **The monopole of a piece.**  A monopole of the manifold with the middle tori removed, of a
field with the direction of the necks on the strip of height `t` and relative to a configuration
which is the constant solution there, is in the frame of a piece a monopole of its datum. -/
theorem exists_piece_of_isEndMonopole (a : ι) {v : (x : endPiece hU) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) (endPiece hU))) ∧ ∀ x, v x ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hvt : ∀ x : endPiece hU, (x : M.carrier) ∈ C.seamRegion d 1 → |C.seamHeight d x| < t →
      direction hU.isLocalFrameOn_endFrame v x = direction N.isFrame N.field (x : M.carrier))
    (hform : ∀ w : (P a).Field, (d a).form w = (d a).form (d a).endField)
    {η' : (x : endPiece hU) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ z (hz : C.pushed d a z ∈ endPiece hU) (k : Fin 3),
      η' ⟨C.pushed d a z, hz⟩
          ![endFrame hU (k + 1) ⟨C.pushed d a z, hz⟩, endFrame hU (k + 2) ⟨C.pushed d a z, hz⟩] =
        N.pieceForm a z k)
    {c : M.carrier → C₇} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ c)
    (hct : ∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t →
      c x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))
    {F : endPiece hU → C₇}
    (hF : IsEndMonopole hU.isLocalFrameOn_endFrame v η' (fun y : endPiece hU => c y) F) :
    ∃ (w : (P a).Field) (f : (P a).carrier → C₇),
      IsEndField (d a).isFrame (d a).endField w ∧
      (∀ z, direction (N.isFrame_piece a) w z = direction hU.isLocalFrameOn_endFrame v
        ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) ∧
      (∃ T : ℝ, ∀ z, T < (d a).exhaustion z →
        direction (d a).isFrame w z = direction (d a).isFrame (d a).endField z) ∧
      IsEndMonopole (d a).isFrame w ((d a).form w) (d a).reference f ∧
      ∀ z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
        rotatedConfiguration (d a).isFrame (N.pieceFrame a) w (fun y => (f y).1)
          (fun y => (f y).2) z := by
  set he := (d a).isFrame
  have he' := N.isFrame_piece a
  have hA := N.frameMatrix_mul_transpose a
  have hA' := frameMatrix_mul_transpose_symm he he' hA
  have hu' := (d a).isEndField.contMDiff
  have hu0 := (d a).isEndField.ne_zero
  -- the field
  set φ : (P a).carrier → endPiece hU := fun z =>
    ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ with hφdef
  have hφ : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : endPiece hU → W},
      ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ g → ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ fun z => g (φ z) := by
    intro W _ _ g hg z
    have : Nonempty (P a).carrier := ⟨z⟩
    obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
    rw [show (fun y => g (φ y)) = g ∘ j from funext fun y =>
      congrArg g (Subtype.ext (hj y) : j y = φ y).symm]
    exact (hg.comp_contMDiffOn hid.contMDiffOn).contMDiffAt
      (j.open_source.mem_nhds (hsrc ▸ mem_univ z))
  obtain ⟨w, hw, hw0, hwd⟩ := Cylinder.exists_field_direction
    (v := fun z => direction hU.isLocalFrameOn_endFrame v (φ z))
    (hφ (SeibergWitten.contMDiff_direction hU.isLocalFrameOn_endFrame v hv.1 hv.2))
    (fun z => dotProduct_direction_self hU.isLocalFrameOn_endFrame v (hv.2 _)) he'
  obtain ⟨T, hT0, hT⟩ := exists_forall_abs_seamHeight_lt h a ht ht1
  have hwend : ∀ z, T < (d a).exhaustion z →
      direction he w z = direction he (d a).endField z := fun z hz => by
    have h1 : direction he' w z = direction he' (d a).endField z := by
      rw [congrFun hwd z, hvt (φ z) (hT z hz).1 (hT z hz).2]
      exact N.direction_pushed a z
    rw [direction_eq_mulVec he he' (hA z), direction_eq_mulVec he he' (hA z)] at h1
    have h2 := congrArg ((frameMatrix he (N.pieceFrame a) z)ᵀ *ᵥ ·) h1
    simpa only [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (hA z), Matrix.one_mulVec] using h2
  have hwF : IsEndField he (d a).endField w :=
    ⟨hw, hw0, {z | (d a).exhaustion z ≤ T}, (d a).isCompact_le T,
      fun z hz => hwend z (not_le.1 hz)⟩
  -- the configuration read back
  set G : (P a).carrier → C₇ := fun z => F (φ z)
  set A := fun z => frameMatrix he (N.pieceFrame a) z with hAdef
  set f : (P a).carrier → C₇ := fun z => (rotQ (A z)ᵀ (G z).1,
    fun l => ∑ m, A z m l * (G z).2 m + frameRotationForm he (N.pieceFrame a) w l z) with hfdef
  have hrot : ∀ z, rotatedConfiguration he (N.pieceFrame a) w (fun y => (f y).1)
      (fun y => (f y).2) z = G z := fun z => by
    refine Prod.ext (rotQ_rotQ_of_mul_eq_one (hA z) _) (funext fun m => ?_)
    show ∑ l, A z m l * ((f z).2 l - frameRotationForm he (N.pieceFrame a) w l z) = _
    simp only [hfdef, add_sub_cancel_right]
    have h2 : A z *ᵥ ((A z)ᵀ *ᵥ (G z).2) = (G z).2 := by
      rw [Matrix.mulVec_mulVec, hA z, Matrix.one_mulVec]
    conv_rhs => rw [← h2]
    rfl
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ G := hφ hF.contMDiff
  have hT' : ∀ z, frameMatrix he' (d a).frame z = (A z)ᵀ := fun z =>
    frameMatrix_eq_transpose he he' (hA z)
  set β' : Fin 3 → (P a).carrier → ℝ := fun l z => frameRotationForm he' (d a).frame w l z
  have hfeq : ∀ z, f z = rotatedConfiguration he' (d a).frame w (fun y => (G y).1)
      (fun y => (G y).2) z + (0, fun m => frameRotationForm he (N.pieceFrame a) w m z +
        ∑ l, A z l m * β' l z) := fun z => by
    refine Prod.ext ?_ (funext fun m => ?_)
    · simp [hfdef, rotatedConfiguration, hT']
    · simp only [hfdef, rotatedConfiguration, hT', Prod.snd_add, Pi.add_apply,
        Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib, β']
      ring
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f := fun z => by
    rw [funext hfeq]
    exact (contMDiffAt_rotatedConfiguration he' he hw hw0 (w := G) (hGs z)).add
      ((contMDiffAt_const (c := (0 : ℍ[ℝ]))).prodMk_space (contMDiffAt_pi_space.2 fun m =>
        ((contMDiff_frameRotationForm he he' hw hw0 m) z).add (ContMDiffAt.sum fun l _ =>
          ((contMDiff_frameMatrix he he' l m) z).mul
            ((contMDiff_frameRotationForm he' he hw hw0 l) z))))
  have hdG : ∀ z i, frameDeriv (N.pieceFrame a) i G z =
      (rotatedJet he (N.pieceFrame a) w z (f z, fun k => frameDeriv (d a).frame k f z)).2 i :=
    fun z i => by
      rw [← frameDeriv_rotatedConfiguration he he' hA hw hw0 (hfs z) i]
      exact congrArg (fun G' => frameDeriv (N.pieceFrame a) i G' z) (funext hrot).symm
  -- the equations
  have heq : ∀ z, seibergWittenAt he w ((d a).form w) z
      (f z, fun k => frameDeriv (d a).frame k f z) = 0 := fun z => by
    have : Nonempty (P a).carrier := ⟨z⟩
    obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
    have hmem : ∀ y, y ∈ j.source := fun y => hsrc ▸ mem_univ y
    have hjφ : ⇑j = φ := funext fun y => Subtype.ext (hj y)
    have h1 := seibergWittenAt_of_identification hid hv
      (u' := w) (η := η') (η' := (d a).form w) (he' := he')
      (fun y _ => by rw [congrFun hwd y, hjφ]) (hmem z)
      (fun k => by rw [hform w, hjφ]; exact (hη z _ k).symm)
      (J := (F (j z), fun i => frameDeriv (endFrame hU) i F (j z)))
    rw [hF.equation (j z)] at h1
    have hJ : (F (j z), fun i => frameDeriv (endFrame hU) i F (j z)) =
        rotatedJet he (N.pieceFrame a) w z (f z, fun k => frameDeriv (d a).frame k f z) := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · show F (j z) = _
        rw [hjφ]
        exact (hrot z).symm
      · show frameDeriv (endFrame hU) i F (j z) = _
        rw [← hdG z i, ← hid.frameDeriv_comp (hmem z) i (hF.contMDiff.mdifferentiableAt (by simp)),
          hjφ]
        rfl
    rw [hJ, seibergWittenAt_rotatedJet he he' hA (N.det_frameMatrix a) hw hw0] at h1
    refine Prod.ext ?_ ?_
    · refine (rotQ_rotQ_of_mul_eq_one (mul_eq_one_comm.1 (hA z)) _).symm.trans ?_
      have h2 : rotQ (A z) (seibergWittenAt he w ((d a).form w) z
          (f z, fun k => frameDeriv (d a).frame k f z)).1 = 0 := congrArg Prod.fst h1
      rw [h2, rotQ_zero]
      rfl
    · have h2 : A z *ᵥ (seibergWittenAt he w ((d a).form w) z
          (f z, fun k => frameDeriv (d a).frame k f z)).2 = 0 := congrArg Prod.snd h1
      have h3 := congrArg ((A z)ᵀ *ᵥ ·) h2
      simp only [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (hA z), Matrix.one_mulVec,
        Matrix.mulVec_zero, hAdef] at h3
      exact h3
  -- the bounds
  obtain ⟨B, hB⟩ := (d a).exists_bound_structureFunction
  obtain ⟨B', hB'⟩ := N.exists_bound_structureFunction_pieceFrame h hU a
  obtain ⟨W₀, hW₀⟩ := exists_bound_frameAngularVelocity he' he hA'
    (fun z => by rw [hT', Matrix.det_transpose]; exact N.det_frameMatrix a z) hB' hB
  set W := max W₀ 0
  have hW : ∀ z k, ‖frameAngularVelocity he' (d a).frame k z‖ ≤ W := fun z k =>
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun q => (hW₀ z k q).trans (le_max_left _ _)
  have hV : IsOpen {z | T < (d a).exhaustion z} :=
    isOpen_lt continuous_const (d a).contMDiff_exhaustion.continuous
  set R' : (P a).carrier → C₇ := N.pieceReference a
  -- far out the difference to the reference is the rotated difference
  have hsub : ∀ z, T < (d a).exhaustion z → f z - (d a).reference z =
      rotatedConfiguration he' (d a).frame w (fun y => (G y).1) (fun y => (G y).2) z -
        rotatedConfiguration he' (d a).frame w (fun y => (R' y).1) (fun y => (R' y).2) z :=
    fun z hz => by
    have hβ : ∀ l, frameRotationForm he (N.pieceFrame a) w l z =
        frameRotationForm he (N.pieceFrame a) (d a).endField l z := fun l => by
      simp only [frameRotationForm, hwend z hz]
    have hR2 : (A z)ᵀ *ᵥ (R' z).2 =
        fun l => ((d a).reference z).2 l - frameRotationForm he (N.pieceFrame a) w l z := by
      show (A z)ᵀ *ᵥ (A z *ᵥ fun l => ((d a).reference z).2 l -
        frameRotationForm he (N.pieceFrame a) (d a).endField l z) = _
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (hA z), Matrix.one_mulVec]
      simp only [hβ]
    have hR1 : rotQ (A z)ᵀ (R' z).1 = ((d a).reference z).1 :=
      rotQ_rotQ_of_mul_eq_one (mul_eq_one_comm.1 (hA z)) _
    refine Prod.ext ?_ (funext fun m => ?_)
    · simp only [hfdef, rotatedConfiguration, hT', Prod.fst_sub, hR1]
    · have h3 := congrFun hR2 m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h3
      simp only [hfdef, rotatedConfiguration, hT', Prod.snd_sub, Pi.sub_apply,
        Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
  have key : ∀ z, T < (d a).exhaustion z →
      ‖f z - (d a).reference z‖ ≤ (9 + 18 * W) * (‖G z - R' z‖ +
        ∑ i, ‖frameDeriv (N.pieceFrame a) i G z - frameDeriv (N.pieceFrame a) i R' z‖) ∧
      ∀ k, ‖frameDeriv (d a).frame k f z - frameDeriv (d a).frame k (d a).reference z‖ ≤
        (9 + 18 * W) * (‖G z - R' z‖ +
          ∑ i, ‖frameDeriv (N.pieceFrame a) i G z - frameDeriv (N.pieceFrame a) i R' z‖) :=
    fun z hz => by
    have hb := norm_rotatedJet_sub_le he' he hA' (u := w) (hW z)
      (G z, fun k => frameDeriv (N.pieceFrame a) k G z)
      (R' z, fun k => frameDeriv (N.pieceFrame a) k R' z)
    refine ⟨by rw [hsub z hz]; exact hb.1, fun k => ?_⟩
    have hfR : frameDeriv (d a).frame k (fun y => f y - (d a).reference y) z =
        frameDeriv (d a).frame k f z - frameDeriv (d a).frame k (d a).reference z := by
      refine eq_sub_of_add_eq ?_
      rw [← frameDeriv_fun_add (d a).frame k
        ((hfs.sub (d a).contMDiff_reference).mdifferentiableAt (by simp))
        ((d a).contMDiff_reference.mdifferentiableAt (by simp))]
      simp only [sub_add_cancel]
    rw [← hfR]
    have hev : (fun y => f y - (d a).reference y) =ᶠ[𝓝 z] fun y =>
        rotatedConfiguration he' (d a).frame w (fun y => (G y).1) (fun y => (G y).2) y -
          rotatedConfiguration he' (d a).frame w (fun y => (R' y).1) (fun y => (R' y).2) y :=
      eventually_of_mem (hV.mem_nhds hz) hsub
    have h1 := contMDiffAt_rotatedConfiguration he' he hw hw0 (w := G) (hGs z)
    have h2 := contMDiffAt_rotatedConfiguration he' he hw hw0 (w := R')
      (N.contMDiff_pieceReference a z)
    refine le_of_eq_of_le (congrArg (‖·‖) ?_) (hb.2 k)
    rw [← frameDeriv_rotatedConfiguration he' he hA' hw hw0 (hGs z) k,
      ← frameDeriv_rotatedConfiguration he' he hA' hw hw0 (N.contMDiff_pieceReference a z) k]
    refine (congrArg (fun L : TangentSpace (𝓡 3) z →L[ℝ] C₇ => L ((d a).frame k z))
      hev.mfderiv_eq).trans ?_
    refine eq_sub_of_add_eq ?_
    show frameDeriv (d a).frame k _ z + frameDeriv (d a).frame k
      (rotatedConfiguration he' (d a).frame w (fun y => (R' y).1) fun y => (R' y).2) z = _
    rw [← frameDeriv_fun_add (d a).frame k
      (f := fun y => rotatedConfiguration he' (d a).frame w (fun y => (G y).1) (fun y => (G y).2) y -
        rotatedConfiguration he' (d a).frame w (fun y => (R' y).1) (fun y => (R' y).2) y)
      (g := rotatedConfiguration he' (d a).frame w (fun y => (R' y).1) (fun y => (R' y).2))
      ((h1.sub h2).mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))]
    simp only [sub_add_cancel]
    rfl
  -- square integrability
  set g : endPiece hU → ℝ := fun x => ‖F x - c x‖ + ∑ i, ‖frameDeriv (endFrame hU) i F x -
    frameDeriv (endFrame hU) i (fun y : endPiece hU => c y) x‖ with hgdef
  have hg : MemLp g 2 (frameVolume (endFrame hU)) :=
    hF.memLp_sub.norm.add (memLp_finsetSum _ fun i _ => (hF.memLp_frameDeriv_sub i).norm)
  have hgG : ∀ z, T < (d a).exhaustion z → ‖G z - R' z‖ + ∑ i,
      ‖frameDeriv (N.pieceFrame a) i G z - frameDeriv (N.pieceFrame a) i R' z‖ = g (φ z) :=
    fun z hz => by
    have : Nonempty (P a).carrier := ⟨z⟩
    obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
    have hjφ : ⇑j = φ := funext fun y => Subtype.ext (hj y)
    have hcR : ∀ y, T < (d a).exhaustion y → R' y = c (φ y : M.carrier) := fun y hy => by
      rw [hct _ (hT y hy).1 (hT y hy).2]
      exact (N.pieceReference_eq_and_pieceForm_eq h a (hT y hy).1).1
    have hGd : ∀ i, frameDeriv (N.pieceFrame a) i G z = frameDeriv (endFrame hU) i F (φ z) :=
      fun i => by
        rw [← congrFun hjφ z, ← hid.frameDeriv_comp (hsrc ▸ mem_univ z) i
          (hF.contMDiff.mdifferentiableAt (by simp)), hjφ]
        rfl
    have hRd : ∀ i, frameDeriv (N.pieceFrame a) i R' z =
        frameDeriv (endFrame hU) i (fun y : endPiece hU => c y) (φ z) := fun i => by
      rw [← congrFun hjφ z, ← hid.frameDeriv_comp (f := fun y : endPiece hU => c y)
        (hsrc ▸ mem_univ z) i ((hc.comp contMDiff_subtype_val).mdifferentiableAt (by simp)), hjφ]
      unfold frameDeriv
      rw [Filter.EventuallyEq.mfderiv_eq (I' := 𝓘(ℝ, C₇))
        (f₁ := R') (f := fun y => c (φ y : M.carrier)) (eventually_of_mem (hV.mem_nhds hz) hcR)]
      rfl
    simp only [hgdef, hGd, hRd, hcR z hz, G]
  refine ⟨w, f, hwF, fun z => congrFun hwd z, ⟨T, hwend⟩, ⟨hfs, heq,
    N.memLp_of_le_pushed h hU a hg (hfs.sub (d a).contMDiff_reference).continuous
      (T := T) (K := 9 + 18 * W) fun z hz => (key z hz).1.trans_eq ?_, fun k => ?_⟩,
    fun z _ => (hrot z).symm⟩
  · exact congrArg _ (hgG z hz)
  refine N.memLp_of_le_pushed h hU a hg
    (((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hfs).sub
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k)
        (d a).contMDiff_reference)).continuous) (T := T) (K := 9 + 18 * W)
    fun z hz => ((key z hz).2 k).trans_eq ?_
  exact congrArg _ (hgG z hz)

end SeibergWitten.TorsionSide.TorusCut.Neck

end

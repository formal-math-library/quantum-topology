/-
Configurations of the pieces of a cut manifold on the manifold with the middle tori removed.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Bounds
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.PieceOperator
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Reference

/-!
# The configuration of a tuple

Monopoles of the pieces of a cut manifold, one for each, read in the frames of the necks make a
smooth function on the manifold with the middle tori removed.  Far out on the ends the rotation
between the two frames has bounded angular velocity and the one-form of the rotation is that of
the end field, so the difference from the glued reference is of class `L²_1`.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.memLp_rotated_sub`: one piece.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_gluedConfiguration`: the configuration.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Module Manifold Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The derivative of a difference. -/
private theorem frameDeriv_sub_eq {X : TorusManifold} (e : Fin 3 → X.Field) (i : Fin 3)
    {f g : X.carrier → C₇} {x : X.carrier} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, C₇) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, C₇) g x) :
    frameDeriv e i (fun y => f y - g y) x = frameDeriv e i f x - frameDeriv e i g x := by
  refine eq_sub_of_add_eq ?_
  rw [← frameDeriv_fun_add e i (f := fun y => f y - g y) (hf.sub hg) hg]
  simp only [sub_add_cancel]

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- **One piece**: a monopole read in the frame of the necks differs from the reference by a
function of class `L²_1`. -/
theorem memLp_rotated_sub [CompactSpace M.carrier] (h : C.IsMatched d r) {u : M.Field}
    (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d)) (a : ι)
    {v : (P a).Field} (hv : IsEndField (d a).isFrame (d a).endField v)
    (hvd : ∀ z, 1 < (d a).exhaustion z →
      direction (d a).isFrame v z = direction (d a).isFrame (d a).endField z)
    {f : (P a).carrier → C₇}
    (hf : IsEndMonopole (d a).isFrame v ((d a).form v) (d a).reference f) :
    MemLp (fun z => rotatedConfiguration (d a).isFrame (N.pieceFrame a) v (fun y => (f y).1)
        (fun y => (f y).2) z - N.pieceReference a z) 2 (frameVolume (N.pieceFrame a)) ∧
      ∀ i, MemLp (fun z => frameDeriv (N.pieceFrame a) i (fun y =>
        rotatedConfiguration (d a).isFrame (N.pieceFrame a) v (fun y => (f y).1)
          (fun y => (f y).2) y - N.pieceReference a y) z) 2
        (frameVolume (N.pieceFrame a)) := by
  set he := (d a).isFrame
  have he' := N.isFrame_piece a
  have hA := N.frameMatrix_mul_transpose a
  have hu' := (d a).isEndField.contMDiff
  have hu0 := (d a).isEndField.ne_zero
  set τ := (d a).exhaustion
  set R := (d a).reference
  obtain ⟨B, hB⟩ := (d a).exists_bound_structureFunction
  obtain ⟨B', hB'⟩ := N.exists_bound_structureFunction_pieceFrame h hU a
  obtain ⟨W₀, hW₀⟩ :=
    exists_bound_frameAngularVelocity he he' hA (N.det_frameMatrix a) hB hB'
  set W := max W₀ 0
  have hW : ∀ z k, ‖frameAngularVelocity he (N.pieceFrame a) k z‖ ≤ W := fun z k =>
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun q => (hW₀ z k q).trans (le_max_left _ _)
  set F : (P a).carrier → C₇ := fun z => rotatedConfiguration he (N.pieceFrame a) v
    (fun y => (f y).1) (fun y => (f y).2) z - N.pieceReference a z with hFdef
  set g : (P a).carrier → ℝ := fun z =>
    ‖f z - R z‖ + ∑ k, ‖frameDeriv (d a).frame k f z - frameDeriv (d a).frame k R z‖
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ F := fun z =>
    (contMDiffAt_rotatedConfiguration he he' hv.contMDiff hv.ne_zero (w := f)
      (hf.contMDiff z)).sub (N.contMDiff_pieceReference a z)
  have key : ∀ z, 1 < τ z → ‖F z‖ ≤ (9 + 18 * W) * g z ∧
      ∀ i, ‖frameDeriv (N.pieceFrame a) i F z‖ ≤ (9 + 18 * W) * g z := fun z hz => by
    have hβ : ∀ y, 1 < τ y →
        rotatedConfiguration he (N.pieceFrame a) v (fun y => (f y).1) (fun y => (f y).2) y =
          rotatedConfiguration he (N.pieceFrame a) (d a).endField (fun y => (f y).1)
            (fun y => (f y).2) y := fun y hy => by
      simp only [rotatedConfiguration, frameRotationForm, hvd y hy]
    have hb := norm_rotatedJet_sub_le he he' hA (u := (d a).endField) (hW z)
      (f z, fun k => frameDeriv (d a).frame k f z) (R z, fun k => frameDeriv (d a).frame k R z)
    refine ⟨?_, fun i => ?_⟩
    · simp only [hFdef, hβ z hz]
      exact hb.1
    · have hev : F =ᶠ[𝓝 z] fun y =>
          rotatedConfiguration he (N.pieceFrame a) (d a).endField (fun y => (f y).1)
            (fun y => (f y).2) y - N.pieceReference a y := by
        filter_upwards [(isOpen_lt continuous_const
          (d a).contMDiff_exhaustion.continuous).mem_nhds hz] with y hy
        simp only [hFdef, hβ y hy]
      rw [show frameDeriv (N.pieceFrame a) i F z = frameDeriv (N.pieceFrame a) i _ z from
          congrArg (fun L : TangentSpace (𝓡 3) z →L[ℝ] C₇ => L (N.pieceFrame a i z))
            hev.mfderiv_eq,
        frameDeriv_sub_eq _ i
          (f := rotatedConfiguration he (N.pieceFrame a) (d a).endField (fun y => (f y).1)
            fun y => (f y).2) (g := N.pieceReference a)
          ((contMDiffAt_rotatedConfiguration he he' hu' hu0 (w := f)
            (hf.contMDiff z)).mdifferentiableAt (by simp))
          ((N.contMDiff_pieceReference a z).mdifferentiableAt (by simp))]
      refine le_of_eq_of_le (congrArg (‖·‖) ?_) (hb.2 i)
      exact congrArg₂ (· - ·) (frameDeriv_rotatedConfiguration he he' hA hu' hu0 (hf.contMDiff z) i)
        (frameDeriv_rotatedConfiguration he he' hA hu' hu0 ((d a).contMDiff_reference z) i)
  have := isLocallyFiniteMeasure_frameVolume (d a).isFrame
  have hg : MemLp g 2 (frameVolume (d a).frame) :=
    hf.memLp_sub.norm.add (memLp_finsetSum _ fun k _ => (hf.memLp_frameDeriv_sub k).norm)
  have hdom : ∀ G : (P a).carrier → C₇, Continuous G →
      (∀ z, 1 < τ z → ‖G z‖ ≤ (9 + 18 * W) * g z) → MemLp G 2 (frameVolume (N.pieceFrame a)) := by
    intro G hG hle
    rw [frameVolume_eq_of_det_eq_one he he' (N.det_frameMatrix a)]
    obtain ⟨B, hB⟩ := (((d a).isCompact_le 1).image hG.norm).bddAbove
    refine ((hg.const_mul (9 + 18 * W)).add (memLp_indicator_const 2
      ((d a).isCompact_le 1).isClosed.measurableSet (max B 0)
      (Or.inr ((d a).isCompact_le 1).measure_lt_top.ne))).mono' hG.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    have hg0 : 0 ≤ (9 + 18 * W) * g z := by
      have := (norm_nonneg _).trans (hW z 0)
      positivity
    by_cases hz : τ z ≤ 1
    · rw [indicator_of_mem (show z ∈ {z | τ z ≤ 1} from hz)]
      exact ((hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_left hg0)
    · rw [indicator_of_notMem (show z ∉ {z | τ z ≤ 1} from hz), add_zero]
      exact hle z (not_le.1 hz)
  exact ⟨hdom F hs.continuous fun z hz => (key z hz).1, fun i => hdom _
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i) hs).continuous
    fun z hz => (key z hz).2 i⟩

/-- **The configuration of a tuple** on the manifold with the middle tori removed. -/
theorem exists_gluedConfiguration [Finite ι] [CompactSpace M.carrier] (h : C.IsMatched d r)
    {u : M.Field} (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))
    {R : M.carrier → C₇} (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
    (hRp : ∀ a z, R (C.pushed d a z) = N.pieceReference a z)
    (v : ∀ a, (P a).Field) (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
    (hvd : ∀ a z, 1 < (d a).exhaustion z →
      direction (d a).isFrame (v a) z = direction (d a).isFrame (d a).endField z)
    (f : ∀ a, (P a).carrier → C₇)
    (hf : ∀ a, IsEndMonopole (d a).isFrame (v a) ((d a).form (v a)) (d a).reference (f a)) :
    ∃ (F : endPiece hU → C₇) (D : Configuration hU.isLocalFrameOn_endFrame),
      ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ F ∧
      (∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
        rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v a) (fun y => (f a y).1)
          (fun y => (f a y).2) z) ∧
      ∀ᵐ x ∂frameVolume (endFrame hU), D.1 x =
        (F x - R x, fun i => frameDeriv (endFrame hU) i (fun y => F y - R y) x) := by
  classical
  have := Fintype.ofFinite ι
  set Φ : (Σ a, (P a).carrier) → M.carrier := fun q => C.pushed d q.1 q.2
  set Fm : M.carrier → C₇ := Function.extend Φ (fun q => rotatedConfiguration (d q.1).isFrame
    (N.pieceFrame q.1) (v q.1) (fun y => (f q.1 y).1) (fun y => (f q.1 y).2) q.2) 0
  have hFm : ∀ a z, Fm (C.pushed d a z) = rotatedConfiguration (d a).isFrame (N.pieceFrame a)
      (v a) (fun y => (f a y).1) (fun y => (f a y).2) z := fun a z =>
    (injective_pushed_sigma (C := C) (d := d)).extend_apply _ _ ⟨a, z⟩
  set F : endPiece hU → C₇ := fun x => Fm (x : M.carrier)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ F := fun x => by
    obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
    refine ContMDiffAt.comp (g := Fm) x ?_ (contMDiff_subtype_val x)
    rw [← hz]
    refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff).1 ?_
    rw [show Fm ∘ C.pushed d a = rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v a)
      (fun y => (f a y).1) (fun y => (f a y).2) from funext (hFm a)]
    exact contMDiffAt_rotatedConfiguration (d a).isFrame (N.isFrame_piece a) (hv a).contMDiff
      (hv a).ne_zero (w := f a) ((hf a).contMDiff z)
  set H : endPiece hU → C₇ := fun x => F x - R x
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ H := hF.sub (hR.comp contMDiff_subtype_val)
  -- the pieces in the manifold with ends
  set φ : ∀ a, (P a).carrier → endPiece hU := fun a z =>
    ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).2.locallyCompactSpace
  have hval : ∀ a z, H (φ a z) = rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v a)
      (fun y => (f a y).1) (fun y => (f a y).2) z - N.pieceReference a z := fun a z => by
    simp only [H, F, φ, hFm, hRp]
  have hsplit : ∀ G : endPiece hU → C₇,
      (∀ a, MemLp (fun z => G (φ a z)) 2 (frameVolume (N.pieceFrame a))) →
      MemLp G 2 (frameVolume (endFrame hU)) := by
    intro G hG
    have hone : ∀ a, MemLp ((range (φ a)).indicator G) 2 (frameVolume (endFrame hU)) := fun a => by
      rcases isEmpty_or_nonempty (P a).carrier with he | he
      · simp [range_eq_empty (φ a)]
      obtain ⟨j, hj, hsrc, hida⟩ := N.exists_pieceIdentification h hU a
      have hja : ⇑j = φ a := funext fun z => Subtype.ext (hj z)
      have htgt : j.target = range (φ a) := by
        rw [← j.image_source_eq_target, hsrc, image_univ, hja]
      refine (hida.symm.memLp_indicator_comp (hG a)).1.ae_eq (ae_of_all _ fun x => ?_)
      show j.target.indicator _ x = _
      rw [htgt]
      by_cases hx : x ∈ range (φ a)
      · rw [indicator_of_mem hx, indicator_of_mem hx, comp_apply, ← hja,
          j.right_inv (htgt ▸ hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    refine (memLp_finsetSum Finset.univ fun a _ => hone a).ae_eq (ae_of_all _ fun x => ?_)
    obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
    obtain rfl : φ a z = x := Subtype.ext hz
    rw [Finset.sum_eq_single a, indicator_of_mem (mem_range_self z)]
    · exact fun a' _ hne => indicator_of_notMem (s := range (φ a')) (fun ⟨z', e⟩ => disjoint_left.1
        (C.disjoint_range_pushed d hne) ⟨z', congrArg Subtype.val e⟩ (mem_range_self z)) _
    · simp
  have hH0 : MemLp H 2 (frameVolume (endFrame hU)) := hsplit H fun a =>
    (N.memLp_rotated_sub h hU a (hv a) (hvd a) (hf a)).1.ae_eq
      (ae_of_all _ fun z => (hval a z).symm)
  have hH1 : ∀ i, MemLp (frameDeriv (endFrame hU) i H) 2 (frameVolume (endFrame hU)) := fun i =>
    hsplit _ fun a => ((N.memLp_rotated_sub h hU a (hv a) (hvd a) (hf a)).2 i).ae_eq
      (ae_of_all _ fun z => by
        have : Nonempty (P a).carrier := ⟨z⟩
        obtain ⟨j, hj, hsrc, hida⟩ := N.exists_pieceIdentification h hU a
        have hja : ⇑j = φ a := funext fun z => Subtype.ext (hj z)
        have he := hida.frameDeriv_comp (x := z) (hsrc ▸ mem_univ z) i (f := H)
          (hH.mdifferentiableAt (by simp))
        rw [hja] at he
        show _ = frameDeriv (endFrame hU) i H (φ a z)
        rw [← he]
        exact congrArg (fun G => frameDeriv (N.pieceFrame a) i G z) (funext (hval a)).symm)
  have hB := memLp_pi_iff.2 hH1
  have hJ : MemLp (fun x => (H x, fun i => frameDeriv (endFrame hU) i H x)) 2
      (frameVolume (endFrame hU)) :=
    (hH0.norm.add hB.norm).mono' (hH0.1.prodMk hB.1) (ae_of_all _ fun x => max_le
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  exact ⟨F, sobolevJetOf hU.isLocalFrameOn_endFrame _ hJ fun i =>
      isWeakFrameDeriv_frameDeriv hU.isLocalFrameOn_endFrame i (hH.of_le (by simp)),
    hF, fun a z hz => hFm a z, hJ.coeFn_toLp⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end

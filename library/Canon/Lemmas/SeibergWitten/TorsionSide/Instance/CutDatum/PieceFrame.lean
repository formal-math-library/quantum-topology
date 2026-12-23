/-
Frames of the pieces of a cut which become a stretched adapted frame of the manifold.
-/
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.AdaptedFrame

/-!
# The frames of the pieces

Pushed into a collar of width one, the coordinate fields of an end of a piece are the coordinate
fields of the collar, scaled by the profile of the end across the seam and, on the second side,
reversed in the last two directions.  So a frame of the manifold adapted to the collars pulls back,
stretched by this profile, to a rotation of the frame of the datum there.  The polar factor turns
the pulled back frame on the whole piece into a rotation of the frame of the datum.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_mfderiv_pushed_flatField`: the coordinate
  fields of an end in the collar.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_pieceFrame`: the frames.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- The profile of an end is the same on both sides. -/
theorem endProfile_neg (t : ℝ) : endProfile (-t) = endProfile t := by
  simp [endProfile, neckBump.neg]

/-- The factor across is positive. -/
theorem stretchFactor_endProfile_pos (i : Fin 3) (x : M.carrier) :
    0 < stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i x := by
  unfold stretchFactor
  split_ifs
  · refine inv_pos.2 (lt_of_lt_of_le one_pos ?_)
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sub_nonneg.2
      (one_le_endProfile _)) x)
  · exact one_pos

namespace IsMatched

variable (h : C.IsMatched d r)
include h

/-- **The coordinate fields of an end** near its top in the collar of its seam: scaled across by
the profile and possibly reversed in the last two directions. -/
theorem exists_mfderiv_pushed_flatField (a : ι) (i : Fin (P a).numEnds) {u : Fin 3 → ℝ}
    (hu : -1 < seamPush (u 2)) :
    ∃ (k : Fin C.numSeams) (y : Fin 3 → ℝ) (ε : Fin 3 → ℝ), y ∈ slab 1 ∧ ε 0 = 1 ∧
      (∀ j, ε j * ε j = 1) ∧ ε 1 * ε 2 = 1 ∧
      C.pushed d a ((P a).endMap i ((d a).endCoord i) u) = C.seamCollar d k y ∧
      ∀ j, (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) ((P a).endMap i ((d a).endCoord i) u)
          (flatField (d a).isFrame (d a).endField j ((P a).endMap i ((d a).endCoord i) u)) :
            EuclideanSpace ℝ (Fin 3)) =
        (stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile j (C.seamCollar d k y) *
          ε j) • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single j 1) :
            EuclideanSpace ℝ (Fin 3)) := by
  suffices H : ∀ σ : Σ a, Fin (P a).numEnds, ∀ s, C.side s = σ →
      ∃ (k : Fin C.numSeams) (y : Fin 3 → ℝ) (ε : Fin 3 → ℝ), y ∈ slab 1 ∧ ε 0 = 1 ∧
        (∀ j, ε j * ε j = 1) ∧ ε 1 * ε 2 = 1 ∧
        C.pushed d σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) u) = C.seamCollar d k y ∧
        ∀ j, (mfderiv (𝓡 3) (𝓡 3) (C.pushed d σ.1) ((P _).endMap σ.2 ((d _).endCoord σ.2) u)
            (flatField (d σ.1).isFrame (d σ.1).endField j
              ((P _).endMap σ.2 ((d _).endCoord σ.2) u)) : EuclideanSpace ℝ (Fin 3)) =
          (stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile j (C.seamCollar d k y) *
            ε j) • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single j 1) :
              EuclideanSpace ℝ (Fin 3)) from
    H ⟨a, i⟩ _ (C.side.apply_symm_apply _)
  rintro σ ⟨k, c⟩ rfl
  have hu2 : 0 < u 2 := pos_of_lt_seamPush (by linarith)
  have hlt := seamPush_neg (u 2)
  set E := (P (C.side (k, c)).1).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2)
  have hE : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u :=
    (((P _).isTorusCollar_endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2)
      ((d _).endCoord_two _) (|u 2| + 1)).contMDiffAt
        (mem_slab.2 (lt_add_one |u 2|))).mdifferentiableAt (by simp)
  have hpush : (⇑(C.pushed d (C.side (k, c)).1) ∘ E : (Fin 3 → ℝ) → M.carrier) =
      C.sideMap d (k, c) ∘ seamLift := funext fun v => C.pushed_endMap d (k, c) v
  have hside : ∀ w, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) w := fun w =>
    ((C.isLocalDiffeomorph_incl (C.side (k, c)).1).mdifferentiable (by simp) _).comp w
      ((((P _).isTorusCollar_endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2)
        ((d _).endCoord_two _) (|w 2| + 1)).contMDiffAt
          (mem_slab.2 (lt_add_one |w 2|))).mdifferentiableAt (by simp))
  have hL : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) seamLift u :=
    (contDiff_seamLift.differentiable (by simp) u).mdifferentiableAt
  -- the coordinate field pushed, in the coordinates of the side
  have hfield : ∀ j, (mfderiv (𝓡 3) (𝓡 3) (C.pushed d (C.side (k, c)).1) (E u)
      (flatField (d (C.side (k, c)).1).isFrame (d (C.side (k, c)).1).endField j (E u)) :
        EuclideanSpace ℝ (Fin 3)) =
      (if j = 2 then (endProfile (seamPush (u 2)))⁻¹ else 1) •
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) (seamLift u) (Pi.single j 1) :
          EuclideanSpace ℝ (Fin 3)) := fun j => by
    rw [← (d (C.side (k, c)).1).mfderiv_endMap _ u hu2 j]
    have h1 := DFunLike.congr_fun (mfderiv_comp u
      ((C.isLocalDiffeomorph_pushed d (C.side (k, c)).1).mdifferentiable (by simp) (E u)) hE)
      (Pi.single j 1)
    rw [hpush, mfderiv_comp u (hside _) hL, mfderiv_eq_fderiv] at h1
    refine h1.symm.trans ?_
    show mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) (seamLift u)
      (fderiv ℝ seamLift u (Pi.single j 1)) = _
    rw [fderiv_seamLift, (hasDerivAt_seamPush (by linarith : -5 < seamPush (u 2))).deriv]
    exact map_smul (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) (seamLift u)) _ _
  have hy : seamLift u ∈ slab 1 := by
    rw [mem_slab, seamLift_two, abs_of_neg hlt]
    linarith
  cases c
  · refine ⟨k, seamLift u, fun _ => 1, hy, rfl, fun _ => one_mul _, one_mul _,
      C.pushed_endMap d (k, false) u, fun j => ?_⟩
    have hy0 : C.seamCollar d k (seamLift u) ∈ C.seamRegion d 1 :=
      mem_iUnion.2 ⟨k, mem_image_of_mem _ hy⟩
    rw [stretchFactor, neckScale_of_mem hy0, h.seamHeight_seamCollar k hy, seamLift_two, mul_one]
    exact hfield j
  · set F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]
      with hF
    have hFflip : ⇑F = seamFlip := funext fun v => funext fun j => by
      fin_cases j <;> simp [F, seamFlip]
    set y := seamFlip (seamLift u) with hy'
    have hys : y ∈ slab 1 := by simpa [y, mem_slab, seamFlip] using hy
    have hy0 : C.seamCollar d k y ∈ C.seamRegion d 1 := mem_iUnion.2 ⟨k, mem_image_of_mem _ hys⟩
    refine ⟨k, y, ![1, -1, -1], hys, rfl, fun j => by fin_cases j <;> simp, by simp,
      ?_, fun j => ?_⟩
    · rw [h.seamCollar_eq_sideMap_true, hy', seamFlip_seamFlip]
      exact C.pushed_endMap d (k, true) u
    · have hcol : C.sideMap d (k, true) = C.seamCollar d k ∘ F := funext fun v => by
        show _ = C.seamCollar d k (F v)
        rw [hFflip, h.seamCollar_eq_sideMap_true, seamFlip_seamFlip]
      have hFy : F (seamLift u) = y := by rw [hFflip]
      have hk : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) (F (seamLift u)) :=
        ((isTorusCollar_seamCollar k (|F (seamLift u) 2| + 1)).contMDiffAt
          (mem_slab.2 (lt_add_one _))).mdifferentiableAt (by simp)
      have hd : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, true)) (seamLift u)
          (Pi.single j 1) : EuclideanSpace ℝ (Fin 3)) = (![1, -1, -1] : Fin 3 → ℝ) j •
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single j 1) :
              EuclideanSpace ℝ (Fin 3)) := by
        rw [hcol, mfderiv_comp (seamLift u) hk F.differentiableAt.mdifferentiableAt,
          mfderiv_eq_fderiv, F.fderiv]
        show mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) (F (seamLift u))
          (F (Pi.single j 1)) = _
        have hFe : F (Pi.single j 1) = (![1, -1, -1] : Fin 3 → ℝ) j • Pi.single j 1 := by
          rw [hFflip]
          funext l
          fin_cases j <;> fin_cases l <;> simp [seamFlip]
        rw [hFe, hFy]
        exact map_smul (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y) _ _
      have hscale : (if j = 2 then (endProfile (seamPush (u 2)))⁻¹ else 1) =
          stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile j
            (C.seamCollar d k y) := by
        rw [stretchFactor, neckScale_of_mem hy0, h.seamHeight_seamCollar k hys,
          show y 2 = -seamPush (u 2) by simp [y, seamFlip], endProfile_neg]
      refine (hfield j).trans ?_
      rw [hd, hscale]
      exact smul_smul _ _ _

/-- The factors on a piece are smooth. -/
theorem contMDiff_stretchFactor_pushed (a : ι) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z =>
      stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i (C.pushed d a z) := by
  intro z
  set x := C.pushed d a z with hx
  suffices hs : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞
      (stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i) x from
    ContMDiffAt.comp (g := stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i) z hs
      (C.isLocalDiffeomorph_pushed d a).contMDiff.contMDiffAt
  by_cases hi : i = 2
  · have h0 : ¬ (x ∈ C.seamRegion d 1 ∧ C.seamHeight d x = 0) := fun h0 => by
      have hmem : x ∈ ⋃ a, range (C.pushed d a) := mem_iUnion.2 ⟨a, mem_range_self z⟩
      rw [iUnion_range_pushed] at hmem
      exact hmem (h.mem_seamMiddle_iff.2 h0)
    by_cases hU : x ∈ C.seamRegion d 1
    · have hτ : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (C.seamHeight d) x :=
        h.contMDiffOn_seamHeight.contMDiffAt ((isOpen_seamRegion 1).mem_nhds hU)
      have hd : ContDiffAt ℝ ∞ (fun t => (endProfile t)⁻¹) (C.seamHeight d x) :=
        (contDiffAt_endProfile fun e => h0 ⟨hU, e⟩).inv
          (lt_of_lt_of_le one_pos (one_le_endProfile _)).ne'
      refine (hd.contMDiffAt.comp x hτ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_seamRegion 1).mem_nhds hU] with y hy
      simp [stretchFactor, hi, neckScale_of_mem hy]
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(h.isClosed_seamRegion_inter (c := 1 / 2) (by norm_num)).isOpen_compl.mem_nhds
        (fun hh => hU hh.1)] with y hy
      have hs : neckScale (C.seamRegion d 1) (C.seamHeight d) endProfile y = 1 := by
        by_cases hyU : y ∈ C.seamRegion d 1
        · rw [neckScale_of_mem hyU]
          exact endProfile_of_half_le (le_of_not_gt fun hlt => hy ⟨hyU, abs_le.1 hlt.le⟩)
        · simp [neckScale, indicator_of_notMem hyU]
      simp [stretchFactor, hi, hs]
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [stretchFactor, hi]; rfl)

/-- **The frame of a piece**: a rotation of the frame of its datum which, pushed, is an adapted
frame of the manifold, changed by a matrix of positive determinant which is one on the collar, and
stretched by the profile of the ends. -/
theorem exists_pieceFrame {f : Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
    (had : ∀ k, ∃ φ, IsAdaptedFrame (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 f φ) (a : ι) :
    ∃ (e : Fin 3 → (P a).Field) (_ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (A : (P a).carrier → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => A z i j) ∧ (∀ z, 0 < (A z).det) ∧
      (∀ z, C.pushed d a z ∈ C.seamRegion d 1 → A z = 1) ∧
      (∀ z, frameMatrix (d a).isFrame e z * (frameMatrix (d a).isFrame e z)ᵀ = 1) ∧
      (∀ z, (frameMatrix (d a).isFrame e z).det = 1) ∧
      ∀ z i, (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (e i z) : EuclideanSpace ℝ (Fin 3)) =
        stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i (C.pushed d a z) •
          ∑ j, A z i j • (f j (C.pushed d a z) : EuclideanSpace ℝ (Fin 3)) := by
  set σ : Fin 3 → M.carrier → ℝ :=
    stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile
  obtain ⟨g, hg, hgf⟩ := exists_scaledPullbackFrame (C.isLocalDiffeomorph_pushed d a) hf
    (a := fun i z => σ i (C.pushed d a z)) (h.contMDiff_stretchFactor_pushed a)
    fun i z => (stretchFactor_endProfile_pos i _).ne'
  have hdet : ∀ z, 0 < (frameMatrix hg (d a).frame z).det := fun z =>
    det_frameMatrix_pos_of_orientation_eq hg (d a).isFrame
      (finCongr finrank_euclideanSpace_fin.symm) z
      ((orientation_of_scaledPullback (C.preserves_pushed d a) hf hpos hg
        (a := fun i => σ i (C.pushed d a z))
        (Finset.prod_pos fun i _ => stretchFactor_endProfile_pos i _)
        fun i => hgf z i).trans ((d a).orientation_eq z).symm)
  obtain ⟨e, he, hP, horth, hdet1⟩ := exists_posDef_rotated_frame hg (d a).isFrame hdet
  -- near the seams the pulled back frame is itself a rotation
  have hU : ∀ z, C.pushed d a z ∈ C.seamRegion d 1 → frameMatrix hg e z = 1 := fun z hz => by
    obtain ⟨i, u, hu, rfl⟩ := (h.pushed_mem_seamRegion_iff a z).1 hz
    obtain ⟨k, y, ε, hy, -, hεε, -, hxy, hd⟩ := h.exists_mfderiv_pushed_flatField a i hu
    obtain ⟨φ, hφ⟩ := had k
    set z := (P a).endMap i ((d a).endCoord i) u
    set T := axisTurn (direction (d a).isFrame (d a).endField z)
    set N := axisTurn ![Real.cos (φ y), Real.sin (φ y), 0]
    have hx : 0 < (d a).exhaustion z := by
      have hu2 : 0 < u 2 := pos_of_lt_seamPush (by linarith)
      rw [show z = (P a).endMap i ((d a).endCoord i) u from rfl, (d a).exhaustion_endMap _ hu2]
      exact hu2
    have hT : T * Tᵀ = 1 := (axisTurn_orthogonal ((d a).direction_two z hx)
      ((d a).isRotatedFlatRegion.sum_direction_sq z hx)).1
    have hN : N * Nᵀ = 1 := (axisTurn_orthogonal (by simp)
      (by simp [Fin.sum_univ_three])).1
    set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ε * N
    have hB : B * Bᵀ = 1 := by
      simp only [B, Matrix.transpose_mul, Matrix.diagonal_transpose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      simp [hεε]
    have hflat : ∀ j, flatField (d a).isFrame (d a).endField j z = ∑ l, B j l • g l z := fun j => by
      refine (C.isLocalDiffeomorph_pushed d a z).mfderivToContinuousLinearEquiv
        (by simp) |>.injective ?_
      show mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z _ = mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z _
      refine (hd j).trans ?_
      rw [map_sum]
      simp only [map_smul, hgf, smul_smul]
      have hsum : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single j 1) :
          EuclideanSpace ℝ (Fin 3)) = ∑ l, N j l • (f l (C.seamCollar d k y) :
            EuclideanSpace ℝ (Fin 3)) := by
        let D : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l =>
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single l 1)
        refine (sum_axisTurn_smul_sum (φ y) D j).symm.trans ?_
        exact Finset.sum_congr rfl fun l _ => congrArg (N j l • ·) (hφ.apply_eq y hy l).symm
      rw [hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, hxy]
      congr 1
      simp only [B, Matrix.diagonal_mul]
      fin_cases j <;> fin_cases l <;>
        simp [σ, N, axisTurn, stretchFactor, mul_comm]
    have hF : frameMatrix hg (d a).frame z = Tᵀ * B := by
      have h1 : T * frameMatrix hg (d a).frame z = B := by
        rw [← frameMatrix_eq_of_forall_eq_sum_smul hg (x := z) (A := B)
          (e' := flatField (d a).isFrame (d a).endField) hflat]
        refine (frameMatrix_eq_of_forall_eq_sum_smul hg (x := z) fun j => ?_).symm
        simp only [Matrix.mul_apply, Finset.sum_smul, flatField]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← sum_frameMatrix_smul hg (d a).frame q z, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => smul_smul _ _ _
      rw [← h1, ← Matrix.mul_assoc, mul_eq_one_comm.1 hT, Matrix.one_mul]
    set R := frameMatrix hg e z
    have hR : R * Rᵀ = 1 := by
      have h3 : R = frameMatrix (d a).isFrame e z * frameMatrix hg (d a).frame z := by
        refine frameMatrix_eq_of_forall_eq_sum_smul hg fun j => ?_
        simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, sum_frameMatrix_smul]
      rw [h3, hF, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Tᵀ * B),
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc Tᵀ,
        ← Matrix.mul_assoc B, hB, Matrix.one_mul, mul_eq_one_comm.1 hT, Matrix.one_mul, horth z]
    have hsym : Rᵀ = R := by simpa using (hP z).isHermitian.eq
    have hunit : IsUnit (R + 1) := ((hP z).add Matrix.PosDef.one).isUnit
    have h0 : (R + 1) * (R - 1) = 0 := by
      rw [hsym] at hR
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hR]
      abel
    exact sub_eq_zero.1 (hunit.mul_right_eq_zero.1 h0)
  refine ⟨e, he, fun z => frameMatrix hg e z, fun i j => contMDiff_frameMatrix hg he i j,
    fun z => (hP z).det_pos, hU, horth, hdet1, fun z i => ?_⟩
  have hsum : (e i z : EuclideanSpace ℝ (Fin 3)) =
      ∑ j, frameMatrix hg e z i j • (g j z : EuclideanSpace ℝ (Fin 3)) :=
    (sum_frameMatrix_smul hg e i z).symm
  refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z) hsum).trans ?_
  refine (map_sum (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z) _ _).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  beta_reduce
  by_cases hz : C.pushed d a z ∈ C.seamRegion d 1
  · rw [hU z hz]
    by_cases hij : i = j
    · subst hij
      simp [hgf, σ]
    · simp [Matrix.one_apply_ne hij]
  · have hone : ∀ l, σ l (C.pushed d a z) = 1 := fun l => by
      simp [σ, stretchFactor, neckScale, indicator_of_notMem hz]
    simp [hgf, hone]

end IsMatched

end SeibergWitten.TorsionSide.TorusCut

end

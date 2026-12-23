/-
A piece below a height as a common part of the piece and of its closing.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Independence
import Canon.Lemmas.SeibergWitten.TurnDefect.ExcisionFrame
import Canon.Lemmas.SeibergWitten.TurnDefect.Overlap

/-!
# A piece in its closing, with frames

The part of a piece below a height lies in each of its closings, and some positive frame of the
closing is there a rotation of the frame of the data.  So the two manifolds share that part as
framed manifolds up to rotation, and fields which correspond have directions which correspond by
the rotation.  Below the height of an outward field the field of the closing is the image of the
field.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Closing.exists_capOverlap`: the common part.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.capField_eq_mfderiv_of_exhaustion_le`: the
  field of the closing there.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.capField_eq_of_exhaustion`: the fields of the
  closing of two outward fields which agree high up.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function Manifold Module SeibergWitten.Cylinder TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Closing

variable {P : TorusManifold} (κ : P.Closing)

/-- The differential of the inclusion is bijective. -/
private theorem bijective_mfderiv_incl (x : P.carrier) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) κ.incl x) :=
  ((κ.isLocalDiffeomorph_incl x).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The image of a frame of a piece is a frame of the closing off the cores. -/
private theorem isLocalFrameOn_image {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsLocalFrameOn (V := fun y : κ.space.carrier => TangentSpace (𝓡 3) y) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) ∞ (fun i => pushFieldZero κ.incl (e i)) (range κ.incl) where
  linearIndependent {y} hy := by
    obtain ⟨x, rfl⟩ := hy
    simp only [pushFieldZero_apply κ.isOpenEmbedding_incl.injective]
    exact (he.linearIndependent (mem_univ x)).map'
      (mfderiv (𝓡 3) (𝓡 3) κ.incl x).toLinearMap
      (LinearMap.ker_eq_bot.2 (κ.bijective_mfderiv_incl x).1)
  generating {y} hy := by
    obtain ⟨x, rfl⟩ := hy
    rintro v -
    obtain ⟨w, rfl⟩ := (κ.bijective_mfderiv_incl x).2 v
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (he.generating (mem_univ x) (Submodule.mem_top (x := w)))
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨c, ?_⟩
    simp only [pushFieldZero_apply κ.isOpenEmbedding_incl.injective, ← hc, map_sum, map_smul]
  contMDiffOn i := by
    rintro _ ⟨x, rfl⟩
    have hd := κ.isLocalDiffeomorph_incl x
    have h : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (tangentMap (𝓡 3) (𝓡 3) κ.incl ∘
          fun p => (⟨p, e i p⟩ : TangentBundle (𝓡 3) P.carrier)) :=
      (κ.isLocalDiffeomorph_incl.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
        (contMDiffOn_univ.1 (he.contMDiffOn i))
    refine ((h.contMDiffAt.comp (κ.incl x) hd.localInverse_contMDiffAt).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with z hz
    conv_lhs => rw [← hd.localInverse_right_inv hz]
    show (⟨κ.incl _, pushFieldZero κ.incl (e i) (κ.incl _)⟩ :
      TangentBundle (𝓡 3) κ.space.carrier) = _
    rw [pushFieldZero_apply κ.isOpenEmbedding_incl.injective]
    rfl

/-- **A piece below a height as a common part of the piece and of its closing**, with a positive
frame of the closing which there is a rotation of the frame of the data; corresponding fields
have corresponding directions. -/
theorem exists_capOverlap [Nonempty P.carrier] {n : ℕ} {b : Basis (Fin n) ℤ P.H}
    (d : P.PreData b) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (S : Opens P.carrier)
      (f' : Fin 3 → (x : S) → TangentSpace (𝓡 3) x) (e' : Fin 3 → κ.space.Field)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (opensFrame S d.frame) univ)
      (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (j : OpenPartialHomeomorph S P.carrier) (j' : OpenPartialHomeomorph S κ.space.carrier),
      (∀ x, ((he'.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = κ.space.orientation.toFun x) ∧
      (S : Set P.carrier) = {x | d.exhaustion x < D + 3} ∧ Nonempty S ∧ SigmaCompactSpace S ∧
      ⇑j = Subtype.val ∧ j.target = S ∧ ⇑j' = κ.incl ∘ Subtype.val ∧
      IsFrameOverlap hf' (opensFrame S d.frame) d.frame e' j j' ∧
      (∀ x, frameMatrix hf f' x = (frameMatrix hf' (opensFrame S d.frame) x)ᵀ) ∧
      ∀ (X : P.Field) (Y : κ.space.Field),
        (∀ x ∈ S, Y (κ.incl x) = mfderiv (𝓡 3) (𝓡 3) κ.incl x (X x)) →
        ∀ x : S, direction d.isFrame X (j x) =
          frameMatrix hf' (opensFrame S d.frame) x *ᵥ direction he' Y (j' x) := by
  have hcpt : CompactSpace κ.space.carrier :=
    κ.space.compactSpace_of_numEnds_eq_zero κ.numEnds_eq
  have hinj := κ.isOpenEmbedding_incl.injective
  have hincl := κ.isLocalDiffeomorph_incl.contMDiff
  obtain ⟨e₀, he₀, hpos₀⟩ := κ.space.exists_positiveFrame
  -- the frame of the data against the positive frame, on the piece
  have he₀P := isLocalFrameOn_mpullback_of_bijective he₀ hincl κ.bijective_mfderiv_incl
  obtain ⟨j₀, hj₀, hsrc₀, -, hid₀⟩ := exists_identification_of_isOpenEmbedding (e := e₀) hincl
    κ.isOpenEmbedding_incl κ.bijective_mfderiv_incl
  set g : Fin 3 → κ.space.Field := fun i => pushFieldZero κ.incl (d.frame i)
  have hpos : ∀ y ∈ range κ.incl, 0 < (frameMatrix he₀ g y).det := by
    rintro _ ⟨x, rfl⟩
    have h : frameMatrix he₀ g (κ.incl x) = frameMatrix he₀P d.frame x := by
      ext i k
      show he₀.coeff k (κ.incl x) (g i (κ.incl x)) = he₀P.coeff k x (d.frame i x)
      have h1 := hid₀.coeff_mfderiv (he := he₀) (he' := he₀P) (hsrc₀ ▸ mem_univ x) k
        (d.frame i x)
      rw [hj₀] at h1
      simp only [g, pushFieldZero_apply hinj]
      exact h1
    rw [h]
    refine det_frameMatrix_pos_of_orientation_eq he₀P d.isFrame
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) x ?_
    exact (orientation_mpullback_eq finrank_euclideanSpace_fin (he := he₀) (he' := he₀P)
      (κ.preserves_incl x) (hpos₀ (κ.incl x))).trans (d.orientation_eq x).symm
  obtain ⟨e', he', hPD, W, -, hCW, -, hW⟩ := exists_frame_rotation_near he₀
    κ.isOpenEmbedding_incl.isOpen_range (κ.isLocalFrameOn_image d.isFrame) hpos
    ((d.isCompact_le (D + 3)).image κ.incl.continuous) (image_subset_range _ _)
  -- the piece
  let S : Opens P.carrier :=
    ⟨{x | d.exhaustion x < D + 3},
      isOpen_lt d.contMDiff_exhaustion.continuous continuous_const⟩
  have hne : Nonempty S := by
    obtain ⟨x⟩ := ‹Nonempty P.carrier›
    by_cases hx : d.exhaustion x < D + 3
    · exact ⟨⟨x, hx⟩⟩
    obtain ⟨i, p, -, -⟩ := (d.exhaustion_pos_iff x).1 (by linarith)
    refine ⟨⟨P.torusEnd i (p.1, 1), ?_⟩⟩
    show d.exhaustion (P.torusEnd i (p.1, 1)) < D + 3
    rw [d.exhaustion_torusEnd i _ (show (0 : ℝ) < 1 from one_pos)]
    show (1 : ℝ) < D + 3
    linarith
  obtain ⟨j, hj, hsrc, hid⟩ := exists_identification_opensFrame (S := S) d.frame
  let φ : S → κ.space.carrier := κ.incl ∘ Subtype.val
  have hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := hincl.comp contMDiff_subtype_val
  have hmf : ∀ (x : S) (v : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) (𝓡 3) φ x v = mfderiv (𝓡 3) (𝓡 3) κ.incl (x : P.carrier) v := fun x v => by
    rw [mfderiv_comp x (hincl.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)), mfderiv_opens_subtype_val]
    rfl
  have hbij : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x => by
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) φ x) = ⇑(mfderiv (𝓡 3) (𝓡 3) κ.incl (x : P.carrier)) from
      funext (hmf x)]
    exact κ.bijective_mfderiv_incl x
  set f' : Fin 3 → (x : S) → TangentSpace (𝓡 3) x :=
    fun i => VectorField.mpullback (𝓡 3) (𝓡 3) φ (e' i)
  have hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ :=
    isLocalFrameOn_mpullback_of_bijective he' hφ hbij
  obtain ⟨j', hj', hsrc', -, hid'⟩ := exists_identification_of_isOpenEmbedding (e := e') hφ
    (κ.isOpenEmbedding_incl.comp S.isOpen.isOpenEmbedding_subtypeVal) hbij
  have hf := isLocalFrameOn_opensFrame d.isFrame S
  -- the rotation
  have hrot : ∀ x : S, ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R.det = 1 ∧
      frameMatrix hf f' x = R := by
    intro x
    have hx : d.exhaustion (x : P.carrier) < D + 3 := x.2
    obtain ⟨R, hR, hdet, he'R⟩ := hW (κ.incl x) (hCW ⟨x, hx.le, rfl⟩)
    refine ⟨R, hR, hdet, frameMatrix_eq_of_forall_eq_sum_smul hf fun i => ?_⟩
    refine (hbij x).1 ((mfderiv_mpullback_of_bijective (hbij x) (e' i)).trans ?_)
    rw [map_sum]
    refine (he'R i).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul, hmf]
    simp only [pushFieldZero_apply hinj]
    rfl
  have htr : ∀ x, frameMatrix hf' (opensFrame S d.frame) x = (frameMatrix hf f' x)ᵀ := fun x => by
    obtain ⟨R, hR, -, hRf⟩ := hrot x
    exact frameMatrix_eq_transpose hf hf' (by rwa [hRf])
  refine ⟨S, f', e', hf, hf', he', j, j', fun x => ?_, rfl, hne, ?_, hj, ?_, hj',
    ⟨hid, hid', hsrc, hsrc', fun x => ?_, fun x => ?_⟩,
    fun x => by rw [htr, Matrix.transpose_transpose], fun X Y hXY x => ?_⟩
  · exact (orientation_eq_of_det_frameMatrix_pos _ he₀ he' (hPD x).det_pos).trans (hpos₀ x)
  · have := S.isOpen.locallyCompactSpace
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  · rw [← j.image_source_eq_target, hsrc, hj, image_univ, Subtype.range_coe]
  · obtain ⟨R, hR, -, hRf⟩ := hrot x
    rw [htr, hRf, Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hR
  · obtain ⟨R, -, hdet, hRf⟩ := hrot x
    rw [htr, hRf, Matrix.det_transpose, hdet]
  · have h1 : direction hf (opensField S X) x = direction d.isFrame X (x : P.carrier) :=
      direction_opens x
    have h2 : direction hf' (opensField S X) x = direction he' Y (j' x) :=
      direction_eq_of_identification hid' (hsrc'.symm ▸ mem_univ x) (by
        rw [hj']
        exact (hmf x _).trans (hXY x x.2).symm)
    rw [hj, ← h1, ← h2]
    refine direction_eq_mulVec hf' hf ?_ _
    obtain ⟨R, hR, -, hRf⟩ := hrot x
    rw [htr, hRf, Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hR

/-- **Below the height of an outward field the field of the closing is the image of the field.** -/
theorem capField_eq_mfderiv_of_exhaustion_le {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
    {Y : P.OutwardField} (hY : 0 ≤ Y.bound) {x : P.carrier} (hx : d.exhaustion x ≤ Y.bound) :
    κ.capField Y (κ.incl x) = mfderiv (𝓡 3) (𝓡 3) κ.incl x (Y.toFun x) := by
  refine κ.capField_incl Y fun i q hq => le_of_not_gt fun hlt => ?_
  obtain ⟨a, rfl, hq0⟩ := κ.tube_eq_incl hq
  have hlt' : ‖q.2‖ < Real.exp (-Y.bound) := hlt.trans (by
    show Real.exp (-Y.bound) / 2 < Real.exp (-Y.bound)
    linarith [Real.exp_pos (-Y.bound)])
  have hlog : Real.log ‖q.2‖ < -Y.bound := by
    have := Real.log_lt_log (norm_pos_iff.2 hq0) hlt'
    rwa [Real.log_exp] at this
  have ht : (0 : ℝ) < (a, -Real.log ‖q.2‖).2 := show (0 : ℝ) < -Real.log ‖q.2‖ by linarith
  rw [d.exhaustion_torusEnd i _ ht] at hx
  change -Real.log ‖q.2‖ ≤ Y.bound at hx
  linarith

/-- **The fields of the closing of two outward fields** of one height which agree from a height
on agree off the image of the part below it. -/
theorem capField_eq_of_exhaustion {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
    {Y Y' : P.OutwardField} (hb : Y.bound = Y'.bound) {c : ℝ}
    (h : ∀ x, c ≤ d.exhaustion x → Y.toFun x = Y'.toFun x) {z : κ.space.carrier}
    (hz : z ∉ κ.incl '' {x | d.exhaustion x ≤ c}) : κ.capField Y z = κ.capField Y' z :=
  κ.capField_congr hb fun y hy =>
    h y (le_of_lt (lt_of_not_ge fun hle => hz ⟨y, hle, hy⟩))

end SeibergWitten.TorsionSide.TorusManifold.Closing

end

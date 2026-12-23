/-
The frame and the necks of a manifold cut into pieces with data.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.PieceFrame

/-!
# The necks of a cut manifold

For matched data on the pieces of a cut manifold there are a frame of the manifold, adapted to the
collar of every seam, a field which is the first coordinate field on these collars, and rotations
of the frames of the data which, pushed, are this frame stretched by the profile of the ends.  So
in the stretched frame the manifold is the disjoint union of the pieces, and the collar of all
seams is flat up to rotation.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.Neck`: these frames and the field.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.IsMatched.nonempty_neck`: they exist.
* `SeibergWitten.TorsionSide.TorusCut.Neck.isRotatedFlatRegion`,
  `SeibergWitten.TorsionSide.TorusCut.Neck.frameDeriv_seamHeight`: the collar of all seams.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H}

/-- A frame of a cut manifold adapted to its seams, with a field along them, and the frames of the
pieces which it gives. -/
structure Neck (C : TorusCut M P) (d : ∀ a, (P a).Data (b a)) where
  /-- The frame. -/
  frame : Fin 3 → M.Field
  /-- It is a global frame. -/
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  /-- It is positive. -/
  orientation_eq : ∀ x, ((isFrame.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x
  /-- Its angles on the collars of the seams. -/
  angle : Fin C.numSeams → (Fin 3 → ℝ) →L[ℝ] ℝ
  /-- It is adapted to the collars. -/
  isAdaptedFrame : ∀ k,
    IsAdaptedFrame (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 frame (angle k)
  /-- The field. -/
  field : M.Field
  /-- On a collar it is the first coordinate field. -/
  field_seamCollar : ∀ k, ∀ y ∈ slab 1, (field (C.seamCollar d k y) : EuclideanSpace ℝ (Fin 3)) =
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single 0 1)
  /-- The frames of the pieces. -/
  pieceFrame : ∀ a, Fin 3 → (P a).Field
  /-- They are frames. -/
  isFrame_piece : ∀ a,
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (pieceFrame a) univ
  /-- They are orthonormal in the frames of the data, -/
  frameMatrix_mul_transpose : ∀ a z, frameMatrix (d a).isFrame (pieceFrame a) z *
    (frameMatrix (d a).isFrame (pieceFrame a) z)ᵀ = 1
  /-- of their orientation. -/
  det_frameMatrix : ∀ a z, (frameMatrix (d a).isFrame (pieceFrame a) z).det = 1
  /-- Pushed, they are the frame stretched across the seams. -/
  mfderiv_pushed : ∀ a z i,
    (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (pieceFrame a i z) : EuclideanSpace ℝ (Fin 3)) =
      stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i (C.pushed d a z) •
        (frame i (C.pushed d a z) : EuclideanSpace ℝ (Fin 3))
  /-- The field has on the pieces the directions of those of the data. -/
  direction_pushed : ∀ a z, direction isFrame field (C.pushed d a z) =
    direction (isFrame_piece a) (d a).endField z

variable {C : TorusCut M P} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

namespace Neck

variable (N : C.Neck d)

/-- The direction of the field on a collar is that of the angle. -/
theorem direction_seamCollar (k : Fin C.numSeams) {y : Fin 3 → ℝ} (hy : y ∈ slab 1) :
    direction N.isFrame N.field (C.seamCollar d k y) =
      ![Real.cos (N.angle k y), Real.sin (N.angle k y), 0] :=
  (N.isAdaptedFrame k).direction_apply hy (N.field_seamCollar k y hy)

/-- **The collar of all seams is flat up to rotation.** -/
theorem isRotatedFlatRegion :
    IsRotatedFlatRegion N.isFrame N.field (C.seamRegion d 1) := by
  have hk : ∀ k, IsRotatedFlatRegion N.isFrame N.field (C.seamCollar d k '' slab 1) := fun k =>
    (N.isAdaptedFrame k).isRotatedFlatRegion (IsMatched.isTorusCollar_seamCollar k 1)
      (N.field_seamCollar k)
  refine ⟨IsMatched.isOpen_seamRegion 1, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx i j => ?_⟩ <;> obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
  · exact ((hk k).contMDiffOn_direction.contMDiffAt
      ((hk k).isOpen.mem_nhds hxk)).contMDiffWithinAt
  · exact (hk k).direction_two x hxk
  · exact (hk k).sum_direction_sq x hxk
  · exact (hk k).frameDeriv_direction x hxk
  · exact (hk k).mlieBracket_flatField x hxk i j

/-- **The coordinate across** is moved at unit speed by the last field alone. -/
theorem frameDeriv_seamHeight (h : C.IsMatched d r) {x : M.carrier}
    (hx : x ∈ C.seamRegion d 1) (i : Fin 3) :
    frameDeriv N.frame i (C.seamHeight d) x = (Pi.single 2 1 : Fin 3 → ℝ) i := by
  obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
  have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 :=
    IsMatched.isTorusCollar_seamCollar k 1
  rw [← (N.isAdaptedFrame k).frameDeriv_collarHeight hΦ hxk i]
  unfold frameDeriv
  rw [EventuallyEq.mfderiv_eq ?_]
  · rfl
  · filter_upwards [hΦ.isOpen_image.mem_nhds hxk] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [h.seamHeight_seamCollar k hy, hΦ.collarHeight_apply hy]

end Neck

/-- The direction of the combination by the direction of a field is that direction. -/
theorem direction_sum_direction_smul {X Y : TorusManifold}
    {e : Fin 3 → X.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {e' : Fin 3 → Y.Field} (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (v : Y.Field) (z : Y.carrier) {u : X.Field} {x : X.carrier}
    (hu : (u x : EuclideanSpace ℝ (Fin 3)) =
      ∑ i, direction he' v z i • (e i x : EuclideanSpace ℝ (Fin 3))) :
    direction he u x = direction he' v z := by
  have hc : ∀ i, he.coeff i x (u x) = direction he' v z i := fun i =>
    (congrArg (he.coeff i x) hu).trans (he.coeff_sum_smul (mem_univ x) _ i)
  funext i
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v z = 0
  · simp [hv]
  · have h1 : ∑ j, ((Real.sqrt (∑ l, he'.coeff l z (v z) ^ 2))⁻¹ * he'.coeff j z (v z)) ^ 2 = 1 :=
      (sum_sq_direction he' v hv :)
    rw [h1, Real.sqrt_one, inv_one, one_mul]

namespace IsMatched

variable (h : C.IsMatched d r)
include h

/-- **Necks exist** on a cut manifold with matched data and a positive frame. -/
theorem nonempty_neck {f : Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x) :
    Nonempty (C.Neck d) := by
  classical
  obtain ⟨g, hg, hgpos, had⟩ := h.exists_adaptedFrame (d := d) hf hpos
  choose φ hφ using had
  choose e he A hAs hAd hA1 horth hdet hpush using
    fun a => h.exists_pieceFrame hg hgpos (fun k => ⟨φ k, hφ k⟩) a
  -- the change of the adapted frame
  let W : M.carrier → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x then A hx.choose.1 hx.choose.2 else 1
  have hWp : ∀ a z, W (C.pushed d a z) = A a z := fun a z => by
    have hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z := ⟨⟨a, z⟩, rfl⟩
    simp only [W, dif_pos hx]
    have key : ∀ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z →
        A q.1 q.2 = A a z := by
      rintro ⟨a', z'⟩ e'
      obtain rfl : a' = a := by
        by_contra hne
        exact disjoint_left.1 (C.disjoint_range_pushed d hne) ⟨z', e'⟩ ⟨z, rfl⟩
      rw [(C.isOpenEmbedding_pushed d a').injective e']
    exact key _ hx.choose_spec
  have hWU : ∀ x ∈ C.seamRegion d 1, W x = 1 := fun x hxU => by
    by_cases hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x
    · obtain ⟨⟨a, z⟩, rfl⟩ := hx
      rw [hWp]
      exact hA1 a z hxU
    · simp only [W, dif_neg hx]
  have hout : ∀ x ∉ C.seamRegion d 1, ∃ a z, C.pushed d a z = x := fun x hx => by
    have hm : x ∈ ⋃ a, range (C.pushed d a) := by
      rw [iUnion_range_pushed]
      exact fun hm => hx (seamMiddle_subset_seamRegion one_pos hm)
    obtain ⟨a, z, hz⟩ := mem_iUnion.1 hm
    exact ⟨a, z, hz⟩
  have hWs : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => W x i j := fun i j x => by
    by_cases hx : x ∈ C.seamRegion d 1
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_seamRegion 1).mem_nhds hx] with y hy
      rw [hWU y hy]
    · obtain ⟨a, z, rfl⟩ := hout x hx
      refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff
        (f := fun x => W x i j)).1 ?_
      rw [show (fun x => W x i j) ∘ C.pushed d a = fun z => A a z i j from
        funext fun w => by simp only [comp_apply, hWp]]
      exact hAs a i j z
  have hWd : ∀ x, 0 < (W x).det := fun x => by
    by_cases hx : x ∈ C.seamRegion d 1
    · simp [hWU x hx]
    · obtain ⟨a, z, rfl⟩ := hout x hx
      rw [hWp]
      exact hAd a z
  let e0 : Fin 3 → M.Field := fun i x => ∑ j, W x i j • g j x
  have he0 : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e0 univ :=
    isLocalFrameOn_sum_smul hg hWs fun x => (hWd x).ne'.isUnit
  have hposit : ∀ x, ((he0.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x := fun x => by
    refine (orientation_eq_of_det_frameMatrix_pos _ hg he0 ?_).trans (hgpos x)
    rw [frameMatrix_eq_of_forall_eq_sum_smul hg (A := W x) fun _ => rfl]
    exact hWd x
  have hadapt : ∀ k, IsAdaptedFrame (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 e0 (φ k) :=
    fun k => ⟨(hφ k).angle_across, (hφ k).angle_period, fun y hy j => by
      have hW : e0 j (C.seamCollar d k y) = g j (C.seamCollar d k y) := by
        simp [e0, hWU _ (mem_iUnion.2 ⟨k, mem_image_of_mem _ hy⟩), Matrix.one_apply]
      rw [hW]
      exact (hφ k).apply_eq y hy j⟩
  have hpush' : ∀ a z i,
      (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (e a i z) : EuclideanSpace ℝ (Fin 3)) =
        stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i (C.pushed d a z) •
          (e0 i (C.pushed d a z) : EuclideanSpace ℝ (Fin 3)) := fun a z i =>
    (hpush a z i).trans (by simp only [e0, hWp])
  -- the field
  let v : M.Field := fun x =>
    if hx : ∃ q : Fin C.numSeams × (Fin 3 → ℝ), q.2 ∈ slab 1 ∧ C.seamCollar d q.1 q.2 = x then
      ∑ j, (![Real.cos (φ hx.choose.1 hx.choose.2), Real.sin (φ hx.choose.1 hx.choose.2), 0] :
        Fin 3 → ℝ) j • e0 j x
    else if hx' : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x then
      ∑ j, direction (he hx'.choose.1) (d hx'.choose.1).endField hx'.choose.2 j • e0 j x
    else 0
  have hvU : ∀ k, ∀ y ∈ slab 1, v (C.seamCollar d k y) =
      ∑ j, (![Real.cos (φ k y), Real.sin (φ k y), 0] : Fin 3 → ℝ) j •
        e0 j (C.seamCollar d k y) := fun k y hy => by
    have hx : ∃ q : Fin C.numSeams × (Fin 3 → ℝ),
        q.2 ∈ slab 1 ∧ C.seamCollar d q.1 q.2 = C.seamCollar d k y := ⟨(k, y), hy, rfl⟩
    simp only [v, dif_pos hx]
    obtain ⟨hq, hqe⟩ := hx.choose_spec
    have key : ∀ q : Fin C.numSeams × (Fin 3 → ℝ), q.2 ∈ slab 1 →
        C.seamCollar d q.1 q.2 = C.seamCollar d k y →
        Real.cos (φ q.1 q.2) = Real.cos (φ k y) ∧ Real.sin (φ q.1 q.2) = Real.sin (φ k y) := by
      rintro ⟨k', y'⟩ hy' e'
      obtain rfl : k' = k := h.eq_of_seamCollar_eq e'
      obtain ⟨m, hm⟩ := (hφ k').angle_period _
        (((isTorusCollar_seamCollar k' 1).eq_iff y hy y' hy').1 e'.symm)
      have e2 : φ k' y' = φ k' y + m * (2 * Real.pi) := by
        rw [← hm, map_sub]
        ring
      exact ⟨by rw [e2, Real.cos_add_int_mul_two_pi], by rw [e2, Real.sin_add_int_mul_two_pi]⟩
    obtain ⟨hc, hs⟩ := key _ hq hqe
    rw [hc, hs]
  have hvfield : ∀ k, ∀ y ∈ slab 1, (v (C.seamCollar d k y) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single 0 1) := fun k y hy => by
    let D : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l =>
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single l 1)
    refine (hvU k y hy).trans (Eq.trans ?_ (sum_axisTurn_smul_sum (φ k y) D 0))
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg₂ (fun (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) => c • w) ?_
      ((hadapt k).apply_eq y hy j)
    fin_cases j <;> simp [axisTurn]
  have hvdir : ∀ a z, direction he0 v (C.pushed d a z) = direction (he a) (d a).endField z :=
    fun a z => by
    by_cases hz : C.pushed d a z ∈ C.seamRegion d 1
    · obtain ⟨i, u, hu, rfl⟩ := (h.pushed_mem_seamRegion_iff a z).1 hz
      obtain ⟨k, y, ε, hy, hε, -, -, hxy, hd⟩ := h.exists_mfderiv_pushed_flatField a i hu
      set z := (P a).endMap i ((d a).endCoord i) u
      set m : Fin 3 → ℝ := ![Real.cos (φ k y), Real.sin (φ k y), 0]
      have hflat : flatField (d a).isFrame (d a).endField 0 z = ∑ j, m j • e a j z := by
        refine (C.isLocalDiffeomorph_pushed d a z).mfderivToContinuousLinearEquiv
          (by simp) |>.injective ?_
        show mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z _ = mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z _
        refine (hd 0).trans ?_
        rw [← hvfield k y hy, hε, mul_one]
        refine Eq.trans ?_ (map_sum (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z) _ _).symm
        rw [hxy, hvU k y hy, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Eq.trans ?_ (map_smul (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z) _ _).symm
        rw [hpush' a z j, hxy]
        fin_cases j <;> simp [m, stretchFactor]
      set Q := frameMatrix (d a).isFrame (e a) z
      have hQ : Qᵀ * Q = 1 := mul_eq_one_comm.1 (horth a z)
      have hm : direction (d a).isFrame (d a).endField z = Qᵀ *ᵥ m := by
        have h0 : flatField (d a).isFrame (d a).endField 0 z =
            ∑ l, direction (d a).isFrame (d a).endField z l • (d a).frame l z := by
          simp [flatField, axisTurn, Fin.sum_univ_three]
          have hx : 0 < (d a).exhaustion z := by
            have hu2 : 0 < u 2 := pos_of_lt_seamPush (by linarith)
            rw [show z = (P a).endMap i ((d a).endCoord i) u from rfl,
              (d a).exhaustion_endMap _ hu2]
            exact hu2
          simp [(d a).direction_two z hx]
        have h1 : flatField (d a).isFrame (d a).endField 0 z =
            ∑ l, (Qᵀ *ᵥ m) l • (d a).frame l z := by
          rw [hflat]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sum_frameMatrix_smul (d a).isFrame (e a) j z, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_smul, mul_comm]
        funext l
        have h2 := congrArg ((d a).isFrame.coeff l z) (h0.symm.trans h1)
        exact ((d a).isFrame.coeff_sum_smul (mem_univ z) _ l).symm.trans
          (h2.trans ((d a).isFrame.coeff_sum_smul (mem_univ z) _ l))
      rw [direction_eq_mulVec (d a).isFrame (he a) (horth a z), hm, Matrix.mulVec_mulVec, horth a z,
        Matrix.one_mulVec, hxy]
      exact (hadapt k).direction_apply hy (hvfield k y hy)
    · refine direction_sum_direction_smul he0 (he a) (d a).endField z ?_
      have hnot : ¬ ∃ q : Fin C.numSeams × (Fin 3 → ℝ),
          q.2 ∈ slab 1 ∧ C.seamCollar d q.1 q.2 = C.pushed d a z :=
        fun ⟨q, hq, hqe⟩ => hz (mem_iUnion.2 ⟨q.1, q.2, hq, hqe⟩)
      have hx' : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z := ⟨⟨a, z⟩, rfl⟩
      simp only [v, dif_neg hnot, dif_pos hx']
      have key : ∀ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z →
          direction (he q.1) (d q.1).endField q.2 = direction (he a) (d a).endField z := by
        rintro ⟨a', z'⟩ e'
        obtain rfl : a' = a := by
          by_contra hne
          exact disjoint_left.1 (C.disjoint_range_pushed d hne) ⟨z', e'⟩ ⟨z, rfl⟩
        rw [(C.isOpenEmbedding_pushed d a').injective e']
      rw [key _ hx'.choose_spec]
  exact ⟨{ frame := e0, isFrame := he0, orientation_eq := hposit, angle := φ,
           isAdaptedFrame := hadapt, field := v, field_seamCollar := hvfield, pieceFrame := e,
           isFrame_piece := he, frameMatrix_mul_transpose := horth, det_frameMatrix := hdet,
           mfderiv_pushed := hpush', direction_pushed := hvdir }⟩

end IsMatched

end SeibergWitten.TorsionSide.TorusCut

end

/-
The monopole data of a flat cylinder.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelSolution
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.FlatCylinder
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.TurnedFrame

/-!
# The data of a flat cylinder

The frame of a flat cylinder turned about its second field by half a turn from the lower end to
the upper one is flat up to rotation on both ends, with the same last field pointing out along
them.  The first field of the flat frame is parallel in it, so with the perturbation dual to its
direction the constant spinor is a solution everywhere.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.FlatCylinder.preData`: the data.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Manifold Module AlgebraicTopology Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.FlatCylinder

open Cylinder

/-- The angle at a height: a half turn below, none above. -/
def heightAngle (t : ℝ) : ℝ :=
  Real.pi * (1 - Real.smoothTransition (t + 1 / 2))

/-- The exhaustion at a height: the distance beyond a half, far out. -/
def heightExhaustion (t : ℝ) : ℝ :=
  (2 * Real.smoothTransition (t + 1 / 2) - 1) * t - 1 / 2

theorem contDiff_heightAngle : ContDiff ℝ ∞ heightAngle :=
  contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))

theorem contDiff_heightExhaustion : ContDiff ℝ ∞ heightExhaustion :=
  ((((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub
      contDiff_const).mul contDiff_id).sub contDiff_const)

theorem heightAngle_of_le {t : ℝ} (h : 1 / 2 ≤ t) :
    heightAngle t = 0 ∧ heightExhaustion t = t - 1 / 2 := by
  have hs := Real.smoothTransition.one_of_one_le (x := t + 1 / 2) (by linarith)
  constructor <;> simp only [heightAngle, heightExhaustion, hs] <;> ring

theorem heightAngle_of_le_neg {t : ℝ} (h : t ≤ -(1 / 2)) :
    heightAngle t = Real.pi ∧ heightExhaustion t = -t - 1 / 2 := by
  have hs := Real.smoothTransition.zero_of_nonpos (x := t + 1 / 2) (by linarith)
  constructor <;> simp only [heightAngle, heightExhaustion, hs] <;> ring

theorem heightExhaustion_pos_iff (t : ℝ) : 0 < heightExhaustion t ↔ 1 / 2 < |t| := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra ht
    push Not at ht
    have h0 := Real.smoothTransition.nonneg (t + 1 / 2)
    have h1 := Real.smoothTransition.le_one (t + 1 / 2)
    have h2 : |2 * Real.smoothTransition (t + 1 / 2) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h3 := le_of_abs_le ((abs_mul _ _).trans_le
      (mul_le_mul h2 ht (abs_nonneg t) zero_le_one))
    simp only [heightExhaustion] at h
    linarith
  · rcases lt_abs.1 h with h' | h'
    · rw [(heightAngle_of_le h'.le).2]
      linarith
    · rw [(heightAngle_of_le_neg (by linarith)).2]
      linarith

/-- A bound of the derivative of a function which is affine far out. -/
theorem exists_bound_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {c d : ℝ}
    (hc : ∀ t, 1 / 2 < t → HasDerivAt F c t) (hd : ∀ t, t < -(1 / 2) → HasDerivAt F d t) :
    ∃ B, ∀ t, |deriv F t| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (hF.continuous_deriv (by simp)).continuousOn
  refine ⟨max B (max |c| |d|), fun t => ?_⟩
  by_cases h1 : 1 / 2 < t
  · rw [(hc t h1).deriv]
    exact (le_max_left _ _).trans (le_max_right _ _)
  by_cases h2 : t < -(1 / 2)
  · rw [(hd t h2).deriv]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hB t ⟨le_of_not_gt h2, le_of_not_gt h1⟩).trans (le_max_left _ _)

variable {W : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ W.H} {x : Fin n → ℝ}
  (K : W.FlatCylinder b x)

/-- The angle of the model frame. -/
def angle (p : W.carrier) : ℝ :=
  heightAngle (K.height p)

/-- The exhaustion. -/
def exhaustion (p : W.carrier) : ℝ :=
  heightExhaustion (K.height p)

theorem contMDiff_angle : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ K.angle :=
  contDiff_heightAngle.comp_contMDiff K.contMDiff_height

theorem contMDiff_exhaustion : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ K.exhaustion :=
  contDiff_heightExhaustion.comp_contMDiff K.contMDiff_height

/-- The model frame. -/
def modelFrame : Fin 3 → W.Field :=
  turnedFrame K.frame K.angle

theorem isModelFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ K.modelFrame univ :=
  isLocalFrameOn_turnedFrame K.isFrame K.contMDiff_angle

theorem orientation_modelFrame (p : W.carrier) :
    ((K.isModelFrame.toBasisAt (mem_univ p)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = W.orientation.toFun p := by
  rw [← K.orientation_eq p, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have h1 := Basis.det_sum_smul (K.isFrame.toBasisAt (mem_univ p)) (turnMatrix (K.angle p))
  simp only [K.isFrame.toBasisAt_coe, (turnMatrix_orthogonal _).2] at h1
  refine lt_of_lt_of_eq zero_lt_one (h1.symm.trans ?_)
  congr 1
  funext i
  simp [IsLocalFrameOn.toBasisAt_coe]
  rfl

/-- The derivatives of a function of the height along the flat frame. -/
theorem frameDeriv_comp_height {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (k : Fin 3) (p : W.carrier) :
    frameDeriv K.frame k (fun q => F (K.height q)) p =
      deriv F (K.height p) * (Pi.single 2 1 : Fin 3 → ℝ) k := by
  obtain ⟨y, rfl⟩ := K.surjective_cover p
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun q => F (K.height q)) (K.cover y) :=
    (hF.comp_contMDiff K.contMDiff_height).mdifferentiableAt (by simp)
  have hcomp : (fun q => F (K.height q)) ∘ K.cover = fun z => F (z 2) :=
    funext fun z => congrArg F (K.height_cover z)
  have hd : HasFDerivAt (fun z : Fin 3 → ℝ => F (z 2))
      (deriv F (y 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y :=
    (hF.differentiable (by simp) (y 2)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply 2 y)
  have hc := mfderiv_comp y hG (K.contMDiff_cover.mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at hc
  have hk := DFunLike.congr_fun hc.symm (Pi.single k 1 : Fin 3 → ℝ)
  show mfderiv (𝓡 3) 𝓘(ℝ) (fun q => F (K.height q)) (K.cover y) (K.frame k (K.cover y)) = _
  rw [← K.mfderiv_cover, K.height_cover]
  refine hk.trans ?_
  show deriv F (y 2) * (Pi.single k 1 : Fin 3 → ℝ) 2 = _
  fin_cases k <;> simp

theorem frameDeriv_angle {p : W.carrier} {k : Fin 3} (hk : k ≠ 2) :
    frameDeriv K.frame k K.angle p = 0 :=
  (K.frameDeriv_comp_height contDiff_heightAngle k p).trans (by simp [hk])

theorem isParallelRegion : IsParallelRegion K.isModelFrame (K.frame 0) univ :=
  isParallelRegion_turnedFrame K.isFrame K.contMDiff_angle (fun _ _ hk => K.frameDeriv_angle hk)
    K.structureFunction_eq_zero

theorem exists_bound_structureFunction :
    ∃ N, ∀ p i j k, |structureFunction K.isModelFrame i j k p| ≤ N := by
  obtain ⟨B, hB⟩ := exists_bound_deriv contDiff_heightAngle (c := 0) (d := 0)
    (fun t ht => (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (heightAngle_of_le hs.le).1))
    (fun t ht => (hasDerivAt_const t Real.pi).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds ht] with s hs using (heightAngle_of_le_neg hs.le).1))
  refine ⟨2 * B, fun p i j k => abs_structureFunction_turnedFrame_le K.isFrame K.contMDiff_angle
    (fun _ _ hk => K.frameDeriv_angle hk) K.structureFunction_eq_zero (fun q => ?_) p i j k⟩
  show |frameDeriv K.frame 2 (fun q => heightAngle (K.height q)) q| ≤ B
  rw [K.frameDeriv_comp_height contDiff_heightAngle]
  simpa using hB _

/-- The derivatives of a function of the height along the model frame. -/
theorem exists_bound_frameDeriv_exhaustion :
    ∃ B, ∀ p i, |frameDeriv K.modelFrame i K.exhaustion p| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_deriv contDiff_heightExhaustion (c := 1) (d := -1)
    (fun t ht => ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (heightAngle_of_le hs.le).2))
    (fun t ht => ((hasDerivAt_id t).neg.sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds ht] with s hs using (heightAngle_of_le_neg hs.le).2))
  refine ⟨B, fun p i => ?_⟩
  have h : frameDeriv K.modelFrame i K.exhaustion p =
      turnMatrix (K.angle p) i 2 * deriv heightExhaustion (K.height p) := by
    rw [frameDeriv_eq_sum_frameMatrix_smul K.isFrame K.modelFrame i]
    simp only [modelFrame, frameMatrix_turnedFrame K.isFrame, Fin.sum_univ_three,
      show K.exhaustion = fun q => heightExhaustion (K.height q) from rfl,
      K.frameDeriv_comp_height contDiff_heightExhaustion]
    simp
  rw [h, abs_mul]
  have ht : |turnMatrix (K.angle p) i 2| ≤ 1 := by
    fin_cases i <;> simp [turnMatrix, Real.abs_sin_le_one, Real.abs_cos_le_one]
  exact (mul_le_mul ht (hB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

/-- The part of bounded height is compact. -/
theorem isCompact_height_le (T : ℝ) : IsCompact {p | |K.height p| ≤ T} := by
  obtain ⟨R, hR⟩ := K.exists_box
  refine ((isCompact_univ_pi fun i : Fin 3 => isCompact_Icc
    (a := ![-R, -R, -T] i) (b := ![R, R, T] i)).image
      K.contMDiff_cover.continuous).of_isClosed_subset
    (isClosed_le K.contMDiff_height.continuous.abs continuous_const)
    fun p (hp : |K.height p| ≤ T) => ?_
  obtain ⟨y, rfl⟩ := K.surjective_cover p
  rw [K.height_cover] at hp
  obtain ⟨l, hl, h0, h1⟩ := hR y
  refine ⟨y + l, fun i _ => ?_, K.cover_add l hl y⟩
  have h2 : (y + l) 2 = y 2 := by simp [K.periods_two l hl]
  fin_cases i
  · exact abs_le.1 h0
  · exact abs_le.1 h1
  · exact abs_le.1 (h2.symm ▸ hp)

theorem isCompact_exhaustion_le (T : ℝ) : IsCompact {p | K.exhaustion p ≤ T} := by
  refine (K.isCompact_height_le (max T 0 + 1 / 2)).of_isClosed_subset
    (isClosed_le K.contMDiff_exhaustion.continuous continuous_const) fun p (hp : _ ≤ T) => ?_
  show |K.height p| ≤ _
  by_cases h : 1 / 2 < |K.height p|
  · rcases lt_abs.1 h with h' | h'
    · rw [exhaustion, (heightAngle_of_le h'.le).2] at hp
      rw [abs_of_pos (by linarith)]
      linarith [le_max_left T 0]
    · rw [exhaustion, (heightAngle_of_le_neg (by linarith)).2] at hp
      rw [abs_of_neg (by linarith)]
      linarith [le_max_left T 0]
  · linarith [le_max_right T 0]

/-- Far out the angle is locally constant, and the turned fields are the flat ones up to sign. -/
theorem exists_sign {p : W.carrier} (hp : 0 < K.exhaustion p) :
    ∃ s : ℝ, K.angle =ᶠ[𝓝 p] (fun _ => K.angle p) ∧
      (0 < K.height p → s = 1) ∧ (K.height p < 0 → s = -1) ∧
      ∀ᶠ q in 𝓝 p, ∀ i, flatField K.isModelFrame (K.frame 0) i q =
        (![1, s, s] : Fin 3 → ℝ) i • K.frame i q := by
  have hd : ∀ q, direction K.isModelFrame (K.frame 0) q =
      ![Real.cos (K.angle q), 0, -Real.sin (K.angle q)] := direction_turnedFrame K.isFrame
  rcases lt_abs.1 ((heightExhaustion_pos_iff _).1 hp) with h | h
  · have hev : ∀ᶠ q in 𝓝 p, 1 / 2 < K.height q :=
      K.contMDiff_height.continuous.continuousAt.eventually (Ioi_mem_nhds h)
    refine ⟨1, ?_, fun _ => rfl, fun h' => absurd h (by linarith), ?_⟩
    · filter_upwards [hev] with q hq
      simp only [angle, (heightAngle_of_le hq.le).1, (heightAngle_of_le h.le).1]
    · filter_upwards [hev] with q hq i
      simp only [flatField, hd]
      simp only [modelFrame, turnedFrame, angle, (heightAngle_of_le hq.le).1]
      fin_cases i <;> simp [axisTurn, turnMatrix, Fin.sum_univ_three]
  · have h : K.height p < -(1 / 2) := by linarith
    have hev : ∀ᶠ q in 𝓝 p, K.height q < -(1 / 2) :=
      K.contMDiff_height.continuous.continuousAt.eventually (Iio_mem_nhds h)
    refine ⟨-1, ?_, fun h' => absurd h (by linarith), fun _ => rfl, ?_⟩
    · filter_upwards [hev] with q hq
      simp only [angle, (heightAngle_of_le_neg hq.le).1, (heightAngle_of_le_neg h.le).1]
    · filter_upwards [hev] with q hq i
      simp only [flatField, hd]
      simp only [modelFrame, turnedFrame, angle, (heightAngle_of_le_neg hq.le).1]
      fin_cases i <;> simp [axisTurn, turnMatrix, Fin.sum_univ_three]

theorem isEndField_frame : IsEndField K.isModelFrame (K.frame 0) (K.frame 0) where
  contMDiff := contMDiff_totalSpace_of_isLocalFrameOn K.isFrame 0
  ne_zero p := (K.isFrame.linearIndependent (mem_univ p)).ne_zero 0
  exists_compact := ⟨∅, isCompact_empty, fun _ _ => rfl⟩

theorem isRotatedFlatRegion :
    IsRotatedFlatRegion K.isModelFrame (K.frame 0) {p | 0 < K.exhaustion p} where
  isOpen := isOpen_lt continuous_const K.contMDiff_exhaustion.continuous
  contMDiffOn_direction := K.isParallelRegion.contMDiffOn_direction.mono (subset_univ _)
  direction_two p hp := by
    rw [show direction K.isModelFrame (K.frame 0) p = _ from direction_turnedFrame K.isFrame p]
    rcases lt_abs.1 ((heightExhaustion_pos_iff _).1 hp) with h | h
    · simp [angle, (heightAngle_of_le h.le).1]
    · simp [angle, (heightAngle_of_le_neg (show K.height p ≤ -(1 / 2) by linarith)).1]
  sum_direction_sq p _ := by
    rw [show direction K.isModelFrame (K.frame 0) p = _ from direction_turnedFrame K.isFrame p]
    simp [Fin.sum_univ_three]
  frameDeriv_direction p hp := by
    obtain ⟨s, hs, -⟩ := K.exists_sign hp
    show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction K.isModelFrame (K.frame 0)) p _ = 0
    rw [Filter.EventuallyEq.mfderiv_eq (show direction K.isModelFrame (K.frame 0) =ᶠ[𝓝 p]
      fun _ => ![Real.cos (K.angle p), 0, -Real.sin (K.angle p)] by
        filter_upwards [hs] with q hq
        rw [show direction K.isModelFrame (K.frame 0) q = _ from direction_turnedFrame K.isFrame q,
          hq]), mfderiv_const]
    rfl
  mlieBracket_flatField p hp i j := by
    obtain ⟨s, -, -, -, hs⟩ := K.exists_sign hp
    have hev : ∀ i, flatField K.isModelFrame (K.frame 0) i =ᶠ[𝓝 p]
        ((![1, s, s] : Fin 3 → ℝ) i • K.frame i) := fun i => hs.mono fun q hq => hq i
    have hfd : ∀ i, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
        (fun q => (⟨q, K.frame i q⟩ : TangentBundle (𝓡 3) W.carrier)) p := fun i =>
      (contMDiff_totalSpace_of_isLocalFrameOn K.isFrame i).mdifferentiableAt (by simp)
    rw [(hev i).mlieBracket_vectorField_eq (hev j)]
    rw [VectorField.mlieBracket_const_smul_left (hfd i),
      VectorField.mlieBracket_const_smul_right (hfd j),
      K.isFrame.coeff_sum_eq (VectorField.mlieBracket (𝓡 3) (K.frame i) (K.frame j)) (mem_univ p),
      Finset.sum_eq_zero fun l _ => by
        rw [show K.isFrame.coeff l p (VectorField.mlieBracket (𝓡 3) (K.frame i) (K.frame j) p) = 0
          from K.structureFunction_eq_zero i j l p, zero_smul]]
    simp

/-- The coordinates of the ends. -/
def endCoord (i : Fin W.numEnds) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  if i = K.top then K.topCoord else K.bottomCoord

theorem exhaustion_torusEnd (i : Fin W.numEnds) (q : Torus × ℝ) (hq : 0 < q.2) :
    K.exhaustion (W.torusEnd i q) = q.2 := by
  rcases K.eq_or i with rfl | rfl
  · rw [exhaustion, K.height_top q hq.le, (heightAngle_of_le (by linarith)).2, add_sub_cancel_right]
  · rw [exhaustion, K.height_bottom q hq.le, (heightAngle_of_le_neg (by linarith)).2]
    ring

theorem exhaustion_pos_iff (p : W.carrier) :
    0 < K.exhaustion p ↔ ∃ i q, 0 < q.2 ∧ W.torusEnd i q = p := by
  refine ⟨fun h => K.exists_of_height p ((heightExhaustion_pos_iff _).1 h), ?_⟩
  rintro ⟨i, q, hq, rfl⟩
  rwa [K.exhaustion_torusEnd i q hq]

theorem endCoord_two (i : Fin W.numEnds) (y : Fin 3 → ℝ) : K.endCoord i y 2 = y 2 := by
  rw [endCoord]
  split_ifs
  exacts [K.topCoord_two y, K.bottomCoord_two y]

theorem dense_endCoord (i : Fin W.numEnds) :
    Dense (range fun k : ℤ × ℤ => (K.endCoord i).symm ![(k.1 : ℝ), k.2, 0] 1) := by
  rw [endCoord]
  split_ifs
  exacts [K.dense_top, K.dense_bottom]

/-- The derivative of the cover after an affine map. -/
theorem mfderiv_cover_comp {g : (Fin 3 → ℝ) → W.carrier} {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    {c y : Fin 3 → ℝ} {k : Fin 3} {σ : ℝ} (hg : g =ᶠ[𝓝 y] fun z => K.cover (L z + c))
    (hL : L (Pi.single k 1) = σ • Pi.single k 1) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g y (Pi.single k 1) = σ • K.frame k (g y) := by
  have hA : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun z => L z + c) y L :=
    hasMFDerivAt_iff_hasFDerivAt.2 (L.hasFDerivAt.add_const c)
  rw [hg.mfderiv_eq, hg.eq_of_nhds]
  rw [show mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (fun z => K.cover (L z + c)) y =
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) K.cover (L y + c)).comp L from
    ((K.contMDiff_cover.mdifferentiableAt (by simp)).hasMFDerivAt.comp y hA).mfderiv]
  refine (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) K.cover (L y + c)) hL).trans ?_
  rw [← K.mfderiv_cover]
  exact map_smul _ _ _

/-- The coordinate fields of an end are constant multiples of the flat ones. -/
theorem exists_mfderiv_endMap (i : Fin W.numEnds) : ∃ s : ℝ, ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (W.endMap i (K.endCoord i)) y (Pi.single k 1) =
        (![1, s, s] : Fin 3 → ℝ) k • K.frame k (W.endMap i (K.endCoord i) y) ∧
      flatField K.isModelFrame (K.frame 0) k (W.endMap i (K.endCoord i) y) =
        (![1, s, s] : Fin 3 → ℝ) k • K.frame k (W.endMap i (K.endCoord i) y) := by
  have hopen : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ᶠ z in 𝓝 y, 0 < z 2 := fun y hy =>
    (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hy
  rcases K.eq_or i with rfl | rfl
  · have he : K.endCoord K.top = K.topCoord := if_pos rfl
    refine ⟨1, fun y hy k => ⟨K.mfderiv_cover_comp
      (L := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (c := ![0, 0, 1 / 2]) ?_ ?_, ?_⟩⟩
    · filter_upwards [hopen y hy] with z hz
      rw [he, K.endMap_top z hz.le]
      exact congrArg K.cover (funext fun l => by fin_cases l <;> simp)
    · fin_cases k <;> simp
    · have hh : 1 / 2 < K.height (W.endMap K.top (K.endCoord K.top) y) := by
        rw [he, K.endMap_top y hy.le, K.height_cover]
        simpa using hy
      obtain ⟨s, -, hs, -, hev⟩ := K.exists_sign ((heightExhaustion_pos_iff _).2
        (hh.trans_le (le_abs_self _)))
      rw [hev.self_of_nhds k, hs (lt_trans one_half_pos hh)]
  · have he : K.endCoord K.bottom = K.bottomCoord := if_neg K.top_ne_bottom.symm
    refine ⟨-1, fun y hy k => ⟨K.mfderiv_cover_comp (L := ContinuousLinearMap.pi fun l =>
      (![1, -1, -1] : Fin 3 → ℝ) l • ContinuousLinearMap.proj l) (c := ![0, 0, -(1 / 2)]) ?_ ?_,
      ?_⟩⟩
    · filter_upwards [hopen y hy] with z hz
      rw [he, K.endMap_bottom z hz.le]
      refine congrArg K.cover (funext fun l => ?_)
      fin_cases l <;> simp [sub_eq_add_neg]
    · funext l
      fin_cases k <;> fin_cases l <;> simp
    · have hh : K.height (W.endMap K.bottom (K.endCoord K.bottom) y) < -(1 / 2) := by
        rw [he, K.endMap_bottom y hy.le, K.height_cover]
        simp
        linarith
      obtain ⟨s, -, -, hs, hev⟩ := K.exists_sign ((heightExhaustion_pos_iff _).2
        ((lt_neg_of_lt_neg hh).trans_le (neg_le_abs _)))
      rw [hev.self_of_nhds k, hs (hh.trans (neg_lt_zero.2 one_half_pos))]

/-- A one-form on a combination of fields. -/
theorem oneForm_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (μ : V [⋀^Fin 1]→L[ℝ] ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → V) :
    μ (fun _ => ∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k * μ (fun _ => v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.map_coord_zero (i := 0) (m := fun _ : Fin 1 => (0 : V)) rfl
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    have hu : ∀ v : V, (fun _ : Fin 1 => v) = Function.update (fun _ => (0 : V)) 0 v := fun v =>
      funext fun l => by fin_cases l; simp
    rw [hu, hu (v k), hu (∑ l ∈ s, c l • v l), μ.map_update_add, μ.map_update_smul, smul_eq_mul]

/-- The perturbation. -/
def form : W.TwoForm :=
  frameTwoForm K.isModelFrame fun p => direction K.isModelFrame (K.frame 0) p

theorem form_apply (p : W.carrier) (k : Fin 3) :
    K.form p ![K.modelFrame (k + 1) p, K.modelFrame (k + 2) p] =
      1 * direction K.isModelFrame (K.frame 0) p k := by
  rw [one_mul]
  exact frameTwoForm_apply_succ _ _ p k

/-- The constant configuration. -/
def reference (_ : W.carrier) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (((2 * √1 : ℝ) : ℍ[ℝ]), 0)

theorem seibergWittenAt_reference (p : W.carrier) :
    seibergWittenAt K.isModelFrame (K.frame 0) K.form p
      (reference p, fun i => frameDeriv K.modelFrame i reference p) = 0 := by
  rw [show (fun i => frameDeriv K.modelFrame i (reference (W := W)) p) = fun _ => 0 from
    funext fun i => frameDeriv_fun_const _ i _ p]
  exact (K.isParallelRegion.isParallelAt p (mem_univ p)).seibergWittenAt_constant
    (fun i l => areaComponent_turnedFrame K.isFrame K.contMDiff_angle
      (fun _ _ hk => K.frameDeriv_angle hk) i l p) zero_le_one (K.form_apply p)

/-- **The data of a flat cylinder.** -/
def preData : W.PreData b where
  frame := K.modelFrame
  isFrame := K.isModelFrame
  orientation_eq := K.orientation_modelFrame
  exhaustion := K.exhaustion
  contMDiff_exhaustion := K.contMDiff_exhaustion
  exhaustion_pos_iff := K.exhaustion_pos_iff
  exhaustion_torusEnd := K.exhaustion_torusEnd
  endField := K.frame 0
  isEndField := K.isEndField_frame
  isRotatedFlatRegion := K.isRotatedFlatRegion
  endCoord := K.endCoord
  endCoord_two := K.endCoord_two
  mfderiv_endMap i y hy k := by
    obtain ⟨s, hs⟩ := K.exists_mfderiv_endMap i
    exact (hs y hy k).1.trans (hs y hy k).2.symm
  dense_periods := K.dense_endCoord
  circleMap := K.circleMap
  contMDiff_circleMap := K.contMDiff_circleMap
  isWindingHom_circleMap := K.isWindingHom_circleMap
  periods := x
  angularForm_eq p _ i := by
    rw [show direction K.isModelFrame (K.frame 0) p = _ from direction_turnedFrame K.isFrame p,
      ← turnMatrix_mulVec_single, Matrix.mulVec_single_one]
    simp only [modelFrame, turnedFrame, oneForm_sum_smul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (x _), ← Finset.mul_sum, K.angularForm_eq]
    simp [Fin.sum_univ_three]
  exists_angularForm_eq i j := by
    obtain ⟨s, hs⟩ := K.exists_mfderiv_endMap i
    obtain ⟨a, ha2, ha⟩ := K.exists_angularForm_eq j
    refine ⟨fun k => (![1, s, s] : Fin 3 → ℝ) k * a k, by simp [ha2], fun y hy k => ?_⟩
    rw [(hs y hy k).2, ← Finset.sum_singleton (fun l => (![1, s, s] : Fin 3 → ℝ) l • K.frame l _) k,
      oneForm_sum_smul, Finset.sum_singleton, ha]
  strength := 1
  strength_pos := one_pos
  form _ := K.form
  form_conjugate _ _ _ := rfl
  form_eq _ _ := rfl
  isSmoothForm_form _ := isSmoothForm_frameTwoForm _ fun i =>
    contMDiff_pi_space.1 (contMDiffOn_univ.1 K.isParallelRegion.contMDiffOn_direction) i
  integral_form _ _ hw hwc := K.isParallelRegion.integral_eq_zero K.form_apply hw hwc
  chamber h := ((h ▸ K.top : Fin 0)).elim0
  finite_form c := (finite_singleton K.form).subset (image_subset_iff.2 fun _ _ => rfl)
  reference := reference
  contMDiff_reference := contMDiff_const
  reference_spinor _ _ := rfl
  reference_equation p _ := K.seibergWittenAt_reference p

end SeibergWitten.TorsionSide.TorusManifold.FlatCylinder

end

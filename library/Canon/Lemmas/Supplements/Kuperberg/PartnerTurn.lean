/-
The two framings of a presented mean differ by a map of degree one to the unit quaternions.
-/
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.MeanMembers
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion
import Canon.Lemmas.Topology.LocalDegree

/-!
# The second framing of a presented mean as a turn of the first

A framed Heegaard diagram presents the mean of two framings `F` and `G`, which differ in the unit
ball of a chart `χ`. Up to homotopy `G` is the framing `F`, turned at every point of the ball by a
unit quaternion. This map of the ball to the unit quaternions is one near the boundary of the ball
and takes the value `-1` at the centre only, with an invertible differential.

## Main results

* `Supplements.partnerUnit`: the unit quaternions.
* `Supplements.partnerUnit_eq_neg_one_iff`, `Supplements.hasFDerivAt_vec_partnerUnit`: they form
  a map of degree one.
* `Supplements.framingHomotopic_rotor_partnerUnit`,
  `Supplements.exists_framingHomotopic_of_isPresentedFraming`: the second framing is the first
  one, turned.
-/

open Manifold Manifold3.KKT Metric Module FurtherProofs.KuperbergFramed Set Kuperberg
open Kuperberg.IsPresentedFraming (modelCombing)
open scoped ContDiff Quaternion

noncomputable section

namespace Supplements

/-- The unit quaternion which turns the frame of a partner at the point `v` of the chart. -/
def partnerUnit (v : VecThree) : ℍ[ℝ] := ‖partnerTurn v‖⁻¹ • partnerTurn v

/-- The quaternion has norm one. -/
theorem norm_partnerUnit (v : VecThree) : ‖partnerUnit v‖ = 1 :=
  norm_smul_inv_norm (partnerTurn_ne_zero v)

/-- The quaternion depends continuously on the point. -/
theorem continuous_partnerUnit : Continuous partnerUnit :=
  (continuous_partnerTurn.norm.inv₀ fun v => norm_ne_zero_iff.2 (partnerTurn_ne_zero v)).smul
    continuous_partnerTurn

/-- The quaternion is one near the boundary of the unit ball and outside. -/
theorem partnerUnit_eq_one {v : VecThree} (hv : v ∉ closedBall (0 : VecThree) (3 / 4)) :
    partnerUnit v = 1 := by
  have h1 : 3 / 4 < ‖v‖ := by simpa using hv
  have h2 : partnerTurn v = ((‖v‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [partnerTurn_of_lt_norm h1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    refine Quaternion.ext _ _ ?_ (neg_eq_zero.2 (zero_mul _)) (zero_mul _)
      (neg_eq_zero.2 (zero_mul _))
    change _ - (0 : ℝ) ^ 2 / 4 = _
    rw [Quaternion.re_coe]
    ring
  have h3 : 0 < ‖v‖ ^ 2 := by positivity
  rw [partnerUnit, h2, Quaternion.norm_coe, Real.norm_of_nonneg h3.le, ← Quaternion.coe_smul,
    smul_eq_mul, inv_mul_cancel₀ h3.ne', Quaternion.coe_one]

/-- The rotation by the unit quaternion. -/
theorem rotor_partnerUnit (v : VecThree) :
    rotor (partnerUnit v) = quaternionTurn (partnerTurn v) := by
  rw [← quaternionTurn_smul (inv_ne_zero (norm_ne_zero_iff.2 (partnerTurn_ne_zero v))),
    quaternionTurn, ← partnerUnit, Quaternion.normSq_eq_norm_mul_self, norm_partnerUnit, mul_one,
    inv_one, one_smul]

/-- The unit quaternion near the centre of the ball: its imaginary part is the point, turned about
an axis and stretched. -/
theorem partnerUnit_of_norm_le {v : VecThree} (hv : ‖v‖ ≤ 1 / 2) :
    partnerUnit v = (‖v‖ ^ 2 + 1 / 4)⁻¹ • (((‖v‖ ^ 2 - 1 / 4 : ℝ) : ℍ[ℝ]) +
      imag (rotor (imag (EuclideanSpace.single 1 1)) v)) := by
  have h1 : ‖partnerQuaternion 1 v‖ = ‖v‖ ^ 2 + 1 / 4 := by
    have h2 := normSq_partnerQuaternion 1 v
    rw [Quaternion.normSq_eq_norm_mul_self, ← pow_two, one_pow] at h2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have h3 : partnerQuaternion 1 v = ((‖v‖ ^ 2 - 1 / 4 : ℝ) : ℍ[ℝ]) +
      imag (rotor (imag (EuclideanSpace.single 1 1)) v) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ext <;> simp [partnerQuaternion, rotor_apply, -Quaternion.coe_sub, -Quaternion.coe_add]
  rw [partnerUnit, partnerTurn_of_norm_le hv, h1, h3]

/-- The imaginary part of the unit quaternion near the centre of the ball. -/
theorem vec_partnerUnit {v : VecThree} (hv : ‖v‖ ≤ 1 / 2) :
    vec (partnerUnit v) =
      (‖v‖ ^ 2 + 1 / 4)⁻¹ • rotor (imag (EuclideanSpace.single 1 1)) v := by
  have h (a : ℝ) : vec (a : ℍ[ℝ]) = 0 := by
    ext i
    fin_cases i <;> simp [vec_apply]
  rw [partnerUnit_of_norm_le hv, map_smul, map_add, h, zero_add, vec_imag]

/-- **The unit quaternion takes the value `-1` at the centre of the ball only.** -/
theorem partnerUnit_eq_neg_one_iff {v : VecThree} : partnerUnit v = -1 ↔ v = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : partnerTurn v = -‖partnerTurn v‖ • 1 := by
      rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 (partnerTurn_ne_zero v)) (partnerTurn v),
        ← partnerUnit, h, norm_smul, norm_norm, norm_neg, norm_one, mul_one, smul_neg, neg_smul]
    have h2 := norm_pos_iff.2 (partnerTurn_ne_zero v)
    generalize ‖partnerTurn v‖ = N at h1 h2
    set s := max 0 (min 1 (3 - 4 * ‖v‖)) with hs
    have e0 := congrArg QuaternionAlgebra.re h1
    have e1 := congrArg QuaternionAlgebra.imI h1
    have e2 := congrArg QuaternionAlgebra.imJ h1
    have e3 := congrArg QuaternionAlgebra.imK h1
    have h3 : s ≠ 0 := fun h3 => by
      simp only [partnerTurn, ← hs, h3, partnerQuaternion] at e0
      simp at e0
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i
    fin_cases i
    · simpa [partnerTurn, ← hs, partnerQuaternion, h3] using e1
    · simpa [partnerTurn, ← hs, partnerQuaternion, h3] using e2
    · simpa [partnerTurn, ← hs, partnerQuaternion, h3] using e3
  · rintro rfl
    have h1 : imag 0 = 0 := by ext <;> simp
    rw [partnerUnit_of_norm_le (by simp), map_zero, h1, add_zero, ← Quaternion.coe_smul, norm_zero,
      ← Quaternion.coe_one, ← Quaternion.coe_neg]
    norm_num

/-- The differential of the imaginary part at the centre is invertible. -/
theorem hasFDerivAt_vec_partnerUnit : HasFDerivAt (fun v => vec (partnerUnit v))
    ((4 : ℝ) • rotor (imag (EuclideanSpace.single 1 1))) 0 := by
  have h1 : HasFDerivAt (fun v : VecThree => (‖v‖ ^ 2 + 1 / 4)⁻¹) (0 : VecThree →L[ℝ] ℝ) 0 := by
    have h2 : HasFDerivAt (fun v : VecThree => ‖v‖ ^ 2 + 1 / 4) (0 : VecThree →L[ℝ] ℝ) 0 := by
      simpa using (hasStrictFDerivAt_norm_sq (0 : VecThree)).hasFDerivAt.add_const (1 / 4)
    exact ((hasDerivAt_inv (x := ‖(0 : VecThree)‖ ^ 2 + 1 / 4) (by simp)).comp_hasFDerivAt 0
      h2).congr_fderiv (smul_zero _)
  have h2 := h1.fun_smul (rotor (imag (EuclideanSpace.single 1 1))).hasFDerivAt
  have h3 : HasFDerivAt (fun v : VecThree => (‖v‖ ^ 2 + 1 / 4)⁻¹ •
      rotor (imag (EuclideanSpace.single 1 1)) v) ((4 : ℝ) •
        rotor (imag (EuclideanSpace.single 1 1))) 0 := by
    simpa using h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds (0 : VecThree) (half_pos one_pos)] with v hv
  exact vec_partnerUnit (mem_closedBall_zero_iff.1 hv)

/-- The unit quaternion depends smoothly on the point near the centre of the ball. -/
theorem contDiffOn_partnerUnit : ContDiffOn ℝ ∞ partnerUnit (ball 0 (1 / 2)) := by
  have h1 : ContDiff ℝ ∞ fun v : VecThree => ‖v‖ ^ 2 := contDiff_norm_sq ℝ
  refine (((h1.add contDiff_const).inv fun v => by positivity).smul
    ((contDiff_coe.comp (h1.sub contDiff_const)).add (contDiff_imag.comp
      (rotor (imag (EuclideanSpace.single 1 1))).contDiff))).contDiffOn.congr fun v hv =>
        partnerUnit_of_norm_le (mem_ball_zero_iff.1 hv).le

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The reading of an oriented chart in a framing has positive determinant. -/
theorem det_chartReading_pos (hF : IsFraming o F)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ) (v : VecThree) :
    0 < (chartReading F χ v).det :=
  (det_symm_mfderiv_pos hF (ho v)).trans_eq (det_eq_basis_det (chartReading F χ v)).symm

/-- The change of coordinates has positive determinant. -/
theorem det_chartChange_pos (hF : IsFraming o F)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ) (v : VecThree) :
    0 < (chartChange F χ v).det := by
  have h (X Y : EndThree) : (X * Y).det = X.det * Y.det := LinearMap.det_comp _ _
  have h1 := det_chartReading_pos isFraming_quatFrame equatorChart_preserves v
  have h2 : (chartReading quatFrame equatorChart v).det *
      (Ring.inverse (chartReading quatFrame equatorChart v)).det = 1 := by
    rw [← h, Ring.mul_inverse_cancel _ (isUnit_chartReading equatorChart_preserves v)]
    exact LinearMap.det_id
  rw [chartChange, h]
  exact mul_pos (det_chartReading_pos hF ho v)
    (pos_of_mul_pos_right (h2.symm ▸ one_pos) h1.le)

variable [T2Space M]

/-- A change of frame carried by a chart, conjugated by a family of invertible maps. -/
theorem framingHomotopic_extend_conj (hF : IsFraming o F) (hχ : Topology.IsOpenEmbedding χ)
    {T : VecThree → EndThree} (hT : Continuous T) (hdet : ∀ v, (T v).det = 1) {K : Set VecThree}
    (hK : IsCompact K) (h1 : ∀ v ∉ K, T v = 1) {D : unitInterval × VecThree → EndThree}
    (hD : Continuous D) (hDu : ∀ q, IsUnit (D q)) :
    FramingHomotopic o
      (frameMul F
        (Function.extend χ (fun v => D (0, v) * T v * Ring.inverse (D (0, v))) fun _ => 1))
      (frameMul F
        (Function.extend χ (fun v => D (1, v) * T v * Ring.inverse (D (1, v))) fun _ => 1)) := by
  have hi : Continuous fun q => Ring.inverse (D q) := continuous_iff_continuousAt.2 fun q => by
    obtain ⟨u, hu⟩ := hDu q
    exact (hu ▸ NormedRing.inverse_continuousAt u).comp hD.continuousAt
  have hk := continuous_extend_const_family (T := unitInterval) (z := (1 : EndThree)) hχ
    (f := fun q => D q * T q.2 * Ring.inverse (D q))
    ((hD.mul (hT.comp continuous_snd)).mul hi) hK fun t v hv => by
      dsimp only
      rw [h1 v hv, mul_one, Ring.mul_inverse_cancel _ (hDu _)]
  refine framingHomotopic_frameMul hF hk fun q => ?_
  by_cases h : ∃ v, χ v = q.2
  · obtain ⟨v, hv⟩ := h
    rw [← hv, hχ.injective.extend_apply, det_mul_mul_ringInverse (hDu _), hdet]
    exact one_pos
  · rw [Function.extend_apply' _ _ _ h]
    exact one_pos.trans_eq LinearMap.det_id.symm

/-- **The second framing of a presented mean is the first one, turned.** Let the first vector of a
framing be the left-invariant field in the unit ball of a chart. Then its partner is homotopic to
the framing turned by the unit quaternions `Supplements.partnerUnit` in the ball. -/
theorem framingHomotopic_rotor_partnerUnit (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ)
    (hi : Function.Injective χ) (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hm : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ F (χ v) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) (𝓡 3) χ v (modelCombing v))
    (hG : IsPresentedFraming.IsPartner o F G χ) :
    FramingHomotopic o G
      (frameMul F fun p => rotor (Function.extend χ partnerUnit (fun _ => 1) p)) := by
  have he := isOpenEmbedding_of_preserves hχ hi ho
  -- the partner given by the turn
  obtain ⟨G₀, hG₀, hG₀F⟩ := exists_rightPartner_apply hF hχ hi ho hm
  have h1 := framingHomotopic_frameMul_of_isPartner hχ hi ho hF hF
    (fun v _ => ⟨1, one_pos, (one_smul _ _).symm⟩) hG hG₀F
  rw [show frameMul G₀ (frameRatio F F) = G₀ from funext fun p => LinearEquiv.ext fun v => by
    rw [frameMul_frameRatio_apply, LinearEquiv.symm_apply_apply]] at h1
  refine h1.symm.trans ?_
  -- the turn as a change of frame
  have hT : Continuous fun v => quaternionTurn (partnerTurn v) :=
    continuous_quaternionTurn continuous_partnerTurn partnerTurn_ne_zero
  have hT1 : ∀ v ∉ closedBall (0 : VecThree) (3 / 4), quaternionTurn (partnerTurn v) = 1 :=
    fun v hv => by rw [← rotor_partnerUnit, partnerUnit_eq_one hv, rotor_one]
  have hTd := fun v => det_quaternionTurn (partnerTurn_ne_zero v)
  have h2 : G₀ = frameMul F (Function.extend χ (partnerChange F χ) fun _ => 1) := by
    funext p
    refine LinearEquiv.ext fun w => (hG₀ p w).trans (frameMul_apply F _ ?_ w).symm
    refine bijective_of_det_pos ?_
    by_cases h : ∃ v, χ v = p
    · obtain ⟨v, rfl⟩ := h
      rw [hi.extend_apply, det_partnerChange ho]
      exact one_pos
    · rw [Function.extend_apply' _ _ _ h]
      exact one_pos.trans_eq LinearMap.det_id.symm
  have h3 := framingHomotopic_extend_conj hF he hT hTd (isCompact_closedBall _ _) hT1
    (D := fun q => chartChange F χ ((1 - (q.1 : ℝ)) • q.2))
    ((continuous_chartChange hF hχ).comp (by fun_prop)) fun q => isUnit_chartChange ho _
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ :=
    (chartChange F χ 0).exists_path_of_det_pos (det_chartChange_pos hF ho 0)
  have h4 := framingHomotopic_extend_conj hF he hT hTd (isCompact_closedBall _ _) hT1
    (D := fun q => γ q.1) (by fun_prop) fun q => ContinuousLinearMap.isUnit_iff_bijective.2
      (LinearMap.equivOfDetNeZero _ (hγd q.1)).bijective
  simp only [Icc.coe_zero, Icc.coe_one, sub_zero, sub_self, one_smul, zero_smul, hγ0, hγ1] at h3 h4
  have h5 : (Function.extend χ (fun v => ContinuousLinearMap.id ℝ VecThree *
      quaternionTurn (partnerTurn v) * Ring.inverse (ContinuousLinearMap.id ℝ VecThree))
      fun _ => 1) = fun p => rotor (Function.extend χ partnerUnit (fun _ => 1) p) := by
    funext p
    by_cases h : ∃ v, χ v = p
    · obtain ⟨v, rfl⟩ := h
      rw [hi.extend_apply, hi.extend_apply, rotor_partnerUnit]
      exact (congrArg _ (Ring.inverse_one EndThree)).trans ((mul_one _).trans (one_mul _))
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, rotor_one]
  rw [h5] at h4
  exact h2 ▸ h3.trans h4

/-- The second framing of a mean which a framed Heegaard diagram presents is homotopic to the first
one, turned in a ball by a map of degree one to the unit quaternions. -/
theorem exists_framingHomotopic_of_isPresentedFraming {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsPresentedFraming o F G H₁ H₂ α β) :
    ∃ χ : VecThree → M, Topology.IsOpenEmbedding χ ∧ FramingHomotopic o G
      (frameMul F fun p => rotor (Function.extend χ partnerUnit (fun _ => 1) p)) := by
  obtain ⟨hF, -, -, χ, -, ⟨hχ, hi, ho, -, -, hm, -⟩, hG⟩ := h
  exact ⟨χ, isOpenEmbedding_of_preserves hχ hi ho,
    framingHomotopic_rotor_partnerUnit hF hχ hi ho hm hG⟩

end Supplements

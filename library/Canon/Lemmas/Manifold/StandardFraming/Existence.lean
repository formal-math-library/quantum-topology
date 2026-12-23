/-
Framings of the complement of a point that are standard at infinity.
-/
import Canon.Lemmas.Manifold.StandardFraming.EndChart
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.Manifold.TranslationFilling
import Canon.Manifold.Propagator

/-!
# Framings standard at infinity exist

A closed connected oriented three-manifold with a coframe has a framing of the complement of a point which is
standard at infinity.

A smooth positive frame of the whole manifold is changed by a constant positive matrix, so that
at the point it reads as minus the identity in the end parametrisation.  Near the point it is
then pushed to this constant and from there to the turns `|w|² - 2 w wᵀ`, which are the frame of
translations seen from infinity.

## Main result

* `Manifold.exists_isStandardAtInfinity_of_coframe`.
-/

open Set Module Filter Function Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace StandardFraming

open TranslationFilling

/-- The action of linear equivalences on orientations is functorial. -/
theorem map_trans_apply {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] {n : ℕ} (A : V₁ ≃ₗ[ℝ] V₂) (B : V₂ ≃ₗ[ℝ] V₃)
    (c : _root_.Orientation ℝ V₁ (Fin n)) :
    _root_.Orientation.map (Fin n) (A.trans B) c =
      _root_.Orientation.map (Fin n) B (_root_.Orientation.map (Fin n) A c) := by
  induction c using Module.Ray.ind with
  | h v hv => rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]

variable {e : E3 → X} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
  (σ : (p : X) → E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The frame `σ` read in the chart `e`. -/
def readFrame (w : E3) : E3 ≃ₗ[ℝ] E3 :=
  (σ (e w)).trans
    (show TangentSpace (𝓡 3) (e w) ≃ₗ[ℝ] E3 from
      ((he w).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.symm)

omit [IsManifold (𝓡 3) ∞ X] in
theorem mfderiv_readFrame (w v : E3) :
    mfderiv (𝓡 3) (𝓡 3) e w (readFrame he σ w v) = σ (e w) v := by
  set D := (he w).mfderivToContinuousLinearEquiv (n := ∞) (by simp)
  exact (DFunLike.congr_fun ((he w).mfderivToContinuousLinearEquiv_coe (by simp))
    (D.symm (σ (e w) v))).symm.trans (D.apply_symm_apply _)

theorem contDiff_readFrame (hi : Injective e) (v : E3)
    (hσ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      fun p => (⟨p, σ p v⟩ : TangentBundle (𝓡 3) X)) :
    ContDiff ℝ ∞ fun w => readFrame he σ w v := by
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_partialDiffeomorph_of_injective he hi
  have hmem : ∀ w, e w ∈ Φ.target := fun w => by
    rw [← congrFun hΦ w]
    exact Φ.toPartialEquiv.map_source (by rw [hΦs]; trivial)
  have hinv : ∀ w, Φ.invFun (e w) = w := fun w => by
    rw [← congrFun hΦ w]
    exact Φ.toPartialEquiv.left_inv' (by rw [hΦs]; trivial)
  have ht := Φ.contMDiffOn_invFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    Φ.open_target.uniqueMDiffOn
  have hc := ht.comp_contMDiff (hσ.comp he.contMDiff) fun w => hmem w
  refine contDiff_iff_contDiffAt.2 fun w => contMDiffAt_vectorSpace_iff_contDiffAt.1 ?_
  refine (hc w).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  refine Bundle.TotalSpace.ext (hinv u).symm (heq_of_eq ?_)
  show readFrame he σ u v = mfderivWithin (𝓡 3) (𝓡 3) Φ.invFun Φ.target (e u) (σ (e u) v)
  rw [mfderivWithin_of_isOpen Φ.open_target (hmem u), ← mfderiv_readFrame he σ u v]
  have hd := mfderiv_comp_apply u
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (hmem u))).mdifferentiableAt
      (by simp)) ((he u).contMDiffAt.mdifferentiableAt (by simp)) (readFrame he σ u v)
  rw [show Φ.invFun ∘ e = id from funext hinv, mfderiv_id] at hd
  exact hd

omit [IsManifold (𝓡 3) ∞ X] in
/-- A positive frame reads negatively in a reversing chart. -/
theorem map_readFrame [IsManifold (𝓡 3) 1 X] {o : Orientation (𝓡 3) X} {w : E3}
    (ho : (Orientation.euclidean 3).PreservesAt (-o) e w)
    (hσ : _root_.Orientation.map (Fin (finrank ℝ E3)) (σ (e w)) (Orientation.toFun (Orientation.euclidean 3) 0) = o.toFun (e w)) :
    _root_.Orientation.map (Fin (finrank ℝ E3)) (readFrame he σ w) (Orientation.toFun (Orientation.euclidean 3) 0) = -(Orientation.toFun (Orientation.euclidean 3) 0) := by
  obtain ⟨A, hA, hAo⟩ := ho
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ E3)) A (Orientation.toFun (Orientation.euclidean 3) 0) = -o.toFun (e w) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have hfac : σ (e w) = (readFrame he σ w).trans A := LinearEquiv.ext fun v =>
    ((hA _).trans (mfderiv_readFrame he σ w v)).symm
  refine (_root_.Orientation.map (Fin (finrank ℝ E3)) A).injective ?_
  refine ((map_trans_apply _ _ _).symm.trans ((congrArg
    (fun L => _root_.Orientation.map (Fin (finrank ℝ E3)) L (Orientation.toFun (Orientation.euclidean 3) 0)) hfac).symm.trans hσ)).trans ?_
  refine Eq.trans ?_ (_root_.Orientation.map_neg A (Orientation.toFun (Orientation.euclidean 3) 0)).symm
  exact (neg_neg _).symm.trans (congrArg Neg.neg hAo'.symm)

open scoped Classical in
/-- The turn as a linear equivalence where it is one, the identity elsewhere. -/
def turnEquiv (a : ℝ) (z : E3) : E3 ≃ₗ[ℝ] E3 :=
  if h : 0 < a ^ 2 + ‖z‖ ^ 2 then LinearMap.equivOfDetNeZero (turn a z) (det_turn_neg h).ne
  else LinearEquiv.refl ℝ E3

theorem coe_turnEquiv {a : ℝ} {z : E3} (h : 0 < a ^ 2 + ‖z‖ ^ 2) :
    (turnEquiv a z : E3 →ₗ[ℝ] E3) = turn a z := by
  rw [turnEquiv, dif_pos h]
  unfold LinearMap.equivOfDetNeZero
  exact LinearEquiv.coe_ofIsUnitDet _

theorem contDiff_turn_comp {a : E3 → ℝ} {z : E3 → E3} (ha : ContDiff ℝ ∞ a)
    (hz : ContDiff ℝ ∞ z) (v : E3) : ContDiff ℝ ∞ fun w => turn (a w) (z w) v := by
  have hcross : ContDiff ℝ ∞ fun u : E3 => cross u v := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [cross] <;> fun_prop
  simp only [turn_apply]
  exact ((((hz.norm_sq ℝ).sub (ha.pow 2)).smul contDiff_const).sub
    ((contDiff_const.mul (hz.inner ℝ contDiff_const)).smul hz)).sub
      ((contDiff_const.mul ha).smul (hcross.comp hz))

/-- Zero up to radius `1 / 8`, one from radius `1 / 4`. -/
def turning (w : E3) : ℝ := Real.smoothTransition ((64 * ‖w‖ ^ 2 - 1) / 3)

/-- One up to radius `1 / 4`, zero from radius `3 / 8`. -/
def innerScale (w : E3) : ℝ := Real.smoothTransition ((9 - 64 * ‖w‖ ^ 2) / 5)

/-- Zero up to radius `5 / 8`, one from radius `3 / 4`. -/
def outerScale (w : E3) : ℝ := Real.smoothTransition ((64 * ‖w‖ ^ 2 - 25) / 11)

theorem contDiff_turning : ContDiff ℝ ∞ turning :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _)

theorem contDiff_innerScale : ContDiff ℝ ∞ innerScale :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const _)

theorem contDiff_outerScale : ContDiff ℝ ∞ outerScale :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _)

theorem turn_inner_pos {w : E3} (hw : w ≠ 0) :
    0 < turning w ^ 2 + ‖innerScale w • w‖ ^ 2 := by
  rcases le_total ‖w‖ (1 / 4) with h | h
  · have h1 : innerScale w = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
    have := norm_pos_iff.2 hw
    rw [h1, one_smul]
    positivity
  · have h1 : turning w = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
    rw [h1]
    positivity

theorem turn_one_zero (v : E3) : turn 1 0 v = -v := by
  simp [turn_apply, cross]

variable (C : E3 ≃ₗ[ℝ] E3)

open scoped Classical in
/-- The frame near the point, read in the chart. -/
def innerFrame (w : E3) : E3 ≃ₗ[ℝ] E3 :=
  if ‖w‖ < 1 / 2 then turnEquiv (turning w) (innerScale w • w)
  else C.trans (readFrame he σ (outerScale w • w))

omit [IsManifold (𝓡 3) ∞ X] in
theorem innerFrame_of_lt (hC : ∀ v, readFrame he σ 0 (C v) = -v) {w : E3} (hw : w ≠ 0)
    (h : ‖w‖ < 5 / 8) (v : E3) :
    innerFrame he σ C w v = turn (turning w) (innerScale w • w) v := by
  unfold innerFrame
  split_ifs with h'
  · exact DFunLike.congr_fun (coe_turnEquiv (turn_inner_pos hw)) v
  · have h1 : turning w = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w, not_lt.1 h'])
    have h2 : innerScale w = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w, not_lt.1 h'])
    have h3 : outerScale w = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])
    rw [h1, h2, h3, zero_smul, turn_one_zero]
    exact hC v

omit [IsManifold (𝓡 3) ∞ X] in
theorem innerFrame_of_gt (hC : ∀ v, readFrame he σ 0 (C v) = -v) {w : E3}
    (h : 3 / 8 < ‖w‖) (v : E3) :
    innerFrame he σ C w v = readFrame he σ (outerScale w • w) (C v) := by
  by_cases h' : ‖w‖ < 1 / 2
  · have hw : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
    rw [innerFrame_of_lt he σ C hC hw (by linarith) v]
    have h1 : turning w = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
    have h2 : innerScale w = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])
    have h3 : outerScale w = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])
    rw [h1, h2, h3, zero_smul, turn_one_zero]
    exact (hC v).symm
  · rw [innerFrame, if_neg h']
    rfl

theorem contDiffOn_innerFrame (hi : Injective e) (hC : ∀ v, readFrame he σ 0 (C v) = -v)
    (hσ : ∀ v, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      fun p => (⟨p, σ p v⟩ : TangentBundle (𝓡 3) X)) (v : E3) :
    ContDiffOn ℝ ∞ (fun w => innerFrame he σ C w v) {0}ᶜ := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge ‖w‖ (5 / 8) with h | h
  · refine (contDiff_turn_comp contDiff_turning (contDiff_innerScale.smul contDiff_id)
      v).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw,
      continuous_norm.continuousAt.eventually_lt continuousAt_const h] with u hu hu'
    exact innerFrame_of_lt he σ C hC hu hu' v
  · refine ((contDiff_readFrame he σ hi (C v) (hσ (C v))).comp
      (contDiff_outerScale.smul contDiff_id)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const (y := (3 / 8 : ℝ))).eventually_lt
      continuous_norm.continuousAt (show 3 / 8 < ‖w‖ by linarith)] with u hu
    exact innerFrame_of_gt he σ C hC hu v

end StandardFraming

open TranslationFilling StandardFraming in
/-- A closed connected oriented three-manifold with a coframe has, at every point of an open set, a
framing of the complement of the point which is standard at infinity for a parametrisation into
the set. -/
theorem exists_isStandardAtInfinity_of_coframe {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] (o : Orientation (𝓡 3) X)
    (A : (x : X) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ x, Bijective (A x))
    (hc : Continuous fun v : TangentBundle (𝓡 3) X => A v.proj v.2) {O : Set X} (hO : IsOpen O)
    {x₀ : X} (hx₀ : x₀ ∈ O) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → X) (r : ℝ)
      (τ : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      e 0 = x₀ ∧ (∀ w, e w ∈ O) ∧ IsStandardAtInfinity o e r τ := by
  classical
  obtain ⟨σ, hσ, hσo⟩ := exists_smooth_positive_frame o A hA hc
  obtain ⟨e, he, hi, he0, heO, heo⟩ := exists_endChart_subset o hO hx₀
  have hg := fun w => map_readFrame he σ (heo w) (hσo (e w))
  let C : E3 ≃ₗ[ℝ] E3 := (LinearEquiv.neg ℝ).trans (readFrame he σ 0).symm
  have hC : ∀ v, readFrame he σ 0 (C v) = -v := fun v =>
    (readFrame he σ 0).apply_symm_apply (-v)
  have hCo : _root_.Orientation.map (Fin (finrank ℝ E3)) C ((Orientation.euclidean 3).toFun 0) =
      (Orientation.euclidean 3).toFun 0 := by
    refine (_root_.Orientation.map (Fin (finrank ℝ E3)) (readFrame he σ 0)).injective ?_
    refine Eq.trans ?_ (hg 0).symm
    refine (map_trans_apply C (readFrame he σ 0) _).symm.trans ?_
    rw [show C.trans (readFrame he σ 0) = LinearEquiv.neg ℝ from LinearEquiv.ext fun v => hC v]
    exact map_neg_std
  let G := innerFrame he σ C
  let τ (p : X) : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
    if p ∈ range e then pushFrame he G p else C.trans (σ p)
  have hin : ∀ w, τ (e w) = pushFrame he G (e w) := fun w => if_pos ⟨w, rfl⟩
  have hout : ∀ p, p ∉ e '' Metric.closedBall 0 (3 / 4) → τ p = C.trans (σ p) := fun p hp => by
    by_cases hr : p ∈ range e
    · obtain ⟨w, rfl⟩ := hr
      have hw : 3 / 4 < ‖w‖ := not_le.1 fun h => hp ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
      rw [hin]
      refine LinearEquiv.ext fun v => ?_
      rw [pushFrame_apply he _ hi]
      have h3 : outerScale w = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
      rw [show G w v = readFrame he σ (outerScale w • w) (C v) from
        innerFrame_of_gt he σ C hC (by linarith) v, h3, one_smul]
      exact mfderiv_readFrame he σ w (C v)
    · exact if_neg hr
  have hτs : ∀ v, ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun p => (⟨p, τ p v⟩ : TangentBundle (𝓡 3) X)) {e 0}ᶜ := fun v p hp => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hr : p ∈ range e
    · have hU : IsOpen (e '' {0}ᶜ) := he.isOpenMap _ isOpen_compl_singleton
      have hpU : p ∈ e '' {0}ᶜ := by
        obtain ⟨w, rfl⟩ := hr
        exact ⟨w, fun h => hp (congrArg e h), rfl⟩
      refine ((contMDiffOn_pushFrame he G hi v isOpen_compl_singleton
        (contDiffOn_innerFrame he σ C hi hC hσ v)).contMDiffAt
        (hU.mem_nhds hpU)).congr_of_eventuallyEq ?_
      filter_upwards [he.isOpenMap.isOpen_range.mem_nhds hr] with q hq
      rw [show τ q = _ from if_pos hq]
    · have hcl : IsClosed (e '' Metric.closedBall 0 (3 / 4)) :=
        ((isCompact_closedBall (0 : E3) _).image he.contMDiff.continuous).isClosed
      refine (hσ (C v) p).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h)] with q hq
      rw [hout q hq]
      rfl
  refine ⟨e, 1 / 8, τ, he0, heO, ⟨he.isLocalDiffeomorphOn _, hi.injOn, fun w _ => heo w⟩,
    by norm_num, by norm_num, isLocalFrameOn_of_contMDiffOn hτs, fun p hp => ?_,
    fun w hw hwr v => ?_⟩
  · by_cases hr : p ∈ range e
    · obtain ⟨w, rfl⟩ := hr
      have hw : w ≠ 0 := fun h => hp (congrArg e h)
      have hG : _root_.Orientation.map (Fin (finrank ℝ E3)) (G w)
          ((Orientation.euclidean 3).toFun 0) = -(Orientation.euclidean 3).toFun 0 := by
        show _root_.Orientation.map _ (innerFrame he σ C w) _ = _
        unfold innerFrame
        split_ifs
        · refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp [E3])).2 ?_
          rw [coe_turnEquiv (turn_inner_pos hw)]
          exact det_turn_neg (turn_inner_pos hw)
        · refine (map_trans_apply C _ _).trans ?_
          exact (congrArg (_root_.Orientation.map _ _) hCo).trans (hg _)
      rw [hin, (map_pushFrame he _ hi (heo w) hG).2 rfl]
      exact neg_neg (o.toFun (e w))
    · rw [show τ p = _ from if_neg hr]
      refine (map_trans_apply C _ _).trans ?_
      exact (congrArg (_root_.Orientation.map _ _) hCo).trans (hσo p)
  · rw [hin, pushFrame_apply he G hi]
    refine congrArg (mfderiv (𝓡 3) (𝓡 3) e w) ?_
    have hinv : EuclideanGeometry.inversion (0 : E3) 1 w ≠ 0 := by
      rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
      exact hw
    rw [show G w v = _ from innerFrame_of_lt he σ C hC hw (by linarith) v,
      show turning w = 0 from Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w]),
      show innerScale w = 1 from
        Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w]),
      one_smul, fderiv_inversion_eq_turn hinv,
      EuclideanGeometry.inversion_inversion _ one_ne_zero]

end Manifold

end

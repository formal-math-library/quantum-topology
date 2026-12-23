/-
A framing of punctured three-sphere with asymptotic Pontryagin number four.
-/
import Canon.Manifold.Models.QuaternionFramingNumber
import Canon.Lemmas.Manifold.Pontryagin.RotationDegree
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Integral
import Canon.Lemmas.Manifold.TranslationFilling

/-!
# Translations twisted by a map of degree one

The translations of `ℝ³ = S³ \ ∞`, composed in the unit ball with the degree-one map into
rotations `Manifold.twistRotation`, are standard at infinity and have asymptotic Pontryagin
number four.

* `Manifold.exists_isAsymptoticFramingNumber_four`.
-/

open Set Filter Module MeasureTheory Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

open TranslationFilling Manifold3.KKT

variable {φ : E3 → S3}

open Classical in
/-- The rotation carried to the sphere by a parametrisation, one elsewhere. -/
def sphereTwist (φ : E3 → S3) : S3 → EndThree :=
  Function.extend φ twistRotation fun _ => 1

/-- On the parametrised part the map is the rotation. -/
theorem sphereTwist_apply (hφi : Injective φ) (x : E3) : sphereTwist φ (φ x) = twistRotation x :=
  hφi.extend_apply _ _ x

/-- Off the image of the unit ball the map is one. -/
theorem sphereTwist_eq_one (hφi : Injective φ) {p : S3}
    (hp : p ∉ φ '' Metric.closedBall 0 1) : sphereTwist φ p = 1 := by
  by_cases h : ∃ x, φ x = p
  · obtain ⟨x, rfl⟩ := h
    rw [sphereTwist_apply hφi]
    exact twistRotation_eq_one (not_lt.1 fun hx => hp ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)
  · exact Function.extend_apply' _ _ _ h

/-- The map is invertible everywhere. -/
theorem bijective_sphereTwist (hφi : Injective φ) (p : S3) : Bijective (sphereTwist φ p) := by
  by_cases h : ∃ x, φ x = p
  · obtain ⟨x, rfl⟩ := h
    rw [sphereTwist_apply hφi]
    exact bijective_twistRotation x
  · rw [sphereTwist, Function.extend_apply' _ _ _ h]
    exact bijective_id

/-- The map is smooth. -/
theorem contMDiff_sphereTwist (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hφi : Injective φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (sphereTwist φ) := by
  intro p
  by_cases h : p ∈ range φ
  · obtain ⟨x, rfl⟩ := h
    have hd := hφ x
    refine ((contDiff_twistRotation.contMDiff _).comp (φ x)
      hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with q hq
    have hq' : φ (hd.localInverse q) = q := hq
    conv_lhs => rw [← hq']
    exact sphereTwist_apply hφi _
  · have hcl : IsClosed (φ '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : E3) 1).image hφ.contMDiff.continuous).isClosed
    refine (contMDiffAt_const (c := (1 : EndThree))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds fun hp => h (image_subset_range _ _ hp)] with q hq
    exact sphereTwist_eq_one hφi hq

/-- The integral over the sphere of the three-form of the map. -/
theorem integral_cubeTraceForm_sphereTwist (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hφi : Injective φ) {p₀ : S3} (hφr : range φ = {p₀}ᶜ)
    (ho : ∀ x, (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) φ x) :
    integral (𝓡 3) (sphereOrientation 3) (cubeTraceForm (sphereTwist φ)) = -96 * Real.pi ^ 2 := by
  have hn : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr hn.symm)).toBasis
  have hb : b.addHaar = volume := OrthonormalBasis.addHaar_eq_volume _
  have hnull : ∀ c : S3, b.addHaar {y | y ∈ (extChartAt (𝓡 3) c).target ∧
      cubeTraceForm (sphereTwist φ) ((extChartAt (𝓡 3) c).symm y) ≠ 0 ∧
      (extChartAt (𝓡 3) c).symm y ∉ φ '' univ} = 0 := fun c => by
    refine measure_mono_null (t := {extChartAt (𝓡 3) c p₀}) (fun y hy => ?_) (measure_singleton _)
    have : (extChartAt (𝓡 3) c).symm y = p₀ := by
      have h := hy.2.2
      rw [image_univ, hφr, mem_compl_iff, not_not] at h
      exact h
    rw [mem_singleton_iff, ← this, (extChartAt (𝓡 3) c).right_inv hy.1]
  rw [integral_eq_setIntegral_of_null (𝓡 3) _
    (continuousInCharts_cubeTraceForm (contMDiff_sphereTwist hφ hφi) (bijective_sphereTwist hφi))
    hn.symm b MeasurableSet.univ (fun z _ => (hφ z).contMDiffAt.mdifferentiableAt (by simp))
    hφi.injOn hnull, Measure.restrict_univ, hb, ← integral_cubeTraceForm_twistRotation]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show frameSign _ _ • _ = _
  have hsign : frameSign ((sphereOrientation 3).toFun (φ x))
      (fun i => mfderiv (𝓡 3) (𝓡 3) φ x (b i)) = 1 := by
    obtain ⟨A, hA, hAo⟩ := ho x
    let A' : E3 ≃ₗ[ℝ] E3 := A
    have hbo : b.orientation = (Orientation.euclidean 3).toFun x := by
      show _ = _root_.Orientation.reindex ℝ E3 _ _
      rw [← Basis.orientation_reindex]
      congr 1
      exact Basis.eq_of_apply_eq fun i => by simp [b]
    refine if_pos ⟨b.map A', funext fun i => hA _, (Basis.orientation_map b A').trans ?_⟩
    rw [hbo, ← hAo]
    exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ) (M := E3)
      (ι := Fin (finrank ℝ E3))) _).symm
  rw [hsign, one_smul]
  refine (cubeTraceForm_apply _ _ _).trans ((cubeTraceForm_apply _ _ _).trans ?_).symm
  have hmc : ∀ v : E3, maurerCartan (sphereTwist φ) (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) =
      maurerCartan twistRotation x v := fun v => by
    refine (maurerCartan_apply _ _ _).trans ((maurerCartan_apply _ _ _).trans ?_).symm
    rw [sphereTwist_apply hφi]
    refine congrArg _ ?_
    have he : twistRotation = sphereTwist φ ∘ φ := funext fun z => (sphereTwist_apply hφi z).symm
    conv_lhs => rw [he]
    exact congrArg (fun L => L v) (mfderiv_comp x
      ((contMDiff_sphereTwist hφ hφi _).mdifferentiableAt (by simp))
      ((hφ x).contMDiffAt.mdifferentiableAt (by simp)))
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [hmc]
  simp [b]

/-- Two parametrisations of the sphere without a point glued by the inversion, the first
preserving orientation. -/
theorem exists_sphereEnd :
    ∃ φ e : E3 → S3,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧
      Injective φ ∧ Injective e ∧ range φ = {e 0}ᶜ ∧
      (∀ w, w ≠ 0 → φ (EuclideanGeometry.inversion 0 1 w) = e w) ∧
      ∃ x, (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) φ x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hx : x ≠ 0 := fun h => by
    simpa [x] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have hinv : ∀ {w : EuclideanSpace ℝ (Fin 3)}, w ≠ 0 →
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w ≠ 0 := fun {w} hw => by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hw
  have hb : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (sphereBall (n := 3) v) x) :=
    (isLocalDiffeomorph_sphereBall v x).bijective_mfderiv (by simp)
  rcases Orientation.preservesAt_or_neg (Orientation.euclidean 3) (sphereOrientation 3) hb with
    h | h
  · refine ⟨sphereBall v, sphereBall' v, isLocalDiffeomorph_sphereBall v,
      isLocalDiffeomorph_sphereBall' v, injective_sphereBall v, injective_sphereBall' v, ?_,
      fun w hw => ?_, x, h⟩
    · rw [range_sphereBall, sphereBall'_zero]
    · rw [sphereBall_eq_sphereBall'_inversion v (hinv hw),
        EuclideanGeometry.inversion_inversion _ one_ne_zero]
  · refine ⟨sphereBall' v, sphereBall v, isLocalDiffeomorph_sphereBall' v,
      isLocalDiffeomorph_sphereBall v, injective_sphereBall' v, injective_sphereBall v, ?_,
      fun w hw => (sphereBall_eq_sphereBall'_inversion v hw).symm,
      EuclideanGeometry.inversion 0 1 x, ?_⟩
    · rw [range_sphereBall', sphereBall_zero]
    · have hd : MDifferentiableAt (𝓡 3) (𝓡 3)
          (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (EuclideanGeometry.inversion 0 1 x) :=
        ((contDiffAt_const.inversion contDiffAt_const contDiffAt_id (hinv hx)
          (n := (1 : ℕ∞))).differentiableAt (by simp)).mdifferentiableAt
      have hc := Orientation.PreservesAt.comp (g := sphereBall (n := 3) v)
        (f := EuclideanGeometry.inversion 0 1)
        (o' := -Orientation.euclidean 3) (o'' := sphereOrientation 3)
        (x := EuclideanGeometry.inversion 0 1 x) ?_
        (TranslationFilling.preservesAt_neg_inversion (hinv hx))
        ((isLocalDiffeomorph_sphereBall v _).contMDiffAt.mdifferentiableAt (by simp)) hd
      · refine hc.congr_of_eventuallyEq (Filter.eventually_of_mem
          (isOpen_compl_singleton.mem_nhds (hinv hx)) fun w hw => ?_)
        show sphereBall v (EuclideanGeometry.inversion 0 1 w) = sphereBall' v w
        rw [sphereBall_eq_sphereBall'_inversion v (hinv hw),
          EuclideanGeometry.inversion_inversion _ one_ne_zero]
      · rw [EuclideanGeometry.inversion_inversion _ one_ne_zero]
        have := Orientation.preservesAt_neg_neg_iff.2 h
        rwa [Orientation.neg_neg] at this

/-- A frame composed with a smooth change is smooth at every point where the frame is. -/
theorem contMDiffOn_frame_comp {F : (p : S3) → E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {s : Set S3}
    (hF : IsLocalFrameOn (𝓡 3) E3 ∞ (fun i p => F p (EuclideanSpace.single i 1)) s)
    {w : S3 → E3} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ w) :
    ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun p => (⟨p, F p (w p)⟩ : TangentBundle (𝓡 3) S3)) s := by
  have hc : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p => w p i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contMDiff.comp hw
  refine (ContMDiffOn.sum_section (t := fun i p => w p i • F p (EuclideanSpace.single i 1))
    (s := Finset.univ) fun i _ => (hc i).contMDiffOn.smul_section (hF.contMDiffOn i)).congr
      fun p _ => ?_
  refine congrArg (Bundle.TotalSpace.mk' E3 p) ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (w p), map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- A positive frame composed with a change of determinant one is positive. -/
theorem map_frameMul_eq {τ : (p : S3) → E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : S3 → EndThree}
    {p : S3} (hgb : Bijective (g p)) (hdet : LinearMap.det (g p : E3 →ₗ[ℝ] E3) = 1)
    (h : _root_.Orientation.map (Fin (finrank ℝ E3)) (τ p) ((Orientation.euclidean 3).toFun 0) =
      (sphereOrientation 3).toFun p) :
    _root_.Orientation.map (Fin (finrank ℝ E3)) (frameMul τ g p)
      ((Orientation.euclidean 3).toFun 0) = (sphereOrientation 3).toFun p := by
  have he : frameMul τ g p = (LinearEquiv.ofBijective (g p : E3 →ₗ[ℝ] E3) hgb).trans (τ p) :=
    dif_pos hgb
  have hg1 : _root_.Orientation.map (Fin (finrank ℝ E3))
      (LinearEquiv.ofBijective (g p : E3 →ₗ[ℝ] E3) hgb) ((Orientation.euclidean 3).toFun 0) =
      (Orientation.euclidean 3).toFun 0 := by
    refine (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ?_
    show 0 < LinearMap.det (g p : E3 →ₗ[ℝ] E3)
    rw [hdet]
    exact one_pos
  rw [he, ← h]
  conv_rhs => rw [← hg1]
  induction ((Orientation.euclidean 3).toFun 0) using Module.Ray.ind with
  | _ a ha => rfl

/-- The translations twisted by the degree-one map have asymptotic Pontryagin number four. -/
theorem exists_isAsymptoticFramingNumber_four :
    ∃ (e φ : E3 → S3) (τ : (p : S3) → E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      (∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (twistRotation x v)) ∧
      IsAsymptoticFramingNumber (sphereOrientation 3) e (1 / 2) τ 4 := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨φ, e, hφ, he, hφi, hei, hφr, hglue, ho⟩ := exists_sphereEnd
  obtain ⟨τ, τ', h, hτ, hs, hfill, hF, hfr⟩ :=
    exists_filledTranslations hφ he hφi hei hφr hglue ho
  have hpres := preservesAt_of_exists hφ ho
  obtain ⟨q₀, hF₀, hfr₀, W, s, cov, hsig, hsm, hpar, hq₀⟩ := exists_isFramingNumber_sphere hF hfr
  obtain ⟨δ, hδ, hp⟩ := id hpar
  have hg := contMDiff_sphereTwist hφ hφi
  have hgb := bijective_sphereTwist hφi
  have hge : ∀ w : E3, ‖w‖ < 1 → sphereTwist φ (e w) = 1 := fun w hw => by
    refine sphereTwist_eq_one hφi ?_
    rintro ⟨x, hx, hxw⟩
    have hw0 : w ≠ 0 := fun h0 => by
      subst h0
      exact (hφr ▸ mem_range_self x : φ x ∈ ({e 0}ᶜ : Set S3)) hxw
    rw [← hglue w hw0] at hxw
    have hxi := hφi hxw
    rw [mem_closedBall_zero_iff, hxi, ← dist_zero_right, EuclideanGeometry.dist_inversion_center,
      dist_zero_right, one_pow] at hx
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    exact not_lt.2 hx ((one_lt_div hpos).2 hw)
  have hdet : ∀ p, LinearMap.det (sphereTwist φ p : E3 →ₗ[ℝ] E3) = 1 := fun p => by
    by_cases h : ∃ x, φ x = p
    · obtain ⟨x, rfl⟩ := h
      rw [show sphereTwist φ (φ x) = _ from sphereTwist_apply hφi x]
      exact det_twistRotation x
    · rw [show sphereTwist φ p = 1 from Function.extend_apply' _ _ _ h]
      exact LinearMap.det_id
  have hfill' : IsFilledFraming e (1 / 4) h (frameMul τ (sphereTwist φ))
      (frameMul τ' (sphereTwist φ)) := by
    refine ⟨fun p hp => ?_, fun w hw v => ?_⟩
    · refine LinearEquiv.ext fun v => ?_
      rw [frameMul_apply _ _ (hgb p), frameMul_apply _ _ (hgb p), hfill.1 p hp]
    · rw [frameMul_apply _ _ (hgb _), hge w (by rw [mem_closedBall_zero_iff] at hw; linarith)]
      exact hfill.2 w hw v
  have hsm' := contMDiff_changedConnection W (τ := frameMul τ' (sphereTwist φ))
    (isLocalFrameOn_frameMul τ' hfr hg hgb) hδ hsm
  have hpar' := isParallelNearBoundary_changedConnection W (cov := cov)
    (isLocalFrameOn_frameMul τ' hfr hg hgb) hδ
  refine ⟨e, φ, frameMul τ (sphereTwist φ), fun x v => ?_, ⟨hs.1, hs.2.1, hs.2.2.1, ?_,
    fun p hp => ?_, fun w hw0 hw v => ?_⟩, 1 / 4, h, e, φ, τ, τ', frameMul τ' (sphereTwist φ),
    q₀ + 4, q₀, by norm_num,
    by norm_num, hs.1, hφ, hφi, hφr, fun w hw _ => hglue w hw, hτ, hfill', hfill,
    ⟨⟨continuous_frame_of_contMDiff fun v => ?_, fun p =>
      map_frameMul_eq (hgb p) (hdet p) (hF.2 p)⟩, isLocalFrameOn_frameMul τ' hfr hg hgb, W, s, _,
      hsig,
      hsm', hpar', ?_⟩, ⟨hF₀, hfr₀, W, s, cov, hsig, hsm, hpar, hq₀⟩, by ring⟩
  · rw [frameMul_apply _ _ (hgb _), hτ]
    exact congrArg (fun L : EndThree => mfderiv (𝓡 3) (𝓡 3) φ x (L v)) (sphereTwist_apply hφi x)
  · refine isLocalFrameOn_of_contMDiffOn fun v => ?_
    refine (contMDiffOn_frame_comp hs.2.2.2.1 (w := fun p => sphereTwist φ p v)
      (hg.clm_apply contMDiff_const)).congr fun p _ => ?_
    exact congrArg (Bundle.TotalSpace.mk' E3 p) (frameMul_apply τ (sphereTwist φ) (hgb p) v)
  · exact map_frameMul_eq (hgb p) (hdet p) (hs.2.2.2.2.1 p hp)
  · rw [frameMul_apply _ _ (hgb _), hge w (by linarith [hs.2.2.1])]
    exact hs.2.2.2.2.2 w hw0 hw v
  · refine contMDiffOn_univ.1 ((contMDiffOn_frame_comp hfr (w := fun p => sphereTwist φ p v)
      (hg.clm_apply contMDiff_const)).congr fun p _ => ?_)
    exact congrArg (Bundle.TotalSpace.mk' E3 p) (frameMul_apply τ' (sphereTwist φ) (hgb p) v)
  · rw [integral_pontryaginForm_changedConnection hsm hfr hg hgb hδ hp,
      integral_cubeTraceForm_sphereTwist hφ hφi hφr hpres, hq₀]
    field_simp
    ring

end Manifold

end

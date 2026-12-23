/-
A gauge transformation near a regular preimage of minus one as an identification of framed pieces.
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RegularValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RotationTerm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.FrameOfMatrix
import Canon.Lemmas.FloerAnalysis.CR.GLPath
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.FrameTransition
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Pieces at regular preimages

At a preimage of `-1` where the matrix of `g⁻¹ dg` has positive determinant the gauge
transformation is a local diffeomorphism `τ` to the three-sphere.  The inverse matrix, joined to
the unit matrix near that point, gives a frame homotopic to the given one which `τ` carries to the
frame `p i, p j, p k`.

## Main results

* `FarTopology.InstantonClosed.exists_frameHomotopy`: extension of a germ of frames.
* `FarTopology.InstantonClosed.exists_spherePiece`: the piece.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Module Manifold InstantonFloer.Closed SingularInstanton Metric

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The inverse of a matrix is smooth in it where the determinant is not zero. -/
theorem contDiffAt_matrix_inv (i j : Fin 3) {m : Fin 3 → Fin 3 → ℝ}
    (hm : (Matrix.of m).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun m : Fin 3 → Fin 3 → ℝ => (Matrix.of m)⁻¹ i j) m := by
  simp only [Matrix.det_fin_three, Matrix.of_apply] at hm
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := assumption)

variable [T2Space M]

/-- **A germ of frame changes of positive determinant extends** to a change of frame homotopic
to the unit matrix. -/
theorem exists_frameHomotopy {P : M → Matrix (Fin 3) (Fin 3) ℝ} {U : Set M} (hU : IsOpen U)
    {x₀ : M} (hx₀ : x₀ ∈ U)
    (hP : ∀ a b, ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => P x a b) U) (hd : 0 < (P x₀).det) :
    ∃ As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ a b, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => As p.1 p.2 a b) ∧
      (∀ s x, 0 < (As s x).det) ∧ As 0 = (fun _ => 1) ∧ ∀ᶠ x in 𝓝 x₀, As 1 x = P x := by
  obtain ⟨γ, hγs, hγd, hγ0, hγ1⟩ := FloerAnalysis.exists_smooth_path_of_det_pos hd
  set Q : M → Matrix (Fin 3) (Fin 3) ℝ := fun x => (P x₀)⁻¹ * P x with hQdef
  have hunit : IsUnit (P x₀).det := isUnit_iff_ne_zero.2 hd.ne'
  have hQ : ∀ a b, ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => Q x a b) U := fun a b => by
    simp only [hQdef, Matrix.mul_apply, Fin.sum_univ_three]
    exact (((contMDiffOn_const).mul (hP 0 b)).add (contMDiffOn_const.mul (hP 1 b))).add
      (contMDiffOn_const.mul (hP 2 b))
  set R : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ := fun t x => 1 + t • (Q x - 1) with hR
  have hQ0 : Q x₀ = 1 := Matrix.nonsing_inv_mul _ hunit
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < (R t x).det := by
    refine (hU.eventually_mem hx₀).and (isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_)
    have hc : ContinuousAt (fun p : M × ℝ => (R p.2 p.1).det) (x₀, t) := by
      have hQc : ∀ a b, ContinuousAt (fun p : M × ℝ => Q p.1 a b) (x₀, t) := fun a b =>
        ContinuousAt.comp (g := fun x => Q x a b) (f := Prod.fst) (x := (x₀, t))
          ((hQ a b).continuousOn.continuousAt (hU.mem_nhds hx₀)) continuousAt_fst
      have hm : ContinuousAt (fun p : M × ℝ => R p.2 p.1) (x₀, t) :=
        continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => by
          simp only [hR, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          exact continuousAt_const.add (continuousAt_snd.mul ((hQc a b).sub continuousAt_const))
      exact (continuous_id.matrix_det).continuousAt.comp hm
    exact hc.eventually (lt_mem_nhds (by simp [hR, hQ0]))
  obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x₀).mem_iff.1 hev
  set S : Fin 3 → Fin 3 → M → ℝ := fun a b x => φ x * (Q x a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)
    with hS
  have hSs : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (S a b) := fun a b => contMDiff_of_tsupport fun x hx =>
    (φ.contMDiff x).mul (((hQ a b).contMDiffAt
      (hU.mem_nhds (hφ (closure_mono (Function.support_mul_subset_left _ _) hx)).1)).sub
        contMDiffAt_const)
  have hRS : ∀ s x, (R (Real.smoothTransition s * φ x) x) =
      1 + Real.smoothTransition s • Matrix.of fun a b => S a b x := fun s x => by
    ext a b
    simp [hR, hS]
    exact mul_assoc _ _ _
  refine ⟨fun s x => γ s * R (Real.smoothTransition s * φ x) x, fun a b => ?_, fun s x => ?_, ?_, ?_⟩
  · simp only [hRS, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hg : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => γ p.1 i j :=
      fun i j => (hγs i j).contMDiff.comp contMDiff_fst
    have hS' : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M =>
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + Real.smoothTransition p.1 * S i j p.2 :=
      fun i j => contMDiff_const.add ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        ((hSs i j).comp contMDiff_snd))
    exact (((hg a 0).mul (hS' 0 b)).add ((hg a 1).mul (hS' 1 b))).add ((hg a 2).mul (hS' 2 b))
  · rw [Matrix.det_mul]
    refine mul_pos (hγd s) ?_
    by_cases hx : x ∈ tsupport φ
    · exact (hφ hx).2 _ ⟨mul_nonneg (Real.smoothTransition.nonneg s) φ.nonneg,
        mul_le_one₀ (Real.smoothTransition.le_one s) φ.nonneg φ.le_one⟩
    · simp [hR, image_eq_zero_of_notMem_tsupport hx]
  · funext x
    simp [hγ0 0 le_rfl, hR, Real.smoothTransition.zero_of_nonpos le_rfl]
  · filter_upwards [φ.eventuallyEq_one] with x hx
    simp only [hγ1 1 le_rfl, hR, Real.smoothTransition.one_of_one_le le_rfl, one_mul, hx,
      Pi.one_apply, one_smul, add_sub_cancel, hQdef]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, one_mul]

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The identity of the three-sphere, as a map to the quaternions, has an injective differential. -/
theorem injective_mfderiv_unitQuaternion (p : RoundThree) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) unitQuaternion p) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
  intro v w h
  refine injective_mvfderiv_coe_sphere_three (p := p)
    (Quaternion.linearIsometryEquivTuple.symm.injective ?_)
  have hc := ((hasMFDerivAt_iff_hasFDerivAt.mpr (L.hasFDerivAt
    (x := (p : EuclideanSpace ℝ (Fin 4))))).comp p
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞) p).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv
  rw [show unitQuaternion = L ∘ Subtype.val from rfl, hc] at h
  exact h

/-- **The piece at a positive regular preimage of `-1`.** -/
theorem exists_spherePiece {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {x₀ : M}
    (hd : 0 < (logDerivMatrix e g x₀).det) :
    ∃ (e' : OrientedFrame o) (As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ)
      (τ : OpenPartialHomeomorph M RoundThree),
      (∀ a b, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => As p.1 p.2 a b) ∧
      (∀ s x, 0 < (As s x).det) ∧ As 0 = (fun _ => 1) ∧
      (∀ a x, e'.toFun a x = ∑ b, As 1 x a b • e.toFun b x) ∧
      IsFrameIdentification e'.toFun sphereModel.toFun τ ∧ x₀ ∈ τ.source ∧
      ∀ x ∈ τ.source, unitQuaternion (τ x) = g x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set q := unitQuaternion with hq
  -- the map to the sphere
  have hmem : ∀ x, Quaternion.linearIsometryEquivTuple (g x) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans (hg.2 x))
  set f : M → RoundThree := fun x => ⟨Quaternion.linearIsometryEquivTuple (g x), hmem x⟩ with hf
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := ContMDiff.codRestrict_sphere
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.comp_contMDiff hg.1) hmem
  have hqf : q ∘ f = g := funext fun x => Quaternion.linearIsometryEquivTuple.symm_apply_apply _
  have hchain : ∀ x v, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x v =
      mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) := fun x v => by
    rw [← hqf, mfderiv_comp x (mdifferentiableAt_of_mem_gaugeGroup unitQuaternion_mem_gaugeGroup _)
      ((hfs x).mdifferentiableAt (by simp))]
    rfl
  have hde : ∀ b x, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x (e.toFun b x) =
      g x * ∑ c, logDerivMatrix e g x b c • imUnit c :=
    fun b x => deriv_eq_mul_sum_logDerivMatrix e hg b x
  -- the differential at the point is bijective
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x₀) := by
    have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x₀) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨w, hvw'⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
        (e.isFrame.generating (mem_univ x₀) (Submodule.mem_top (x := v)))
      have hvw : v = ∑ b, w b • e.toFun b x₀ := hvw'.symm
      have h0 := hchain x₀ v
      rw [hv, map_zero, hvw, map_sum] at h0
      simp only [map_smul] at h0
      have h0' : ∑ b, w b • e.deriv b g x₀ = 0 := h0
      have h2 : Matrix.vecMul w (logDerivMatrix e g x₀) = 0 := funext fun c => by
        have h3 := congrArg (fun u : ℍ[ℝ] => ⟪imUnit c, star (g x₀) * u⟫) h0'
        simp only [Finset.mul_sum, mul_smul_comm, inner_sum, real_inner_smul_right, mul_zero,
          inner_zero_right] at h3
        exact h3
      have h4 : w = 0 := Matrix.eq_zero_of_vecMul_eq_zero hd.ne' h2
      rw [hvw]
      simp [h4]
    let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) f x₀).toLinearMap
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := T)).1 hinj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hfs y) hbij
  -- the frame
  have hdc : Continuous fun x => (logDerivMatrix e g x).det :=
    (continuous_matrix fun b c => (contMDiff_logDerivMatrix e hg b c).continuous).matrix_det
  have hUo : IsOpen {x | 0 < (logDerivMatrix e g x).det} := isOpen_lt continuous_const hdc
  obtain ⟨As, hAs, hAd, hA0, hA1⟩ := exists_frameHomotopy (P := fun x => (logDerivMatrix e g x)⁻¹)
    hUo hd (fun a b x hx => by
      have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞
          (fun x i j => logDerivMatrix e g x i j) x :=
        contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun j =>
          contMDiff_logDerivMatrix e hg i j x
      exact ((contDiffAt_matrix_inv a b hx.ne').comp_contMDiffAt h1).contMDiffWithinAt)
    (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hd)
  obtain ⟨e', he'⟩ := exists_orientedFrame_transition e (T := As 1)
    (fun a b => (hAs a b).comp (contMDiff_const.prodMk contMDiff_id)) (hAd 1)
  have he'' : ∀ a x, e'.toFun a x = ∑ b, As 1 x a b • e.toFun b x := fun a x => by
    rw [← he']
    exact (sum_frameMatrix_smul e.isFrame e'.toFun a x).symm
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1
    (hA1.and ((hUo.eventually_mem hd)))
  refine ⟨e', As, Φ.toOpenPartialHomeomorph.restrOpen V hVo, hAs, hAd, hA0, he'',
    ⟨Φ.contMDiffOn_toFun.mono fun x hx => hx.1, Φ.contMDiffOn_invFun.mono fun x hx => hx.1,
      fun x hx a => ?_⟩, ⟨hxΦ, hxV⟩, fun x hx => ?_⟩
  · obtain ⟨hxA, hxd⟩ := hV x hx.2
    have hev : (Φ.toOpenPartialHomeomorph.restrOpen V hVo : M → RoundThree) =ᶠ[𝓝 x] f :=
      Filter.mem_of_superset (Φ.open_source.mem_nhds hx.1) fun y hy => (hΦ hy).symm
    rw [hev.mfderiv_eq]
    refine injective_mfderiv_unitQuaternion _ ?_
    have hfx : Φ.toOpenPartialHomeomorph.restrOpen V hVo x = f x := (hΦ hx.1).symm
    rw [hfx]
    refine (hchain x _).symm.trans ?_
    rw [he'', map_sum]
    simp only [map_smul]
    have hr : frameDeriv sphereModel.toFun a q (f x) = q (f x) * imUnit a :=
      frameDeriv_unitQuaternion a (f x)
    refine Eq.trans ?_ hr.symm
    rw [show q (f x) = g x from congrFun hqf x]
    have hval : ∑ b, As 1 x a b • e.deriv b g x =
        ∑ b, As 1 x a b • (g x * ∑ c, logDerivMatrix e g x b c • imUnit c) :=
      Finset.sum_congr rfl fun b _ => by rw [deriv_eq_mul_sum_logDerivMatrix e hg b x]
    refine hval.trans ?_
    rw [hxA]
    have hu : IsUnit (logDerivMatrix e g x).det := (ne_of_gt (show (0 : ℝ) < _ from hxd)).isUnit
    simp only [← mul_smul_comm, ← Finset.mul_sum]
    refine congrArg (g x * ·) ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have hfx : Φ.toOpenPartialHomeomorph.restrOpen V hVo x = f x := (hΦ hx.1).symm
    rw [hfx]
    exact congrFun hqf x

end FarTopology.InstantonClosed

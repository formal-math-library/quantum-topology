/-
The gravitational Chern-Simons integral depends on the metric.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.ChernSimons
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FlatQuotient
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FrameIntegral

/-!
# The gravitational Chern–Simons integral depends on the metric

On a quotient of the unit quaternions take the metric for which the left-invariant frame becomes
orthonormal when its first vector is divided by `t`.  In the left-invariant framing its
gravitational Chern–Simons form has the constant value `8 ((t² - 1)² + 1)`.

* `StatementNotions.Berger.exists_isGravitationalChernSimons`: the integral.
* `StatementNotions.Berger.exists_flatBundle_isGravitationalChernSimons_ne`: it is not the same for
  all metrics, on a manifold with an acyclic flat connection.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Matrix

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- **The brackets of the left-invariant fields.** -/
theorem mlieBracket_leftFrame (a b : EuclideanSpace ℝ (Fin 3)) (x : S3) :
    VectorField.mlieBracket (𝓡 3) (fun x : S3 => rightFrame x (turn x a))
      (fun x : S3 => rightFrame x (turn x b)) x =
      rightFrame x (turn x ((2 : ℝ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp))) := by
  have h : ∀ a : EuclideanSpace ℝ (Fin 3), (fun x : S3 => rightFrame x (turn x a)) =
      mulInvariantVectorField (I := 𝓡 3) (rightFrame (1 : S3) a) := fun a => funext fun x => by
    have h1 := mfderiv_mul_left_rightFrame x 1 a
    rw [mul_one] at h1
    exact h1.symm
  rw [h, h, ← mulInvariantVector_mlieBracket]
  have h2 := congrFun (h ((2 : ℝ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp))) x
  refine Eq.trans ?_ h2.symm
  rw [← lie_rightFrame]
  rfl

variable {t : ℝ} (ht : 0 < t)

/-- The left-invariant frame of the sphere with its first vector divided by `t`. -/
def leftFrame (x : S3) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  (shrinkEquiv ht).trans ((turnEquiv x).toLinearEquiv.trans (rightFrame x))

/-- The frame is smooth. -/
theorem isLocalFrameOn_leftFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i (x : S3) => leftFrame ht x (EuclideanSpace.single i 1)) univ :=
  Manifold.TranslationFilling.isLocalFrameOn_of_contMDiffOn fun _ =>
    (contMDiff_rightFrame_apply (contMDiff_turn _)).contMDiffOn

/-- The structure functions of the frame. -/
theorem structureFunction_leftFrame (i j k : Fin 3) (x : S3) :
    Manifold.structureFunction (isLocalFrameOn_leftFrame ht) i j k x =
      (shrinkEquiv ht).symm ((2 : ℝ) • WithLp.toLp 2
        ((shrink t (EuclideanSpace.single i 1)).ofLp ⨯₃
          (shrink t (EuclideanSpace.single j 1)).ofLp)) k := by
  refine (coeff_framing (isLocalFrameOn_leftFrame ht) x k _).trans ?_
  refine congrArg (fun v => (leftFrame ht x).symm v k) (mlieBracket_leftFrame _ _ x) |>.trans ?_
  exact congrArg (fun v => (shrinkEquiv ht).symm v k)
    (((turnEquiv x).toLinearEquiv.trans (rightFrame x)).symm_apply_apply _)

variable (Γ : Subgroup S3) [Finite Γ]

/-- The left-invariant framing of the quotient with its first vector divided by `t`. -/
def scaledFraming (p : (quotientManifold Γ).carrier) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (shrinkEquiv ht).trans (quotientFraming Γ p)

/-- The framing is smooth. -/
theorem isLocalFrameOn_scaledFraming : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => scaledFraming ht Γ p (EuclideanSpace.single i 1)) univ := by
  refine Manifold.TranslationFilling.isLocalFrameOn_of_contMDiffOn fun v => ?_
  have h := ContMDiff.sum_section (s := Finset.univ) fun i _ =>
    (contMDiff_const (c := shrink t v i)).smul_section
      (contMDiffOn_univ.1 ((isLocalFrameOn_quotientFraming Γ).contMDiffOn i))
  refine (h.congr fun p => congrArg (Bundle.TotalSpace.mk p) ?_).contMDiffOn
  show quotientFraming Γ p (shrink t v) = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (shrink t v), map_sum]
  simp

/-- It comes from the frame of the sphere. -/
theorem mfderiv_leftFrame (x : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (toQuotient Γ) x (leftFrame ht x a) =
      scaledFraming ht Γ (toQuotient Γ x) a :=
  ((exists_quotientFraming Γ).choose_spec.2 x (shrink t a)).symm

/-- The structure functions of the framing. -/
theorem structureFunction_scaledFraming (i j k : Fin 3) (p : (quotientManifold Γ).carrier) :
    Manifold.structureFunction (isLocalFrameOn_scaledFraming ht Γ) i j k p =
      (shrinkEquiv ht).symm ((2 : ℝ) • WithLp.toLp 2
        ((shrink t (EuclideanSpace.single i 1)).ofLp ⨯₃
          (shrink t (EuclideanSpace.single j 1)).ofLp)) k := by
  obtain ⟨x, rfl⟩ := surjective_toQuotient Γ p
  refine (structureFunction_related (isLocalDiffeomorph_toQuotient Γ).contMDiff (fun y => ?_)
    (isLocalFrameOn_scaledFraming ht Γ) (isLocalFrameOn_leftFrame ht)
    (fun i y => mfderiv_leftFrame ht Γ y _) i j k x).symm.trans
      (structureFunction_leftFrame ht i j k x)
  exact ⟨(isLocalDiffeomorph_toQuotient Γ).mfderivToContinuousLinearEquiv (by simp) y, rfl⟩

/-- The coefficients `g (∇_{e i} e j, e k)` of the Levi-Civita connection in the framing. -/
def connectionTable (t : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 2 / t - t], ![0, t - 2 / t, 0]], ![![0, 0, -t], ![0, 0, 0], ![t, 0, 0]],
    ![![0, t, 0], ![-t, 0, 0], ![0, 0, 0]]]

/-- The connection coefficients of the framing. -/
theorem frameLeviCivitaCoeff_scaledFraming (i j k : Fin 3) (p : (quotientManifold Γ).carrier) :
    Manifold.frameLeviCivitaCoeff (isLocalFrameOn_scaledFraming ht Γ) i j k p =
      connectionTable t i j k := by
  unfold Manifold.frameLeviCivitaCoeff
  simp only [structureFunction_scaledFraming]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [shrinkEquiv, shrink, cross_apply, connectionTable] <;> ring

/-- The framing is positive. -/
theorem map_scaledFraming (p : (quotientManifold Γ).carrier) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (scaledFraming ht Γ p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = (quotientManifold Γ).orientation.toFun p := by
  obtain ⟨x, rfl⟩ := surjective_toQuotient Γ p
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      x₀ = (Manifold.Orientation.euclidean 3).toFun 0 := ⟨_, rfl⟩
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (shrinkEquiv ht).trans (turnEquiv x).toLinearEquiv
  let D : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (toQuotient Γ x) :=
    (rightFrame x).trans
      ((isLocalDiffeomorph_toQuotient Γ).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have h1 : _root_.Orientation.congr B x₀ = x₀ := by
    rw [_root_.Orientation.congr_self]
    refine (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ?_
    rw [LinearEquiv.coe_trans, LinearMap.det_comp]
    exact mul_pos ((det_turn x).symm ▸ one_pos) (det_shrink_pos ht)
  have h2 : scaledFraming ht Γ (toQuotient Γ x) = B.trans D :=
    LinearEquiv.ext fun a => (mfderiv_leftFrame ht Γ x a).symm
  rw [← hx₀, ← congr_eq_map, h2, _root_.Orientation.congr_trans_apply, h1, congr_eq_map, hx₀]
  exact map_eq_quotientOrientation Γ x D fun a => rfl

/-- The Gram–Schmidt process makes it of the left-invariant framing. -/
theorem isGramSchmidtFrame_scaledFraming {g o}
    (hg : IsOrthonormalFraming g o (scaledFraming ht Γ)) :
    Manifold.IsGramSchmidtFrame g (quotientFraming Γ)
      fun i p => scaledFraming ht Γ p (EuclideanSpace.single i 1) := by
  have h : ∀ (i : Fin 3) (p : (quotientManifold Γ).carrier), ∃ c : ℝ, 0 < c ∧
      scaledFraming ht Γ p (EuclideanSpace.single i 1) =
        c • quotientFraming Γ p (EuclideanSpace.single i 1) := fun i p => by
    refine ⟨![t⁻¹, 1, 1] i, by fin_cases i <;> simp [ht], ?_⟩
    rw [← map_smul]
    refine congrArg (quotientFraming Γ p) ?_
    show shrink t (EuclideanSpace.single i 1) = _
    ext j
    fin_cases i <;> fin_cases j <;> simp [shrink]
  refine fun p i => ⟨fun j => ?_, ?_, ?_⟩
  · rw [hg.inner]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  · obtain ⟨c, -, hc⟩ := h i p
    exact (congrArg (· ∈ _) hc).mpr
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨i, mem_Iic.2 le_rfl, rfl⟩))
  · obtain ⟨c, hc0, hc⟩ := h i p
    have h1 : g.inner p (scaledFraming ht Γ p (EuclideanSpace.single i 1))
        (scaledFraming ht Γ p (EuclideanSpace.single i 1)) = 1 := by
      rw [hg.inner]
      simp
    have h2 := congrArg (g.inner p (scaledFraming ht Γ p (EuclideanSpace.single i 1))) hc
    rw [h1, map_smul, smul_eq_mul] at h2
    exact pos_of_mul_pos_right (h2 ▸ one_pos) hc0.le

/-- The connection matrix of the framing. -/
theorem frameConnectionEntry_scaledFraming (k j : Fin 3) :
    Manifold.frameConnectionEntry (isLocalFrameOn_scaledFraming ht Γ) k j =
      Manifold.ofFrame (isLocalFrameOn_scaledFraming ht Γ) fun i _ =>
        connectionTable t i j k := by
  funext p
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun k => by fin_cases k; rfl
  rw [hv, Manifold.ofFrame_apply]
  show (∑ i, Manifold.frameLeviCivitaCoeff (isLocalFrameOn_scaledFraming ht Γ) i j k p •
    (isLocalFrameOn_scaledFraming ht Γ).coeff i p) (v 0) = _
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [frameLeviCivitaCoeff_scaledFraming]
  exact mul_comm _ _

/-- **The gravitational Chern–Simons form** on the framing. -/
theorem matrixChernSimonsForm_scaledFraming (p : (quotientManifold Γ).carrier) :
    Manifold.matrixChernSimonsForm
        (Manifold.frameConnectionEntry (isLocalFrameOn_scaledFraming ht Γ)) p
        (fun i => scaledFraming ht Γ p (EuclideanSpace.single i 1)) =
      8 * ((t ^ 2 - 1) ^ 2 + 1) / t := by
  have hv : (fun i => scaledFraming ht Γ p (EuclideanSpace.single i 1)) =
      ![scaledFraming ht Γ p (EuclideanSpace.single 0 1),
        scaledFraming ht Γ p (EuclideanSpace.single 1 1),
        scaledFraming ht Γ p (EuclideanSpace.single 2 1)] := funext fun i => by fin_cases i <;> rfl
  have h1 : ∀ k j i : Fin 3, Manifold.frameConnectionEntry (isLocalFrameOn_scaledFraming ht Γ) k j p
      ![scaledFraming ht Γ p (EuclideanSpace.single i 1)] =
        connectionTable t i j k := fun k j i => by
    rw [frameConnectionEntry_scaledFraming]
    exact Manifold.ofFrame_apply_frame _ _ _ _
  have hd : ∀ (i : Fin 3) (c : ℝ), Manifold.frameDeriv (fun i (p : (quotientManifold Γ).carrier) =>
      scaledFraming ht Γ p (EuclideanSpace.single i 1)) i
        (fun _ : (quotientManifold Γ).carrier => c) p = 0 := fun i c => by
    unfold Manifold.frameDeriv
    rw [mfderiv_const]
    rfl
  have h2 : ∀ k j a b : Fin 3, Manifold.extDeriv (𝓡 3)
      (Manifold.frameConnectionEntry (isLocalFrameOn_scaledFraming ht Γ) k j) p
      ![scaledFraming ht Γ p (EuclideanSpace.single a 1),
        scaledFraming ht Γ p (EuclideanSpace.single b 1)] =
      -∑ i, (shrinkEquiv ht).symm ((2 : ℝ) • WithLp.toLp 2
        ((shrink t (EuclideanSpace.single a 1)).ofLp ⨯₃
          (shrink t (EuclideanSpace.single b 1)).ofLp)) i *
        connectionTable t i j k := fun k j a b => by
    rw [frameConnectionEntry_scaledFraming]
    refine (Manifold.extDeriv_ofFrame_apply (isLocalFrameOn_scaledFraming ht Γ)
      (fun _ => contMDiff_const) a b p).trans ?_
    rw [hd, hd]
    simp only [structureFunction_scaledFraming, smul_eq_mul]
    ring
  rw [hv]
  simp only [Manifold.matrixChernSimonsForm, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one,
    ContinuousLinearMap.mul_apply', h1, h2]
  simp [Fin.sum_univ_three, shrinkEquiv, shrink, cross_apply, connectionTable]
  field_simp
  ring

/-- The determinant of the dilation along the first axis. -/
theorem det_shrink : LinearMap.det ((shrinkEquiv ht) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = t⁻¹ := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, shrinkEquiv, shrink]

/-- **The gravitational Chern–Simons integral of the left-invariant framing** for the metrics in
which the first vector has length `t`. -/
theorem exists_isGravitationalChernSimons : ∃ V : ℝ, V ≠ 0 ∧ ∀ t : ℝ, 0 < t → ∃ g,
    Manifold.IsGravitationalChernSimons (quotientManifold Γ).orientation g (quotientFraming Γ)
      (((t ^ 2 - 1) ^ 2 + 1) * V) := by
  let A : {t : ℝ} → 0 < t → S3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun ht x => (turn x).toLinearMap ∘ₗ (shrinkEquiv ht).toLinearMap
  have hA : ∀ {t : ℝ} (ht : 0 < t) x, LinearMap.det (A ht x) = t⁻¹ := fun ht x => by
    rw [LinearMap.det_comp, det_turn, one_mul]
    exact det_shrink ht
  obtain ⟨g₁, hg₁⟩ := exists_metric_isOrthonormalFraming (isLocalFrameOn_scaledFraming one_pos Γ)
    (map_scaledFraming one_pos Γ)
  obtain ⟨V, hV0, hV⟩ := exists_integral_eq_mul hg₁ (surjective_toQuotient Γ) (A := A one_pos)
    (fun x => by rw [hA, inv_one]; exact one_pos) fun x a => (mfderiv_leftFrame one_pos Γ x a).symm
  refine ⟨V / Real.pi ^ 2, div_ne_zero hV0 (pow_ne_zero 2 Real.pi_ne_zero), fun t ht => ?_⟩
  obtain ⟨g, hg⟩ := exists_metric_isOrthonormalFraming (isLocalFrameOn_scaledFraming ht Γ)
    (map_scaledFraming ht Γ)
  refine ⟨g, _, isGramSchmidtFrame_scaledFraming ht Γ hg, isLocalFrameOn_scaledFraming ht Γ, ?_⟩
  rw [hV _ (8 * ((t ^ 2 - 1) ^ 2 + 1)) (Manifold.isSmoothForm_matrixChernSimonsForm
    fun i j => Manifold.isSmoothForm_frameConnectionEntry _ i j) fun x => ?_]
  · have := Real.pi_ne_zero
    field_simp
  · have h := apply_comp_eq_det_mul (Manifold.matrixChernSimonsForm
        (Manifold.frameConnectionEntry (isLocalFrameOn_scaledFraming ht Γ)) (toQuotient Γ x))
      ((mfderiv (𝓡 3) (𝓡 3) (toQuotient Γ) x).toLinearMap ∘ₗ (rightFrame x).toLinearMap) (A ht x)
    rw [hA] at h
    have h1 := (congrArg _ (funext fun i => mfderiv_leftFrame ht Γ x
      (EuclideanSpace.single i 1))).trans (matrixChernSimonsForm_scaledFraming ht Γ _)
    have h2 := h.symm.trans h1
    have h3 := congrArg (t * ·) h2
    simp only at h3
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_div_cancel₀ _ ht.ne'] at h3
    exact h3

/-- The flat bundle with the inclusion of the quaternion group as its holonomy is acyclic. -/
theorem isAcyclic_flatBundle_id (hu : IsHolonomyMap (dihedral 1) id) [Finite (dihedral 1)] :
    Gauge.IsAcyclic (hP := (flatBundle (dihedral 1) hu).isSmooth)
      ⟨(flatBundle (dihedral 1) hu).form, (flatBundle (dihedral 1) hu).mem_connections,
        (flatBundle (dihedral 1) hu).isFlat⟩ := by
  refine isAcyclic_flatBundle _ hu fun a ha => ?_
  have h1 := ha unitJ (unitJ_mem_dihedral 1)
  have h2 := ha (circle (Real.pi / 2)) (circle_mem_dihedral_iff.2 ⟨1, by push_cast; ring⟩)
  rw [id_eq, turn_unitJ] at h1
  have h3 : a 0 = 0 := by
    have := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 0) h1
    simp at this
    linarith
  have h4 : a 2 = 0 := by
    have := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) h1
    simp at this
    linarith
  have h5 : a = a 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [h3, h4]
  rw [id_eq, h5, map_smul, turn_circle_one, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi] at h2
  have h6 := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 1) h2
  have h7 : a 1 = 0 := by
    simp at h6
    linarith
  rw [h5, h7, zero_smul]

/-- **The gravitational Chern–Simons integral depends on the metric**, on a framed rational homology
sphere with an acyclic flat connection. -/
theorem exists_homologySphere_isGravitationalChernSimons_ne :
    ∃ X : Gauge.FramedFlatBundle (𝓡 3) S3,
    Manifold3.IsRationalHomologySphere (𝓡 3) X.manifold.carrier ∧
    Gauge.IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ∧ ∃ g g' s s',
      Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s ∧
      Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s' ∧ s ≠ s' := by
  have : Finite (dihedral 1) := finite_dihedral one_ne_zero
  have hu : IsHolonomyMap (dihedral 1) id := ⟨contMDiff_id, fun _ _ _ => rfl⟩
  obtain ⟨V, hV, h⟩ := exists_isGravitationalChernSimons (dihedral 1)
  obtain ⟨g, hg⟩ := h 1 one_pos
  obtain ⟨g', hg'⟩ := h 2 two_pos
  refine ⟨flatBundle (dihedral 1) hu, isRationalHomologySphere_quotientManifold _,
    isAcyclic_flatBundle_id hu, g, g', _, _, hg, hg', fun h => hV ?_⟩
  linarith

/-- The gravitational Chern–Simons integral depends on the metric, on a connected framed manifold
with an acyclic flat connection. -/
theorem exists_flatBundle_isGravitationalChernSimons_ne : ∃ X : Gauge.FramedFlatBundle (𝓡 3) S3,
    ConnectedSpace X.manifold.carrier ∧
    Gauge.IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ∧ ∃ g g' s s',
      Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s ∧
      Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s' ∧ s ≠ s' :=
  let ⟨X, hX, h⟩ := exists_homologySphere_isGravitationalChernSimons_ne
  ⟨X, hX.2.2.2.2.1, h⟩

end StatementNotions.Berger

end

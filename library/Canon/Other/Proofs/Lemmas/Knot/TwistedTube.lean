import Canon.Other.Proofs.Lemmas.Manifold.DehnSurgery
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation

/-!
# The standard tube with a twisted framing

The standard tube with one full twist in its framing still preserves orientation; its longitude is
the slope `1` of the standard framing, so longitudinal surgery along it gives back the 3-sphere.
-/

noncomputable section

open Topology Filter Set Metric

namespace Canon

open SolidTorus

/-- One full twist of `S¹ × ℂ`. -/
def circleFullTwist : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (p.1, (p.1 : ℂ) * p.2)
  invFun p := (p.1, ((p.1⁻¹ : Circle) : ℂ) * p.2)
  left_inv p := Prod.ext rfl (by
    show ((p.1⁻¹ : Circle) : ℂ) * ((p.1 : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul])
  right_inv p := Prod.ext rfl (by
    show (p.1 : ℂ) * (((p.1⁻¹ : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul])
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous fun p : Circle × ℂ => p.1⁻¹ := continuous_fst.inv
    exact continuous_fst.prodMk ((continuous_subtype_val.comp h).mul continuous_snd)

/-- The standard tube with one full twist in the framing. -/
def twistedStandardTube (p : SolidTorus) : SphereThree :=
  standardTubeMap (p.1, (p.1 : ℂ) * (p.2 : ℂ))

theorem isOpenEmbedding_standardTubeMap_twist :
    IsOpenEmbedding (standardTubeMap ∘ circleFullTwist) :=
  isOpenEmbedding_standardTubeMap.comp circleFullTwist.isOpenEmbedding

theorem isTube_twistedStandardTube : IsTube twistedStandardTube :=
  ⟨_, isOpenEmbedding_standardTubeMap_twist, fun _ => rfl⟩

theorem tubeCore_twistedStandardTube : tubeCore twistedStandardTube = standardCircle := by
  rw [← tubeCore_standardTube]
  simp [tubeCore, Function.comp_def, twistedStandardTube, standardTube, core]

/-- The twist in the coordinates `(t, x, y)`. -/
def twistCoordinates (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, Real.cos (v 0) * v 1 - Real.sin (v 0) * v 2,
    Real.sin (v 0) * v 1 + Real.cos (v 0) * v 2]

theorem standardTubeMap_twist_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ofSphereThree ((standardTubeMap ∘ circleFullTwist) (Circle.exp (v 0), ⟨v 1, v 2⟩)) =
      standardTubeChart (twistCoordinates v) := by
  have h : (Circle.exp (v 0) : ℂ) * ⟨v 1, v 2⟩ =
      ⟨Real.cos (v 0) * v 1 - Real.sin (v 0) * v 2,
        Real.sin (v 0) * v 1 + Real.cos (v 0) * v 2⟩ := by
    apply Complex.ext <;>
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  show ofSphereThree (standardTubeMap (Circle.exp (v 0), (Circle.exp (v 0) : ℂ) * ⟨v 1, v 2⟩)) = _
  rw [h]
  simp [standardTubeChart, twistCoordinates]

theorem continuous_twistCoordinates : Continuous twistCoordinates := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem injective_twistCoordinates : Function.Injective twistCoordinates := fun u v h => by
  have h0 : u 0 = v 0 := by simpa [twistCoordinates] using congrArg (fun x => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [twistCoordinates, h0] at h1 h2
  have hcs := Real.sin_sq_add_cos_sq (v 0)
  ext i
  fin_cases i
  · exact h0
  · show u 1 = v 1
    linear_combination Real.cos (v 0) * h1 + Real.sin (v 0) * h2 - (u 1 - v 1) * hcs
  · show u 2 = v 2
    linear_combination -Real.sin (v 0) * h1 + Real.cos (v 0) * h2 - (u 2 - v 2) * hcs

theorem hasFDerivAt_twistCoordinates :
    HasFDerivAt twistCoordinates
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i) (p i) 0 :=
    fun i => (p i).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i <;> simp only [twistCoordinates, Matrix.cons_val]
  · refine (hp 0).congr_fderiv ?_
    ext v
    simp [p]
  · refine (((hp 0).cos.mul (hp 1)).sub ((hp 0).sin.mul (hp 2))).congr_fderiv ?_
    ext v
    simp [p]
  · refine (((hp 0).sin.mul (hp 1)).add ((hp 0).cos.mul (hp 2))).congr_fderiv ?_
    ext v
    simp [p]

theorem twistCoordinates_zero : twistCoordinates 0 = 0 := by
  ext i
  fin_cases i <;> simp [twistCoordinates]

theorem continuous_standardTubeChart_twist :
    Continuous (standardTubeChart ∘ twistCoordinates) :=
  continuous_standardTubeChart.comp continuous_twistCoordinates

theorem locally_injective_standardTubeChart_twist (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ r > 0, InjOn (standardTubeChart ∘ twistCoordinates) (ball p r) := by
  obtain ⟨r, hr, hinj⟩ := locally_injective_standardTubeChart (twistCoordinates p)
  have hmem : twistCoordinates ⁻¹' ball (twistCoordinates p) r ∈ 𝓝 p :=
    continuous_twistCoordinates.continuousAt (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
  exact ⟨δ, hδ, (hinj.comp injective_twistCoordinates.injOn fun a ha => hsub ha)⟩

theorem hasFDerivAt_standardTubeChart_twist :
    HasFDerivAt (standardTubeChart ∘ twistCoordinates)
      (axesCycle : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
  have hd0 : HasFDerivAt standardTubeChart
      (axesCycle : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (twistCoordinates 0) := by
    rw [twistCoordinates_zero]
    exact hasFDerivAt_standardTubeChart
  have h := hd0.comp (0 : EuclideanSpace ℝ (Fin 3)) hasFDerivAt_twistCoordinates
  rwa [ContinuousLinearMap.comp_id] at h

theorem isOrientationPreservingAt_twistedChart (v : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt (fun u : EuclideanSpace ℝ (Fin 3) =>
      ofSphereThree ((standardTubeMap ∘ circleFullTwist) (Circle.exp (u 0), ⟨u 1, u 2⟩))) v := by
  rw [funext standardTubeMap_twist_eq]
  refine isOrientationPreservingAt_iff.2 ((hasLocalClass_iff_of_locally_injective
    continuous_standardTubeChart_twist locally_injective_standardTubeChart_twist v 0).2 ?_)
  refine isOrientationPreservingAt_iff.1 ((isOrientationPreservingAt_iff_det_pos
    hasFDerivAt_standardTubeChart_twist
    (Eventually.of_forall fun _ => continuous_standardTubeChart_twist.continuousAt)).2 ?_)
  rw [det_axesCycle]
  exact one_pos

theorem knotExterior_twistedStandardTube :
    knotExterior twistedStandardTube = knotExterior standardTube := by
  simp only [tubeExterior, Set.iUnion_const]
  congr 1
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, ⟨(q.1 : ℂ) * q.2, ?_⟩), ?_, rfl⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 q.2.2
    · simpa [SolidTorus.openPart, Circle.norm_coe] using hq
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, ⟨((q.1⁻¹ : Circle) : ℂ) * q.2, ?_⟩), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 q.2.2
    · simpa [SolidTorus.openPart, Circle.norm_coe] using hq
    · show standardTubeMap (q.1, (q.1 : ℂ) * (((q.1⁻¹ : Circle) : ℂ) * q.2)) = _
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
      rfl

/-- Longitudinal surgery in the twisted framing gives the 3-sphere. -/
theorem isDehnSurgery_twistedStandardTube_longitude :
    IsDehnSurgery twistedStandardTube (Slope.ofRat (0 : ℚ)) SphereThree := by
  have h := isTube_twistedStandardTube
  let η : SolidTorus ≃ₜ knotExterior twistedStandardTube :=
    (planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding).toHomeomorph.trans
      (Homeomorph.setCongr
        (knotExterior_standardTube.symm.trans knotExterior_twistedStandardTube.symm))
  let g : Torus ≃ₜ Torus :=
    { toFun := fun t => (t.2⁻¹, t.1 * t.2 * t.2)
      invFun := fun t => (t.2 * t.1 * t.1, t.1⁻¹)
      left_inv := fun t => Prod.ext (by simp [mul_assoc]) (inv_inv _)
      right_inv := fun t => Prod.ext (inv_inv _) (by simp [mul_assoc])
      continuous_toFun := continuous_snd.inv.prodMk
        ((continuous_fst.mul continuous_snd).mul continuous_snd)
      continuous_invFun := ((continuous_snd.mul continuous_fst).mul continuous_fst).prodMk
        continuous_fst.inv }
  have hη : ∀ u : Torus, h.isTubeFamily.boundaryTorus () u = η (boundaryMap (u.1 * u.2, u.1)) :=
    fun u => Subtype.ext <| by
      show twistedStandardTube (boundaryMap u) =
        planeSwap (standardTube (boundaryMap (u.1 * u.2, u.1)))
      rw [planeSwap_standardTube_boundaryMap]
      simp [twistedStandardTube, standardTube, boundaryMap]
  refine h.isDehnSurgery_of_homeomorph (η.symm.trans ((solidTorusTwist (-1)).trans η)) g
    (fun t => ?_) _ ?_
  · rw [hη t, hη (g t)]
    simp only [Homeomorph.trans_apply, η.symm_apply_apply]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show t.1 * t.2 = t.2⁻¹ * (t.1 * t.2 * t.2)
      rw [mul_comm (t.2⁻¹), mul_inv_cancel_right]
    · show (((t.1 * t.2) ^ (-1 : ℤ) : Circle) : ℂ) * (t.1 : ℂ) = ((t.2⁻¹ : Circle) : ℂ)
      rw [← Circle.coe_mul, zpow_neg_one, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  · refine Slope.ofCoprime_isRepresentedBy (Rat.isCoprime_num_den 0) ?_
    ext ⟨a, b⟩
    show b⁻¹ = 1 ↔ (a, b) ∈ Set.range (torusCurve 0 1)
    simp [torusCurve, eq_comm]

end Canon

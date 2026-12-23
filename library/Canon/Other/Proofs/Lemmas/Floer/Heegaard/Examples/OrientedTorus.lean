import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.OrientedSphere
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.TorusSplitting
import Canon.Other.Proofs.Lemmas.Knot.SliceOfConcordant
import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereTorus
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Quot
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation

/-!
# The Clifford torus in the oriented three-sphere

In the coordinates `(a, b, r) ↦ (exp (2πib), exp (r + 2πia))` of the standard tube the Clifford
torus is the plane `r = 0`, and a positive frame of the flat torus followed by `∂/∂r` is positive
for the standard orientation of `S³`.
-/

noncomputable section

open Metric Set Function Module Filter Topology
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The coordinates of the standard tube, with values in `ℝ⁴`. -/
def tubeCoordFour (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(√(1 + Real.exp (u 2) ^ 2))⁻¹ * Real.cos (2 * Real.pi * u 1),
    (√(1 + Real.exp (u 2) ^ 2))⁻¹ * Real.sin (2 * Real.pi * u 1),
    (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (Real.exp (u 2) * Real.cos (2 * Real.pi * u 0)),
    (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (Real.exp (u 2) * Real.sin (2 * Real.pi * u 0))]

/-- The coordinates of the standard tube. -/
def tubeCoord (u : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  standardTubeMap (Circle.exp (2 * Real.pi * u 1),
    (Real.exp (u 2) : ℂ) * Circle.exp (2 * Real.pi * u 0))

theorem coe_tubeCoord (u : EuclideanSpace ℝ (Fin 3)) : (tubeCoord u).1 = tubeCoordFour u := by
  have e : Complex.normSq ((Real.exp (u 2) : ℂ) * Circle.exp (2 * Real.pi * u 0)) =
      Real.exp (u 2) ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one, sq]
  have hr : ∀ x, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hi : ∀ x, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  ext i
  fin_cases i <;> simp only [tubeCoord, tubeCoordFour, standardTubeMap, SphereThree.mk', e] <;>
    simp [-Circle.coe_exp, hr, hi, Complex.exp_ofReal_re, Complex.exp_ofReal_im] <;> ring

/-- The same coordinates in the stereographic chart. -/
def tubeSpaceCoord (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofSphereThree (tubeCoord u)

theorem toSphereThree_tubeSpaceCoord (u : EuclideanSpace ℝ (Fin 3)) :
    toSphereThree (tubeSpaceCoord u) = tubeCoord u :=
  toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)

theorem contDiff_tubeCoordFour : ContDiff ℝ ∞ tubeCoordFour := by
  have h : ∀ i, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => u i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hN : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => (√(1 + Real.exp (u 2) ^ 2))⁻¹ :=
    ((contDiff_const.add ((h 2).exp.pow 2)).sqrt fun u => by positivity).inv fun u => by positivity
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [tubeCoordFour]
  · exact hN.mul (contDiff_const.mul (h 1)).cos
  · exact hN.mul (contDiff_const.mul (h 1)).sin
  · exact hN.mul ((h 2).exp.mul (contDiff_const.mul (h 0)).cos)
  · exact hN.mul ((h 2).exp.mul (contDiff_const.mul (h 0)).sin)

theorem contDiffOn_stereographicExtension :
    ContDiffOn ℝ ∞ stereographicExtension {x | x 3 ≠ 1} := by
  refine contDiffOn_euclidean.2 fun i => ?_
  have h : ∀ j : Fin 4, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x j / (1 - x 3))
      {x | x 3 ≠ 1} := fun j =>
    (contDiff_piLp_apply (p := 2)).contDiffOn.div
      (contDiffOn_const.sub (contDiff_piLp_apply (p := 2)).contDiffOn)
      fun x hx => sub_ne_zero.2 (Ne.symm hx)
  fin_cases i
  exacts [h 0, h 1, h 2]

theorem tubeCoordFour_three_ne_one (u : EuclideanSpace ℝ (Fin 3)) : tubeCoordFour u 3 ≠ 1 := by
  rw [← coe_tubeCoord, ← toSphereThree_tubeSpaceCoord]
  exact coe_toSphereThree_three_ne_one _

theorem contDiff_tubeSpaceCoord : ContDiff ℝ ∞ tubeSpaceCoord := by
  have h : tubeSpaceCoord = stereographicExtension ∘ tubeCoordFour := funext fun u =>
    show stereographicExtension (tubeCoord u).1 = _ by rw [coe_tubeCoord]; rfl
  rw [h]
  exact contDiffOn_stereographicExtension.comp_contDiff contDiff_tubeCoordFour
    tubeCoordFour_three_ne_one

/-- The coordinates have injective derivative. -/
theorem injective_fderiv_tubeCoordFour (u : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ tubeCoordFour u) := by
  set N : ℝ → ℝ := fun r => (√(1 + Real.exp r ^ 2))⁻¹ with hN
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set a := 2 * Real.pi * u 0
  set b := 2 * Real.pi * u 1
  have hd : ∀ i, HasDerivAt (fun t : ℝ => tubeCoordFour (u + t • v) i) 0 0 := fun i => by
    have h0 : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h1 : HasDerivAt (fun t : ℝ => tubeCoordFour (u + t • v)) (fderiv ℝ tubeCoordFour u v) 0 :=
      (contDiff_tubeCoordFour.differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 h0
        (by simp)
    rw [hv] at h1
    simpa [comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hlin : ∀ i, HasDerivAt (fun t : ℝ => u i + t * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (u i)
  -- turning back by the two angles separates the three coordinates
  have hE : HasDerivAt (fun t : ℝ => Real.exp (u 2 + t * v 2)) (Real.exp (u 2) * v 2) 0 := by
    simpa using (hlin 2).exp
  have hNd : HasDerivAt (fun t : ℝ => N (u 2 + t * v 2))
      (-(Real.exp (u 2) ^ 2 * v 2) / (√(1 + Real.exp (u 2) ^ 2)) ^ 3) 0 := by
    have hpos : (0 : ℝ) < 1 + Real.exp (u 2) ^ 2 := by positivity
    refine ((((hE.pow 2).const_add 1).sqrt (by simpa using hpos.ne')).inv
      (by simp [Real.sqrt_ne_zero', hpos])).congr_deriv ?_
    simp
    field_simp
  have hc : ∀ j, HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * (u j + t * v j)))
      (-Real.sin (2 * Real.pi * u j) * (2 * Real.pi * v j)) 0 := fun j => by
    simpa using ((hlin j).const_mul (2 * Real.pi)).cos
  have hs : ∀ j, HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (u j + t * v j)))
      (Real.cos (2 * Real.pi * u j) * (2 * Real.pi * v j)) 0 := fun j => by
    simpa using ((hlin j).const_mul (2 * Real.pi)).sin
  have e0 := (hd 0).unique (by simpa [tubeCoordFour, N] using hNd.fun_mul (hc 1))
  have e1 := (hd 1).unique (by simpa [tubeCoordFour, N] using hNd.fun_mul (hs 1))
  have e2 := (hd 2).unique (by simpa [tubeCoordFour, N] using hNd.fun_mul (hE.fun_mul (hc 0)))
  have e3 := (hd 3).unique (by simpa [tubeCoordFour, N] using hNd.fun_mul (hE.fun_mul (hs 0)))
  have hp : 0 < (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (2 * Real.pi) := by positivity
  have hb := Real.sin_sq_add_cos_sq b
  have ha := Real.sin_sq_add_cos_sq a
  have h1 : (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (2 * Real.pi) * v 1 = 0 := by
    linear_combination Real.sin b * e0 - Real.cos b * e1 -
      (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (2 * Real.pi) * v 1 * hb
  have h0 : (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (2 * Real.pi) * Real.exp (u 2) * v 0 = 0 := by
    linear_combination Real.sin a * e2 - Real.cos a * e3 -
      (√(1 + Real.exp (u 2) ^ 2))⁻¹ * (2 * Real.pi) * Real.exp (u 2) * v 0 * ha
  have h2 : -(Real.exp (u 2) ^ 2 * v 2) / (√(1 + Real.exp (u 2) ^ 2)) ^ 3 = 0 := by
    linear_combination -Real.cos b * e0 - Real.sin b * e1 -
      (-(Real.exp (u 2) ^ 2 * v 2) / (√(1 + Real.exp (u 2) ^ 2)) ^ 3) * hb
  ext i
  fin_cases i
  · simpa [hp.ne', (Real.exp_pos _).ne'] using h0
  · simpa [hp.ne'] using h1
  · have : √(1 + Real.exp (u 2) ^ 2) ≠ 0 := by positivity
    simpa [this, (Real.exp_pos _).ne'] using h2

theorem injective_fderiv_tubeSpaceCoord (u : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ tubeSpaceCoord u) := by
  have h : tubeCoordFour = (fun p => (toSphereThree p).1) ∘ tubeSpaceCoord := funext fun w => by
    rw [Function.comp_apply, toSphereThree_tubeSpaceCoord, coe_tubeCoord]
  have hu := injective_fderiv_tubeCoordFour u
  rw [h, fderiv_comp u (contDiff_coe_toSphereThree.differentiable (by simp) _)
    (contDiff_tubeSpaceCoord.differentiable (by simp) _)] at hu
  exact hu.of_comp (f := fderiv ℝ (fun p => (toSphereThree p).1) (tubeSpaceCoord u))

/-- The coordinates preserve the orientation of space. -/
theorem det_fderiv_tubeSpaceCoord_pos (u : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ tubeSpaceCoord u).toLinearMap := by
  set d := fun w => LinearMap.det (fderiv ℝ tubeSpaceCoord w).toLinearMap
  have hc : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (contDiff_tubeSpaceCoord.continuous_fderiv (by simp))
  have hne : ∀ w, d w ≠ 0 := fun w h => by
    have := LinearMap.ker_eq_bot.2 (injective_fderiv_tubeSpaceCoord w)
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' this
  have h0 : d 0 = Real.pi ^ 2 := by
    have hD : HasFDerivAt tubeSpaceCoord (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        !![Real.pi, 0, -(√2 / 4); 0, √2 * Real.pi, 0; Real.pi, 0, √2 / 4])) 0 := by
      let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
      have hp : ∀ i, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i) (p i) 0 :=
        fun i => (p i).hasFDerivAt
      have hE : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => Real.exp (v 2)) (p 2) 0 := by
        simpa using (hp 2).exp
      have hD : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
          (√(1 + Real.exp (v 2) ^ 2) - Real.exp (v 2) * Real.sin (2 * Real.pi * v 0))⁻¹)
          (-(1 / 2 : ℝ) • ((√2)⁻¹ • p 2 - (2 * Real.pi) • p 0)) 0 := by
        have h := (hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3))
          ((((hE.pow 2).const_add 1).sqrt (by simp)).sub
            (hE.fun_mul ((hp 0).const_mul (2 * Real.pi)).sin))
        refine h.congr_fderiv ?_
        ext v
        simp [p, show (1 : ℝ) + 1 = 2 by norm_num]
        ring
      have heq : ∀ v, tubeSpaceCoord v = !₂[Real.cos (2 * Real.pi * v 1) *
            (√(1 + Real.exp (v 2) ^ 2) - Real.exp (v 2) * Real.sin (2 * Real.pi * v 0))⁻¹,
          Real.sin (2 * Real.pi * v 1) *
            (√(1 + Real.exp (v 2) ^ 2) - Real.exp (v 2) * Real.sin (2 * Real.pi * v 0))⁻¹,
          Real.exp (v 2) * Real.cos (2 * Real.pi * v 0) *
            (√(1 + Real.exp (v 2) ^ 2) - Real.exp (v 2) * Real.sin (2 * Real.pi * v 0))⁻¹] := by
        intro v
        have hne : √(1 + Real.exp (v 2) ^ 2) ≠ 0 := by positivity
        have hd :
            √(1 + Real.exp (v 2) ^ 2) - Real.exp (v 2) * Real.sin (2 * Real.pi * v 0) ≠ 0 := by
          intro h
          refine tubeCoordFour_three_ne_one v ?_
          simp [tubeCoordFour]
          field_simp
          linarith
        ext i
        fin_cases i <;> simp [tubeSpaceCoord, ofSphereThree, coe_tubeCoord, tubeCoordFour] <;>
          field_simp
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
      intro i
      rw [hasFDerivWithinAt_univ]
      fin_cases i <;> simp only [heq]
      · refine (((hp 1).const_mul (2 * Real.pi)).cos.mul hD).congr_fderiv ?_
        ext v
        simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        ring_nf
        simp
        ring
      · refine (((hp 1).const_mul (2 * Real.pi)).sin.mul hD).congr_fderiv ?_
        ext v
        simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        rw [one_add_one_eq_two]
        linear_combination -(v 1) * Real.mul_self_sqrt (zero_le_two (α := ℝ))
      · refine ((hE.fun_mul ((hp 0).const_mul (2 * Real.pi)).cos).mul hD).congr_fderiv ?_
        ext v
        simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        rw [one_add_one_eq_two]
        linear_combination -2 * √2 * v 2 * Real.mul_self_sqrt (zero_le_two (α := ℝ))
    simp only [d, hD.fderiv]
    rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
      LinearMap.det_toLin, Matrix.det_fin_three]
    simp
    linear_combination (Real.pi ^ 2 / 2) * Real.mul_self_sqrt (zero_le_two (α := ℝ))
  by_contra h
  obtain ⟨w, hw⟩ := intermediate_value_univ u 0 hc
    (show (0 : ℝ) ∈ Icc (d u) (d 0) from ⟨not_lt.1 h, h0 ▸ sq_nonneg _⟩)
  exact hne w hw

/-- The inclusion of the plane of the torus, preceded by the normal direction. -/
def normalPlane : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v.2 0, v.2 1, v.1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

theorem normalPlane_apply (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    normalPlane v = !₂[v.2 0, v.2 1, v.1] := rfl

theorem preservesOrientation_normalPlane :
    PreservesOrientation normalPlane.toLinearMap
      (prodOrientation realOrientation (euclideanOrientation 2)) (euclideanOrientation 3) := by
  have hA : Bijective normalPlane.toLinearMap := by
    refine ⟨fun v w h => ?_, fun w => ⟨(w 2, !₂[w 0, w 1]), ?_⟩⟩
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
      simp [normalPlane_apply] at h0 h1 h2
      refine Prod.ext h2 (PiLp.ext fun i => ?_)
      fin_cases i
      exacts [h0, h1]
    · ext i; fin_cases i <;> simp [normalPlane_apply]
  refine (preservesOrientation_or_neg hA _ _).resolve_right fun hn => ?_
  obtain ⟨h, hn⟩ := hn
  have e₂ := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  let u : Fin (finrank ℝ ℝ) → ℝ := fun _ => 1
  let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i => EuclideanSpace.single (Fin.cast e₂ i) 1
  have hu : IsPositiveFrame realOrientation u := by
    convert isPositiveFrame_orientation_self ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)) using 1
    · rfl
    · funext i; simp [u]
  have hw : IsPositiveFrame (euclideanOrientation 2) w := by
    convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr e₂.symm)) using 1
    all_goals first | rfl | (funext i; simp [w])
  refine IsPositiveFrame.not_neg ?_ ((hn (prodFrame u w)).1
    ((isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hu, hw⟩)))
  unfold euclideanOrientation
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
    show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      (frameMap normalPlane.toLinearMap h (prodFrame u w) ∘
        finCongr finrank_euclideanSpace_fin.symm)) = !![0, 1, 0; 0, 0, 1; 1, 0, 0] from ?_]
  · rw [Matrix.det_fin_three]
    simp
  · ext i j
    simp only [Basis.toMatrix_apply, comp_apply, frameMap, prodFrame]
    match j with
    | 0 =>
      rw [show (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 3))) =
        Sum.inl (Fin.cast (finrank_self ℝ).symm 0) from
          (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
      fin_cases i <;> simp [normalPlane_apply, u]
    | 1 =>
      rw [show (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3))) =
        Sum.inr (Fin.cast e₂.symm 0) from
          (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
      fin_cases i <;> simp [normalPlane_apply, w]
    | 2 =>
      rw [show (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (2 : Fin 3))) =
        Sum.inr (Fin.cast e₂.symm 1) from
          (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
      fin_cases i <;> simp [normalPlane_apply, w]

theorem cliffordEmbedding_quot (b : EuclideanSpace ℝ (Fin 2)) :
    cliffordEmbedding (FlatTorus.quot b) = tubeCoord (normalPlane (0, b)) := by
  show standardTubeMap _ = standardTubeMap _
  simp [SolidTorus.boundaryMap, circleProdHomeomorph_apply, normalPlane_apply, FlatTorus.quot,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

theorem isSmoothEmbedding_cliffordEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ cliffordEmbedding := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, isEmbedding_cliffordEmbedding⟩
  obtain ⟨b, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  obtain ⟨Φ, hΦb, hΦ, hΦc, hΦc'⟩ := SliceOfConcordant.exists_diffeo contDiff_tubeSpaceCoord
    (injective_fderiv_tubeSpaceCoord (normalPlane (0, b))) rfl
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => normalPlane (p.2, p.1)
        invFun := fun v => (!₂[v 0, v 1], v 2)
        left_inv := fun p => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i <;> simp [normalPlane_apply]
          · simp [normalPlane_apply]
        right_inv := fun v => by ext i; fin_cases i <;> simp [normalPlane_apply]
        map_add' := fun p q => map_add normalPlane (p.2, p.1) (q.2, q.1)
        map_smul' := fun r p => map_smul normalPlane r (p.2, p.1) }
  have hplane : Continuous fun u : EuclideanSpace ℝ (Fin 2) => normalPlane (0, u) := by fun_prop
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(fun u => normalPlane (0, u)) ⁻¹' Φ.source, Φ.open_source.preimage hplane⟩
  let dom := FlatTorus.chart b ≫ₕ OpenPartialHomeomorph.ofSet (W : Set _) W.isOpen
  have hb : FlatTorus.chart b ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (FlatTorus.Space 2) :=
    IsManifold.subset_maximalAtlas ⟨b, rfl⟩
  have hdom : dom ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (FlatTorus.Space 2) :=
    dom.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hb).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hb).mono fun z hz => hz.2)
  let stereo : OpenPartialHomeomorph SphereThree (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := ofSphereThree
      invFun := toSphereThree
      source := {SphereThree.northPole}ᶜ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun p _ => toSphereThree_ne_northPole p
      left_inv' := fun _ hq => toSphereThree_ofSphereThree hq
      right_inv' := fun p _ => ofSphereThree_toSphereThree p
      open_source := isOpen_compl_singleton
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_ofSphereThree
      continuousOn_invFun := contMDiff_toSphereThree.continuous.continuousOn }
  have hstereo : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ofSphereThree stereo.source :=
    (contDiffOn_stereographicExtension.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn
      fun q (hq : q ≠ _) h => hq ((SphereThree.eq_northPole_iff _).2 h)).congr fun _ _ => rfl
  have hcod : stereo ≫ₕ Φ.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ SphereThree :=
    (stereo ≫ₕ Φ.symm).mem_maximalAtlas_of_contMDiffOn
      (hΦc'.contMDiffOn.comp (hstereo.mono inter_subset_left) fun z hz => hz.2)
      (contMDiff_toSphereThree.comp_contMDiffOn (hΦc.contMDiffOn.mono inter_subset_left))
  have hbox : b ∈ FlatTorus.box b := fun i => by simp
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    isEmbedding_cliffordEmbedding.continuous.continuousAt L dom (stereo ≫ₕ Φ.symm)
    ⟨⟨b, hbox, rfl⟩, ?_⟩ ?_ hdom hcod fun u hu => ?_
  · show FlatTorus.chart b (FlatTorus.quot b) ∈ W
    rw [FlatTorus.chart_quot hbox]
    exact hΦb
  · refine ⟨?_, ?_⟩
    · show cliffordEmbedding _ ≠ _
      rw [cliffordEmbedding_quot]
      exact standardTubeMap_ne_northPole _
    · show ofSphereThree (cliffordEmbedding (FlatTorus.quot b)) ∈ Φ.target
      rw [cliffordEmbedding_quot, ← tubeSpaceCoord, ← hΦ]
      exact Φ.map_source hΦb
  · have hu' : u ∈ (W : Set _) ∧ u ∈ FlatTorus.box b := by
      simpa [dom, FlatTorus.chart_target] using hu
    show Φ.symm (ofSphereThree (cliffordEmbedding (FlatTorus.quot u))) = normalPlane (0, u)
    rw [cliffordEmbedding_quot, ← tubeSpaceCoord, ← hΦ]
    exact Φ.left_inv hu'.1

/-- The difference of the squared lengths of the two complex coordinates. -/
def tubeSide (q : SphereThree) : ℝ := q.1 2 ^ 2 + q.1 3 ^ 2 - (q.1 0 ^ 2 + q.1 1 ^ 2)

theorem tubeSide_standardTube (p : SolidTorus) : tubeSide (standardTube p) ≤ 0 := by
  have h2 : Complex.normSq (p.2 : ℂ) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)
  have ha := axisRadiusSq_standardTubeMap (p.1, (p.2 : ℂ))
  have hs := SphereThree.sq_sum_eq_one (standardTube p)
  have hh : 1 / 2 ≤ 1 / (1 + Complex.normSq (p.2 : ℂ)) :=
    one_div_le_one_div_of_le (by linarith [Complex.normSq_nonneg (p.2 : ℂ)]) (by linarith)
  simp only [tubeSide, axisRadiusSq, standardTube] at *
  linarith

theorem tubeSide_planeSwap (q : SphereThree) : tubeSide (planeSwap q) = -tubeSide q := by
  simp [tubeSide, planeSwap, SphereThree.mk']

theorem tubeSide_tubeCoord (u : EuclideanSpace ℝ (Fin 3)) :
    tubeSide (tubeCoord u) = (Real.exp (u 2) ^ 2 - 1) / (Real.exp (u 2) ^ 2 + 1) := by
  have h : (√(1 + Real.exp (u 2) ^ 2)) ^ 2 = 1 + Real.exp (u 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [tubeSide, coe_tubeCoord]
  simp [tubeCoordFour, mul_pow, inv_pow, h]
  have ha := Real.sin_sq_add_cos_sq (2 * Real.pi * u 0)
  have hb := Real.sin_sq_add_cos_sq (2 * Real.pi * u 1)
  have : (1 + Real.exp (u 2) ^ 2) ≠ 0 := by positivity
  field_simp
  linear_combination (Real.exp (u 2) ^ 2 + 1) * (Real.exp (u 2) ^ 2 * ha - hb)

theorem contMDiff_tubeCoord : ContMDiff (𝓡 3) (𝓡 3) ∞ tubeCoord := by
  rw [show tubeCoord = toSphereThree ∘ tubeSpaceCoord from
    funext fun u => (toSphereThree_tubeSpaceCoord u).symm]
  exact contMDiff_toSphereThree.comp contDiff_tubeSpaceCoord.contMDiff

/-- The differential of the standard coordinates preserves orientations. -/
theorem preservesOrientation_differential_tubeCoord (u : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientation (differential (𝓡 3) (𝓡 3) tubeCoord u).toLinearMap
      (euclideanOrientation 3) ((ManifoldOrientation.sphere 3).orient (tubeCoord u)) := by
  have hcomp : differential (𝓡 3) (𝓡 3) tubeCoord u =
      (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree (tubeSpaceCoord u)).comp
        (fderiv ℝ tubeSpaceCoord u) := by
    rw [show tubeCoord = toSphereThree ∘ tubeSpaceCoord from
      funext fun v => (toSphereThree_tubeSpaceCoord v).symm, ← mfderiv_eq_fderiv]
    exact mfderiv_comp u (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (contDiff_tubeSpaceCoord.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp, ← toSphereThree_tubeSpaceCoord]
  exact ((preservesOrientation_self_iff_det_pos _ _).2 (det_fderiv_tubeSpaceCoord_pos u)).comp
    (preservesOrientationAt_toSphereThree (tubeSpaceCoord u))

/-- The radial vector crosses the Clifford torus from the standard solid torus into its
complement and, before a positive frame of the flat torus, is a positive frame. -/
theorem exists_crossing_vector_cliffordEmbedding (x : T2) : ∃ ν : EuclideanSpace ℝ (Fin 3),
    (∀ᶠ t : ℝ in 𝓝[>] 0, 0 < tubeSide ((extChartAt (𝓡 3) (cliffordEmbedding x)).symm
      (extChartAt (𝓡 3) (cliffordEmbedding x) (cliffordEmbedding x) + t • ν))) ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0, tubeSide ((extChartAt (𝓡 3) (cliffordEmbedding x)).symm
      (extChartAt (𝓡 3) (cliffordEmbedding x) (cliffordEmbedding x) + t • ν)) < 0) ∧
    PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) cliffordEmbedding x ν).toLinearMap
      (prodOrientation realOrientation ((FlatTorus.orientation 2).orient x))
      ((ManifoldOrientation.sphere 3).orient (cliffordEmbedding x)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨b, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  set p : EuclideanSpace ℝ (Fin 3) := normalPlane (0, b) with hp
  set e2 : EuclideanSpace ℝ (Fin 3) := normalPlane (1, 0) with he2
  rw [cliffordEmbedding_quot, ← hp]
  set z := tubeCoord p with hz
  set D := differential (𝓡 3) (𝓡 3) tubeCoord p
  set ν := D e2
  set c := extChartAt (𝓡 3) z z with hc
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => tubeSide ((extChartAt (𝓡 3) z).symm w)
  have hg : DifferentiableAt ℝ g c := by
    have hv : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun w => ((extChartAt (𝓡 3) z).symm w).1) c :=
      (contMDiff_coe_sphere.contMDiffAt).comp c ((contMDiffOn_extChartAt_symm z).contMDiffAt
        ((isOpen_extChartAt_target z).mem_nhds (mem_extChartAt_target z)))
    have hd := differentiableAt_euclidean.1
      ((contMDiffAt_iff_contDiffAt.1 hv).differentiableAt (by simp))
    show DifferentiableAt ℝ (fun w => _ - _) c
    exact (((hd 2).pow 2).fun_add ((hd 3).pow 2)).fun_sub (((hd 0).pow 2).fun_add ((hd 1).pow 2))
  have hline : HasDerivAt (fun s : ℝ => p + s • e2) e2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e2).const_add p
  have hext : HasFDerivAt (extChartAt (𝓡 3) z ∘ tubeCoord) D p := by
    have := ((contMDiff_tubeCoord p).mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h' : HasFDerivWithinAt (writtenInExtChartAt (𝓡 3) (𝓡 3) p tubeCoord) D (range (𝓡 3))
        (extChartAt (𝓡 3) p p) := this
    simpa [writtenInExtChartAt, mfld_simps, chartAt_self_eq, hasFDerivWithinAt_univ, hz] using h'
  have hcurve : HasDerivAt (fun s : ℝ => extChartAt (𝓡 3) z (tubeCoord (p + s • e2))) ν 0 :=
    hext.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hnear : (fun s : ℝ => g (extChartAt (𝓡 3) z (tubeCoord (p + s • e2)))) =ᶠ[𝓝 0]
      fun s : ℝ => (Real.exp s ^ 2 - 1) / (Real.exp s ^ 2 + 1) := by
    have hcont : Continuous fun s : ℝ => tubeCoord (p + s • e2) :=
      contMDiff_tubeCoord.continuous.comp (by fun_prop)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) (tubeCoord (p + (0 : ℝ) • e2)))] with s hs
    have hs' : tubeCoord (p + s • e2) ∈ (extChartAt (𝓡 3) z).source := by simpa [hz] using hs
    simp only [g, (extChartAt (𝓡 3) z).left_inv hs', tubeSide_tubeCoord]
    simp [hp, he2, normalPlane_apply]
  have hone : fderiv ℝ g c ν = 1 := by
    have h1 : HasDerivAt (fun s : ℝ => g (extChartAt (𝓡 3) z (tubeCoord (p + s • e2))))
        (fderiv ℝ g c ν) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp [hc, hz])
    have h2 : HasDerivAt (fun s : ℝ => (Real.exp s ^ 2 - 1) / (Real.exp s ^ 2 + 1)) 1 0 := by
      have h3 : HasDerivAt (fun s : ℝ => Real.exp s ^ 2) 2 0 := by
        simpa using (Real.hasDerivAt_exp (0 : ℝ)).fun_pow 2
      refine ((h3.sub_const 1).fun_div (h3.add_const 1) (by norm_num)).congr_deriv ?_
      norm_num
    exact h1.unique (h2.congr_of_eventuallyEq hnear)
  have h0 : g c = 0 := by
    simp [g, hc, hz, tubeSide_tubeCoord, hp, normalPlane_apply]
  have hslope : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < g (c + t • ν) / t := by
    have hd : HasDerivAt (fun t : ℝ => g (c + t • ν)) 1 0 := by
      have := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add c) (by simp)
      simpa [hone, comp_def] using this
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually
      (eventually_gt_nhds one_pos)] with t ht
    rw [slope_def_field, zero_smul, add_zero, h0, sub_zero, sub_zero] at ht
    exact ht
  refine ⟨ν, ?_, ?_, ?_⟩
  · filter_upwards [hslope.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    exact (div_pos_iff_of_pos_right ht0).1 ht
  · filter_upwards [hslope.filter_mono (nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne),
      self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    rcases div_pos_iff.1 ht with ⟨-, h'⟩ | ⟨h', -⟩
    · linarith
    · exact h'
  · let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      normalPlane.comp (ContinuousLinearMap.inr ℝ ℝ _)
    have h₁ := (isSmoothEmbedding_cliffordEmbedding.contMDiff.mdifferentiableAt
      (x := FlatTorus.quot b) (by simp)).hasMFDerivAt.comp b (FlatTorus.hasMFDerivAt_quot b)
    have h₂ := ((contMDiff_tubeCoord p).mdifferentiableAt (by simp)).hasMFDerivAt.comp b
      (P.hasMFDerivAt (x := b))
    rw [show cliffordEmbedding ∘ FlatTorus.quot = tubeCoord ∘ P from
      funext fun y => cliffordEmbedding_quot y] at h₁
    have hd : differential (𝓡 2) (𝓡 3) cliffordEmbedding (FlatTorus.quot b) = D.comp P :=
      (ContinuousLinearMap.comp_id _).symm.trans (hasMFDerivAt_unique h₁ h₂)
    have hA : (normalFirstMap (𝓡 3) (𝓡 2) cliffordEmbedding (FlatTorus.quot b) ν).toLinearMap =
        D.toLinearMap ∘ₗ normalPlane.toLinearMap := by
      refine LinearMap.ext fun v => ?_
      have : v = (v.1 • (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) + (0, v.2) := by simp
      conv_rhs => rw [this, LinearMap.comp_apply, map_add, map_add]
      simp [normalFirstMap, hd, ν, e2, P, ← map_smul]
    rw [hA]
    exact preservesOrientation_normalPlane.comp (preservesOrientation_differential_tubeCoord p)

end Canon.Floer.Heegaard.Examples

end

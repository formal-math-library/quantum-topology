/-
A family of almost complex structures that moves the straight rectangle through all heights.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Pieces
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndCoordinates
import Canon.Lemmas.Published5.StraightRectangle.Regular

/-!
# Structures that move with the height

The straight rectangle of height `h` is carried to the strips with other heights by the maps that
move the second marked point.  There it is no longer holomorphic for the complex structure, but for
another almost complex structure, which varies with the point of the strip.  For this family the
straight rectangle is not regular, as a change of height is no change of the equation.

## Main definitions

* `Published5.StraightRectangle.movingStructure`: this family, up to the first order in the height.

## Main results

* `Published5.StraightRectangle.heightDerivative_movingStructure`: the equation does not change with
  the height.
* `Published5.StraightRectangle.exists_not_isRegularRectangle`: the straight rectangle is not regular
  for this family.
-/

open scoped ContDiff Real Topology ComplexConjugate Manifold
open Set Complex Filter FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ} {d : ℕ} {m : ℝ × ℝ → ℂ} {χ : ℝ → ℝ}

/-- The almost complex structure `v ↦ i (cosh a v + sinh a D² v̄)`, where `a` is the change of
height times `χ'` and `D` the direction of the velocity. -/
def movingStructure (d : ℕ) (h : ℝ) (χ : ℝ → ℝ) (k : ℝ) (z : ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  turn d (I * Real.cosh ((k - h) * deriv χ (stripTime z))) +
    (turn d (I * Real.sinh ((k - h) * deriv χ (stripTime z)) *
      direction h (stripCoordinate z, stripTime z) ^ 2)).comp
        (starL' ℝ : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)).toContinuousLinearMap

theorem movingStructure_apply (k : ℝ) (z : ℂ) (v : Fin d → ℂ) (j : Fin d) :
    movingStructure d h χ k z v j = I * (Real.cosh ((k - h) * deriv χ (stripTime z)) * v j +
      Real.sinh ((k - h) * deriv χ (stripTime z)) *
        direction h (stripCoordinate z, stripTime z) ^ 2 * conj (v j)) := by
  show I * Real.cosh ((k - h) * deriv χ (stripTime z)) * v j +
    I * Real.sinh ((k - h) * deriv χ (stripTime z)) *
      direction h (stripCoordinate z, stripTime z) ^ 2 * conj (v j) = _
  ring

theorem norm_direction (h : ℝ) (p : ℝ × ℝ) : ‖direction h p‖ = 1 := by
  rw [direction, norm_div, norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 (slowness_ne_zero h (pt p)))]

/-- These are almost complex structures. -/
theorem movingStructure_movingStructure (k : ℝ) (z : ℂ) (v : Fin d → ℂ) :
    movingStructure d h χ k z (movingStructure d h χ k z v) = -v := by
  funext j
  rw [movingStructure_apply, movingStructure_apply, Pi.neg_apply]
  have h1 := norm_direction h (stripCoordinate z, stripTime z)
  generalize direction h (stripCoordinate z, stripTime z) = D at h1 ⊢
  generalize (k - h) * deriv χ (stripTime z) = a
  have h2 : D * conj D = 1 := by rw [mul_conj, normSq_eq_norm_sq, h1]; norm_num
  have h3 : ((Real.cosh a : ℝ) : ℂ) ^ 2 - ((Real.sinh a : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq a
  simp only [map_mul, map_add, conj_I, conj_ofReal, map_pow, conj_conj]
  linear_combination (Real.cosh a ^ 2 * v j - Real.sinh a ^ 2 * D ^ 2 * conj D ^ 2 * v j) * I_sq +
    Real.sinh a ^ 2 * v j * (D * conj D + 1) * h2 - v j * h3

theorem movingStructure_self (z : ℂ) : movingStructure d h χ h z = turn d I := by
  refine ContinuousLinearMap.ext fun v => funext fun j => ?_
  rw [movingStructure_apply, sub_self, zero_mul, Real.cosh_zero, Real.sinh_zero, ofReal_one,
    ofReal_zero, zero_mul, zero_mul, one_mul, add_zero]
  rfl

/-- The coordinates of a point of the strip. -/
theorem coordinates_stripPoint {p : ℝ × ℝ} (hp : p ∈ strip) :
    (stripCoordinate (stripPoint p), stripTime (stripPoint p)) = p := by
  rw [stripPoint_eq_stripMap]
  exact Prod.ext (IsTriangleEnd.stripCoordinate_trianglePoint hp) (stripTime_trianglePoint hp)

/-- The family is smooth. -/
theorem isSmoothOverRectangles_movingStructure (hχ : ContDiff ℝ ∞ χ) (h0 : χ =ᶠ[𝓝 0] 0)
    (h1 : χ =ᶠ[𝓝 h] 1) :
    IsSmoothOverRectangles (X := Fin d → ℂ) univ fun k z _ => movingStructure d h χ k z := by
  refine isSmoothOverRectangles_of_contDiffOn fun a ha => ?_
  set U : Set (ℝ × ℂ) := {a | a.1 ∈ univ ∧ ‖a.2‖ ≤ 1 ∧
    a.2 ∉ ({-I, -1, fourthVertex a.1, I} : Set ℂ)}
  have hU : ∀ a ∈ U, ‖a.2‖ ≤ 1 ∧ a.2 ≠ -I ∧ a.2 ≠ I := fun a ha =>
    ⟨ha.2.1, fun e => ha.2.2 (Or.inl e), fun e => ha.2.2 (Or.inr (Or.inr (Or.inr e)))⟩
  have hT : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℂ => stripTime a.2) U a :=
    (contDiffOn_stripTime a.2 (hU a ha).2).comp a contDiffWithinAt_snd fun b hb => (hU b hb).2
  have hA : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℂ => (a.1 - h) * deriv χ (stripTime a.2)) U a :=
    (contDiffWithinAt_fst.sub contDiffWithinAt_const).mul
      ((contDiff_infty_iff_deriv.1 hχ).2.contDiffAt.comp_contDiffWithinAt a hT)
  refine ((turn d).contDiff.contDiffAt.comp_contDiffWithinAt a (contDiffWithinAt_const.mul
    (ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt a hA.cosh))).add
      (((turn d).contDiff.contDiffAt.comp_contDiffWithinAt a ?_).clm_comp contDiffWithinAt_const)
  by_cases hz : deriv χ =ᶠ[𝓝 (stripTime a.2)] 0
  · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hT.continuousWithinAt.tendsto.eventually hz] with b hb
      simp [hb]
    · simp [hz.eq_of_nhds]
  · have hp : (stripCoordinate a.2, stripTime a.2) ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)} := by
      refine ⟨⟨stripCoordinate_mem_Icc_of_norm_le (hU a ha).1 (hU a ha).2.1 (hU a ha).2.2,
        mem_univ _⟩, fun e => hz ?_⟩
      rcases e with e | e
      · rw [show stripTime a.2 = 0 from (Prod.ext_iff.1 e).2]
        simpa using h0.deriv
      · rw [show stripTime a.2 = h from (Prod.ext_iff.1 e).2]
        simpa using h1.deriv
    refine (contDiffWithinAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt a
      hA.sinh)).mul (ContDiffWithinAt.pow ?_ 2)
    have h2 : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℂ => (stripCoordinate a.2, stripTime a.2)) U a :=
      ((contDiffOn_stripCoordinate a.2 (hU a ha)).comp a contDiffWithinAt_snd hU).prodMk hT
    have h3 : MapsTo (fun a : ℝ × ℂ => (stripCoordinate a.2, stripTime a.2)) U strip := fun b hb =>
      ⟨stripCoordinate_mem_Icc_of_norm_le (hU b hb).1 (hU b hb).2.1 (hU b hb).2.2, mem_univ _⟩
    exact ((contDiffOn_direction h _ hp).mono_of_mem_nhdsWithin (marked_mem_nhdsWithin hp)).comp a
      h2 h3

/-- The derivative of the equation in the height, as an operator. -/
theorem hasDerivAt_movingStructure (hχ : ContDiff ℝ ∞ χ) {p : ℝ × ℝ}
    (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    HasDerivAt (fun τ : ℝ => (1 + τ * deriv χ p.2)⁻¹ •
        movingStructure d h χ (h + τ) (stripPoint (p.1, p.2 + τ * χ p.2)))
      ((-deriv χ p.2) • turn d I + (turn d (I * deriv χ p.2 * direction h p ^ 2)).comp
        (starL' ℝ : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)).toContinuousLinearMap) 0 := by
  set γ : ℝ → ℝ × ℝ := fun τ => (p.1, p.2 + τ * χ p.2) with hγ
  have hγ0 : γ 0 = p := by simp [hγ]
  have hγs : ∀ τ, γ τ ∈ strip := fun τ => ⟨hp.1.1, mem_univ _⟩
  have e : ∀ τ, movingStructure d h χ (h + τ) (stripPoint (γ τ)) =
      turn d (I * Real.cosh (τ * deriv χ (γ τ).2)) +
        (turn d (I * Real.sinh (τ * deriv χ (γ τ).2) * direction h (γ τ) ^ 2)).comp
          (starL' ℝ : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)).toContinuousLinearMap := fun τ => by
    have h1 := Prod.ext_iff.1 (coordinates_stripPoint (hγs τ))
    rw [movingStructure, coordinates_stripPoint (hγs τ), show stripTime (stripPoint (γ τ)) = _
      from h1.2, add_sub_cancel_left]
  have hγ' : HasDerivAt γ (0, χ p.2) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) p.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const (χ p.2)).const_add p.2)
    simpa using h1
  have hχ' : Differentiable ℝ (deriv χ) :=
    (contDiff_infty_iff_deriv.1 hχ).2.differentiable (by simp)
  have hA : HasDerivAt (fun τ => τ * deriv χ (γ τ).2) (deriv χ p.2) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).mul ((hχ' (γ 0).2).hasDerivAt.comp (0 : ℝ) hγ'.snd)
    exact h1.congr_deriv (by simp [hγ0])
  obtain ⟨D', hD⟩ : ∃ D', HasDerivAt (fun τ => direction h (γ τ)) D' 0 := by
    have h1 := (differentiableWithinAt_direction h hp).hasFDerivWithinAt
    rw [← hγ0] at h1
    exact ⟨_, h1.comp_hasDerivAt (0 : ℝ) hγ' (Eventually.of_forall hγs)⟩
  have hc : HasDerivAt (fun τ => I * (Real.cosh (τ * deriv χ (γ τ).2) : ℂ)) 0 0 :=
    (hA.cosh.ofReal_comp.const_mul I).congr_deriv (by simp)
  have hs : HasDerivAt (fun τ => I * (Real.sinh (τ * deriv χ (γ τ).2) : ℂ) * direction h (γ τ) ^ 2)
      (I * deriv χ p.2 * direction h p ^ 2) 0 :=
    ((hA.sinh.ofReal_comp.const_mul I).mul (hD.pow 2)).congr_deriv (by simp [hγ0])
  have hM := ((turn d).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).add
    (((turn d).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs).clm_comp (hasDerivAt_const (0 : ℝ)
      (starL' ℝ : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)).toContinuousLinearMap))
  have hi : HasDerivAt (fun τ : ℝ => (1 + τ * deriv χ p.2)⁻¹) (-deriv χ p.2) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (deriv χ p.2)).const_add 1).inv (by simp)).congr_deriv
      (by simp)
  refine ((hi.smul hM).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
  · exact congrArg ((1 + τ * deriv χ p.2)⁻¹ • ·) (e τ)
  · simp only [map_zero, zero_add, ContinuousLinearMap.comp_zero, add_zero, zero_mul, inv_one,
      one_smul, hγ0, Function.comp_apply, Real.cosh_zero, Real.sinh_zero, Pi.add_apply]
    rw [ofReal_one, ofReal_zero, mul_one, mul_zero, zero_mul, map_zero,
      ContinuousLinearMap.zero_comp, add_zero, add_comm]

/-- **The equation does not change with the height.** -/
theorem heightDerivative_movingStructure (hχ : ContDiff ℝ ∞ χ) {r : StripRep d (Fin d → ℂ)}
    (hr : ∀ p ∈ strip \ {(0, 0), (0, h)}, r.map p = fun _ => m p)
    (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) :
    heightDerivative r (fun k z _ => movingStructure d h χ k z) h χ = 0 := by
  funext p
  by_cases hp : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
  · refine (if_pos (show p ∈ rectangleStrip h from hp)).trans ?_
    rw [fderivWithin_map hr hm hp]
    erw [(hasDerivAt_movingStructure hχ hp).deriv]
    have hK := slowness_ne_zero h (pt p)
    have h1 : direction h p ^ 2 * conj (slowness h (pt p))⁻¹ = (slowness h (pt p))⁻¹ := by
      have h2 : (‖slowness h (pt p)‖ : ℂ) ^ 2 = slowness h (pt p) * conj (slowness h (pt p)) := by
        rw [mul_conj, normSq_eq_norm_sq]
        norm_cast
      have h3 : conj (slowness h (pt p)) ≠ 0 := (map_ne_zero _).2 hK
      rw [direction, div_pow, h2, map_inv₀]
      field_simp
    have h4 : ((-deriv χ p.2) • turn d I + (turn d (I * deriv χ p.2 * direction h p ^ 2)).comp
        (starL' ℝ : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)).toContinuousLinearMap)
        (fun _ => (slowness h (pt p))⁻¹) = 0 := by
      funext j
      show (-deriv χ p.2) • (I * (slowness h (pt p))⁻¹) +
        I * deriv χ p.2 * direction h p ^ 2 * conj (slowness h (pt p))⁻¹ = 0
      rw [real_smul, ofReal_neg]
      linear_combination (I * (deriv χ p.2 : ℝ)) * h1
    erw [h4, map_zero, smul_zero]
    rfl
  · exact if_neg (show p ∉ rectangleStrip h from hp)

/-- **The structure near the height matters.**  There is a smooth family of almost complex
structures over the rectangles that is the complex structure at the height `h`, where the straight
rectangle in the plane is regular for the constant family and not for this one. -/
theorem exists_not_isRegularRectangle (hh : 0 < h) : ∃ (A B : ℝ)
    (φ : RectangleClass (level 1 0) (column 1 0) (level 1 A) (column 1 B) (0 : Fin 1 → ℂ)
      (fun _ => A * I) (fun _ => B + A * I) fun _ => B)
    (u : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ))
    (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)), IsSmoothOverRectangles univ J ∧
    (∀ k z q v, J k z q (J k z q v) = -v) ∧ J h = flat 1 ∧
    IsRegularRectangle (fun _ => flat 1) φ h u ∧ ¬ IsRegularRectangle J φ h u := by
  obtain ⟨m, A, B, φ, u, -, -, hmod, hu, hm, he, hx, hy, hv, hw⟩ := exists_mem_rectangleModuli hh 1
  obtain ⟨χ, hχ⟩ := exists_isVertexCutoff hh
  set J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) := fun k z _ =>
    movingStructure 1 h χ k z with hJ
  have hs : IsSmoothOverRectangles univ J :=
    isSmoothOverRectangles_movingStructure hχ.1 hχ.2.2.1 hχ.2.2.2
  have hJh : J h = flat 1 := funext fun z => funext fun q => movingStructure_self z
  have hsq : ∀ k z q v, J k z q (J k z q v) = -v := fun k z _ v =>
    movingStructure_movingStructure k z v
  refine ⟨A, B, φ, u, J, hs, hsq, hJh,
    isRegularRectangle_of_le_one hh le_rfl hmod hu hm he hx hy hv hw, fun hreg => ?_⟩
  obtain ⟨-, ⟨r, hr⟩, h1⟩ :=
    (isRegularRectangle_iff_forall hs univ_mem fun z _ q v => hsq h z q v).1 hreg
  obtain ⟨c, ξ, hξ, e⟩ := h1 r χ hr hχ _ (heightTarget_mem_rectangleTargets hh hχ (hJh ▸ hr) 1)
  rw [heightDerivative_movingStructure hχ.1 (fun p hp => (hr.map_eq p hp).trans (hu p hp)) hm,
    smul_zero, add_zero, hJh] at e
  exact one_ne_zero (eq_zero_of_rectangleOperator_eq hh hχ (hJh ▸ hr) hξ e)

end Published5.StraightRectangle

end

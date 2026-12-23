/-
The integral of the weight of the one-tetrahedron H-triangulation of the trefoil.
-/
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Integrals
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight
import Canon.Lemmas.StateIntegral.BalancedIntegral

/-!
# The value of the one-tetrahedron H-triangulation of the trefoil

A positive tetrahedron whose sides `0`, `3` and `1`, `2` are glued in pairs has one delta factor,
the variable of the first face.  Its partition function is the integral of the weight over the
variable of the second face, a Fourier transform of `1 / Φ_b`.  It equals
`exp (-πi/6) ν_{B,A} / Φ_b(2cC - c)` for the angles `2πA`, `2πB`, `2πC` at the edges `01`, `02`,
`03`, where `c = i(b + b⁻¹)/2`, `ν_{x,y} = exp (4πi c² x(x + y)) ν(x - y)` and
`ν(x) = exp (-πi c² (4x + 1)/6)`.

## Main results

* `QuantumTeichmuller.integral_tetrahedralFactor_trefoilLine`
* `QuantumTeichmuller.OrderedTriangulation.partitionFunction_trefoil`
-/

noncomputable section

open MeasureTheory Complex StateIntegral
open scoped Real

namespace QuantumTeichmuller

variable {b a₁ a₃ : ℝ}

/-- The Fourier transform of `1 / Φ_b` on a line in the strip, for `b ≤ 1`. -/
theorem integral_exp_div_phiAt_of_le_one (hb : 0 < b) (hb1 : b ≤ 1) (h1 : 0 < a₁) (h3 : 0 < a₃)
    (hs : a₁ + a₃ < 1) :
    ∫ t : ℝ, exp (2 * π * phiHalfWidth b * a₃ * t) / phiAt b t (a₁ - 1) =
      exp (π * I * ((2 * phiHalfWidth b) ^ 2 + 1) / 12 -
        2 * π * I * phiHalfWidth b ^ 2 * a₁ * a₃) * phiAt b 0 (1 - a₃) := by
  set h := phiHalfWidth b with hh
  have h0 : 0 < h := phiHalfWidth_pos hb
  have he : ((h * (a₁ - 1) : ℝ) * I : ℂ).im = h * (a₁ - 1) := by simp
  have key := integral_exp_div_faddeevPhi hb hb1 (e := ((h * (a₁ - 1) : ℝ) : ℂ) * I)
    (M := ((h * a₃ : ℝ) : ℂ) * I) (by rw [he, abs_lt]; constructor <;> nlinarith)
    (by simpa using mul_pos h0 h3) (by rw [he]; simp; nlinarith)
  rw [betaKappa_eq_betaPhase hb hb1, ← exp_conj, map_mul, conj_I, conj_ofReal,
    ← exp_add] at key
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) (key.trans ?_)
  · simp only [phiAt]
    congr 2
    · push_cast
      linear_combination (2 * (π : ℂ) * h * a₃ * t) * I_sq
    · push_cast; ring
  · rw [phiAt, betaPhase]
    congr 2
    · push_cast
      linear_combination (2 * (π : ℂ) * h ^ 2 * a₁ * a₃ * I) * I_sq
    · push_cast; ring

/-- The Fourier transform of `1 / Φ_b` on a line in the strip. -/
theorem integral_exp_div_phiAt (hb : 0 < b) (h1 : 0 < a₁) (h3 : 0 < a₃) (hs : a₁ + a₃ < 1) :
    ∫ t : ℝ, exp (2 * π * phiHalfWidth b * a₃ * t) / phiAt b t (a₁ - 1) =
      exp (π * I * ((2 * phiHalfWidth b) ^ 2 + 1) / 12 -
        2 * π * I * phiHalfWidth b ^ 2 * a₁ * a₃) * phiAt b 0 (1 - a₃) := by
  rcases le_total b 1 with hb1 | hb1
  · exact integral_exp_div_phiAt_of_le_one hb hb1 h1 h3 hs
  have hh : phiHalfWidth b⁻¹ = phiHalfWidth b := by
    simp only [phiHalfWidth, inv_inv, add_comm]
  have key := integral_exp_div_phiAt_of_le_one (inv_pos.2 hb) (inv_le_one_of_one_le₀ hb1) h1 h3 hs
  have ha : |a₁ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hc : |1 - a₃| < 1 := by rw [abs_lt]; constructor <;> linarith
  simp only [hh, phiAt_inv hb ha, phiAt_inv hb hc] at key
  exact key

/-- The integral of the weight over the line of the H-triangulation of the trefoil:
`exp (-πi/6) ν_{B,A} / Φ_b(2cC - c)` with `a₁ = 2A`, `a₃ = 2C` and `A + B + C = 1/2`. -/
theorem integral_tetrahedralFactor_trefoilLine (hb : 0 < b) (h1 : 0 < a₁) (h3 : 0 < a₃)
    (hs : a₁ + a₃ < 1) :
    ∫ y : ℝ, tetrahedralFactor b 1 a₁ a₃ ![0, y, y, 0] =
      let c : ℂ := I * ((b + b⁻¹ : ℝ) : ℂ) / 2
      let A : ℂ := a₁ / 2
      let B : ℂ := (1 - a₁ - a₃) / 2
      let C : ℂ := a₃ / 2
      exp (-(π * I / 6)) *
          (exp (4 * π * I * c ^ 2 * B * (B + A)) *
            exp (-(π * I * c ^ 2 * (4 * (B - A) + 1) / 6))) /
        faddeevPhiC b (2 * c * C - c) := by
  dsimp only
  set h := phiHalfWidth b with hh
  have hQ : (b : ℂ) + (b : ℂ)⁻¹ = ((2 * h : ℝ) : ℂ) := by
    rw [hh, phiHalfWidth]; push_cast; ring
  have hb2 : b + b⁻¹ = 2 * h := by rw [hh, phiHalfWidth]; ring
  have hw : ∀ y : ℝ, tetrahedralFactor b 1 a₁ a₃ ![0, y, y, 0] =
      exp (weightPhase (2 * h) a₁ a₃ * I) *
        (exp (2 * π * h * a₃ * ((-y : ℝ) : ℂ)) / phiAt b (-y) (a₁ - 1)) := fun y => by
    rw [tetrahedralFactor_eq_extWeight (mul_pos two_pos (phiHalfWidth_pos hb)) hQ, extWeight,
      if_pos rfl, posWeight, AndersenKashaev.faddeevPhiC_ofReal hb, phiAt, ← hh]
    simp only [mul_div_assoc', ← exp_add]
    congr 2
    · simp; ring
    · simp; ring
  simp only [hw]
  rw [integral_const_mul, integral_neg_eq_self
      (fun t : ℝ => exp (2 * π * h * a₃ * (t : ℂ)) / phiAt b t (a₁ - 1)) volume,
    integral_exp_div_phiAt hb h1 h3 hs]
  have hc : |1 - a₃| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hc' : |-(1 - a₃)| < 1 := by rwa [abs_neg]
  have hne := phiAt_ne_zero hb (r := 0) hc'
  have hinv := phiAt_mul_neg hb (r := 0) hc
  rw [neg_zero] at hinv
  rw [eq_div_of_mul_eq hne hinv, phi_zero_sq hb,
    show faddeevPhiC b (2 * (I * ((b + b⁻¹ : ℝ) : ℂ) / 2) * (a₃ / 2) -
        I * ((b + b⁻¹ : ℝ) : ℂ) / 2) = phiAt b 0 (-(1 - a₃)) by
    rw [AndersenKashaev.faddeevPhiC_ofReal hb, phiAt, hb2]; congr 1; push_cast; ring]
  simp only [← exp_add, ← mul_div_assoc]
  congr 2
  rw [hb2, weightPhase, inversionPhase, ← hh]
  push_cast
  ring_nf
  simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
  ring

namespace OrderedTriangulation

variable (X : OrderedTriangulation) (e : Fin 2 ≃ X.Face) (t₀ : X.Tet)

/-- The point of the zero set of the forms with second coordinate `y`. -/
def trefoilPoint (y : ℝ) (f : X.Face) : ℝ :=
  (![0, y] : Fin 2 → ℝ) (e.symm f)

variable {X e t₀}

/-- If the only form is the variable of the first of two faces, the constraint measure is Lebesgue
measure of the variable of the second. -/
theorem constraintMeasure_eq_map_line (ht : ∀ t, t = t₀)
    (hL : ∀ x t, X.faceForms x t = x (e 0)) :
    X.constraintMeasure = Measure.map (X.trefoilPoint e) volume := by
  classical
  have hsurj : Function.Surjective X.faceForms := fun u => ⟨fun f => if f = e 0 then u t₀ else 0,
    funext fun t => by rw [hL, if_pos rfl, ht t]⟩
  set S := X.faceSection
  have hS : ∀ u t, S u (e 0) = u t := fun u t => by
    have h := (X.faceForms.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hsurj)).choose_spec
    have h' := congrFun (LinearMap.congr_fun h u) t
    rw [LinearMap.comp_apply, hL, LinearMap.id_apply] at h'
    rw [← h']
    simp only [S, faceSection, dif_pos hsurj]
  set c : ℝ := S (fun _ => 1) (e 1)
  let g : ℝ × ℝ → X.Face → ℝ := fun p f => (![p.1, p.2] : Fin 2 → ℝ) (e.symm f)
  have hg : MeasurePreserving g (volume.prod volume) volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : X.Face => ℝ) e).comp
      ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)).congr
      (by fun_prop) (.of_forall fun p => funext fun f => by
        obtain ⟨i, rfl⟩ := e.surjective f
        simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
        simp [g, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo, piFinTwoEquiv])
  have hset : g ⁻¹' (X.faceForms ⁻¹' Set.Icc 0 1) = Set.Icc 0 1 ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, hL, Set.mem_prod, Set.mem_univ, and_true]
    simp [g, show ∀ P : Prop, (∀ _ : X.Tet, P) ↔ P from fun P => ⟨fun h => h t₀, fun h _ => h⟩]
  have hp : Measurable fun x => x - S (X.faceForms x) := measurable_id.sub
    (S.continuous_of_finiteDimensional.measurable.comp
      X.faceForms.continuous_of_finiteDimensional.measurable)
  have hr := hg.restrict_preimage
    (X.faceForms.continuous_of_finiteDimensional.measurable
      (measurableSet_Icc (a := (0 : X.Tet → ℝ)) (b := 1)))
  have hfun : (fun x => x - S (X.faceForms x)) ∘ g =
      X.trefoilPoint e ∘ Prod.snd ∘ fun p : ℝ × ℝ => (p.1, p.2 + -(c * p.1)) := by
    funext p f
    obtain ⟨i, rfl⟩ := e.surjective f
    have hu : X.faceForms (g p) = p.1 • (fun _ => (1 : ℝ) : X.Tet → ℝ) := funext fun t => by
      simp [hL, g]
    simp only [Function.comp_apply, Pi.sub_apply, hu, map_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [g, trefoilPoint, hS (fun _ => 1) t₀]
    · simp [g, trefoilPoint, c]; ring
  have hm : Measurable (X.trefoilPoint e) := measurable_pi_iff.2 fun f => by
    unfold trefoilPoint
    generalize e.symm f = i
    fin_cases i
    · simp
    · simpa using measurable_id'
  have hskew : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + -(c * p.1)))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun u y => y + -(c * u)) (by fun_prop)
      (.of_forall fun u => (measurePreserving_add_right volume (-(c * u))).map_eq)
  rw [constraintMeasure, if_pos hsurj, ← hr.map_eq, Measure.map_map hp hr.measurable, hfun, hset,
    ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_map hm (measurable_snd.comp hskew.measurable),
    ← Measure.map_map measurable_snd hskew.measurable, hskew.map_eq, Measure.map_snd_prod,
    Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- **The one-tetrahedron H-triangulation of the trefoil.**  A positive tetrahedron with the
sides `0`, `3` and `1`, `2` glued has the partition function
`exp (-πi/6) ν_{B,A} / Φ_b(2cC - c)`, for `2πA`, `2πB`, `2πC` the angles at the edges `01`, `02`,
`03`. -/
theorem partitionFunction_trefoil (ht : ∀ t, t = t₀)
    (he : ∀ i, X.face t₀ i = e ((![0, 1, 1, 0] : Fin 4 → Fin 2) i)) (hε : X.sign t₀ = 1)
    (α : X.Shape) (hb : 0 < b) (hi : Integrable (α.integrand b) X.constraintMeasure) :
    α.partitionFunction b 1 =
      let c : ℂ := I * ((b + b⁻¹ : ℝ) : ℂ) / 2
      let A : ℂ := α.angle t₀ 0 / (2 * π)
      let B : ℂ := α.angle t₀ 1 / (2 * π)
      let C : ℂ := α.angle t₀ 2 / (2 * π)
      exp (-(π * I / 6)) *
          (exp (4 * π * I * c ^ 2 * B * (B + A)) *
            exp (-(π * I * c ^ 2 * (4 * (B - A) + 1) / 6))) /
        faddeevPhiC b (2 * c * C - c) := by
  classical
  have hL : ∀ x t, X.faceForms x t = x (e 0) := fun x t => by
    rw [ht t]
    simp [faceForms, he]
  have hm : MeasurableEmbedding (X.trefoilPoint e) := by
    refine Continuous.measurableEmbedding (continuous_pi fun f => ?_) fun y y' h => ?_
    · unfold trefoilPoint
      generalize e.symm f = i
      fin_cases i <;> simp <;> fun_prop
    · simpa [trefoilPoint] using congrFun h (e 1)
  have hw : ∀ y, α.integrand b (X.trefoilPoint e y) *
      (1 : (X.BoundaryFace → ℝ) → ℂ) (X.boundaryValues (X.trefoilPoint e y)) =
      tetrahedralFactor b 1 (α.angle t₀ 0 / π) (α.angle t₀ 2 / π) ![0, y, y, 0] := fun y => by
    rw [Pi.one_apply, mul_one, Shape.integrand,
      Fintype.prod_eq_single t₀ fun t h => absurd (ht t) h, hε]
    congr 1
    funext i
    rw [he]
    fin_cases i <;> simp [trefoilPoint]
  rw [α.partitionFunction_eq_integral (φ := 1) (by simpa using hi),
    constraintMeasure_eq_map_line ht hL, hm.integral_map]
  simp only [hw]
  have h0 := α.angle_pos t₀ 0
  have h1 := α.angle_pos t₀ 1
  have h2 := α.angle_pos t₀ 2
  have hsum := α.sum_angle t₀
  rw [Fin.sum_univ_three] at hsum
  rw [integral_tetrahedralFactor_trefoilLine hb (by positivity) (by positivity) (by
    rw [← add_div, div_lt_one Real.pi_pos]; linarith)]
  have e1 : (α.angle t₀ 1 : ℂ) = π - α.angle t₀ 0 - α.angle t₀ 2 := by
    rw [← hsum]; push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [e1]
  push_cast
  field_simp

end OrderedTriangulation

end QuantumTeichmuller

end

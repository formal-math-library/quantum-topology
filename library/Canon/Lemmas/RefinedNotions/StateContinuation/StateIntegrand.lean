import Canon.Lemmas.RefinedNotions.StateContinuation.DilogarithmPieces
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped

/-!
# The integrand of a partition function as a phase times factors

The weight of a tetrahedron is a phase times a function of the argument of its dilogarithm, whose
parameters are affine in the angles.  A gauge transformation of the angles is a translation of the
contour.

## Main definitions

* `RefinedNotions.StateContinuation.signedFactor`: a function, or its reflected conjugate.
* `RefinedNotions.StateContinuation.angleParameter`: the parameters of given angles.

## Main results

* `RefinedNotions.StateContinuation.integrand_eq_phaseIntegrand`
* `RefinedNotions.StateContinuation.phaseForm_gaugeShift_add`
-/

noncomputable section

open Complex Filter Topology Finset QuantumTeichmuller OrderedTriangulation
open scoped Real ComplexConjugate

namespace RefinedNotions.StateContinuation

/-- The function `f` for a positive tetrahedron, and its reflected conjugate for a negative one. -/
def signedFactor (ε : ℤˣ) (f : ℂ → ℂ) : ℂ → ℂ :=
  if ε = 1 then f else fun w => conj (f (conj w))

/-- The parameters that belong to those of `D` for a tetrahedron of the sign `ε`. -/
def signedRegion (ε : ℤˣ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun d => (d.1, ((ε : ℤ) : ℝ) * d.2)) ⁻¹' D

theorem HasDecay.signedFactor {D : Set (ℝ × ℝ)} {g : ℂ → ℂ} (h : HasDecay D g) (ε : ℤˣ) :
    HasDecay (signedRegion ε D) (signedFactor ε g) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [signedRegion, StateContinuation.signedFactor] using h
  · simpa [signedRegion, StateContinuation.signedFactor] using h.conj

/-- Regions for tetrahedra of both signs are convex. -/
theorem convex_signedRegion (ε : ℤˣ) {D : Set (ℝ × ℝ)} (h : Convex ℝ D) :
    Convex ℝ (signedRegion ε D) :=
  h.is_linear_preimage (f := fun d : ℝ × ℝ => (d.1, ((ε : ℤ) : ℝ) * d.2))
    ⟨fun d e => by simp [mul_add], fun r d => by simp [mul_left_comm]⟩

/-- Sums of functions for tetrahedra of both signs. -/
theorem signedFactor_eq_sum {ι : Type*} [Fintype ι] (ε : ℤˣ) {f : ℂ → ℂ} {g : ι → ℂ → ℂ} {d : ℝ × ℝ}
    (h : ∀ x : ℝ, f (x + (((ε : ℤ) : ℝ) * d.2 : ℝ) * I) =
      ∑ j, g j (x + (((ε : ℤ) : ℝ) * d.2 : ℝ) * I)) (x : ℝ) :
    signedFactor ε f (x + d.2 * I) = ∑ j, signedFactor ε (g j) (x + d.2 * I) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [signedFactor] using h x
  · have h1 := congrArg conj (h x)
    simpa [signedFactor] using h1

variable {b : ℂ} {Q : ℝ}

/-- The reciprocal of the quantum dilogarithm, with the real axis on an end of the strip. -/
def dilogarithmFactor (b : ℂ) (Q : ℝ) (w : ℂ) : ℂ :=
  (faddeevPhiC b (w - Q / 2 * I))⁻¹

/-- The weight of a tetrahedron as a phase times a function of the argument of the dilogarithm. -/
theorem extWeight_eq (b : ℂ) (Q : ℝ) (ε : ℤˣ) (a₁ a₃ u x₀ : ℝ) :
    extWeight b Q ε a₁ a₃ u x₀ =
      exp ((((ε : ℤ) : ℝ) * weightPhase Q a₁ a₃ : ℝ) * I) *
        exp ((2 * π * (((ε : ℤ) : ℝ) * (x₀ * u)) : ℝ) * I) *
        factor (signedFactor ε (dilogarithmFactor b Q)) (π * Q * a₃ : ℝ)
          (((ε : ℤ) : ℝ) * (a₁ * (Q / 2)) : ℝ) u := by
  have key : posWeight b Q a₁ a₃ u x₀ = exp ((weightPhase Q a₁ a₃ : ℝ) * I) *
      exp ((2 * π * (x₀ * u) : ℝ) * I) * (exp ((π * Q * a₃ : ℝ) * u) *
        dilogarithmFactor b Q (u + (a₁ * (Q / 2) : ℝ) * I)) := by
    rw [posWeight, dilogarithmFactor, div_eq_mul_inv, ← mul_assoc, ← exp_add, ← exp_add]
    congr 2
    · push_cast
      ring
    · congr 1
      push_cast
      ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [extWeight, factor, signedFactor] using key
  · rw [extWeight, if_neg (by decide), conj_ofReal, conj_ofReal, key]
    simp only [map_mul, ← exp_conj, conj_ofReal, conj_I, factor, signedFactor,
      if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
    simp [Complex.conj_ofNat]

variable {X : OrderedTriangulation}

/-- The parameters `(Q a₂, Q a₀ / (2π))` of the angles `a`. -/
def angleParameter (Q : ℝ) (a : Fin 3 → ℝ) : ℝ × ℝ :=
  (Q * a 2, Q / (2 * π) * a 0)

/-- The distances of the parameters from the ends of the region of decay are positive multiples of
the angles. -/
theorem edgeRate_angleParameter (hQ : 0 < Q) {a : Fin 3 → ℝ} (ha : ∑ j, a j = π) {j : Fin 3}
    (hj : 0 < a j) : 0 < edgeRate Q (angleParameter Q a) j := by
  rw [Fin.sum_univ_three] at ha
  have hπ := Real.pi_pos
  fin_cases j
  · exact mul_pos (by positivity) hj
  · have e : π * Q - Q * a 2 - 2 * π * (Q / (2 * π) * a 0) = Q * a 1 := by
      field_simp
      linear_combination -ha
    exact (mul_pos hQ hj).trans_eq e.symm
  · exact mul_pos hQ hj

variable (X) in
/-- The phase of the state integral that depends on the angles alone. -/
def anglePhase (Q : ℝ) (a : X.Tet → Fin 3 → ℝ) : ℝ :=
  ∑ t, ((X.sign t : ℤ) : ℝ) * weightPhase Q (a t 0 / π) (a t 2 / π)

variable (X) in
/-- The argument of the dilogarithm of a tetrahedron. -/
def shearForm (t : X.Tet) : (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 2)

/-- **The integrand of a partition function** as a phase times functions of the arguments of the
dilogarithms. -/
theorem integrand_eq_phaseIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E →L[ℝ] X.Face → ℝ) (r : E) :
    α.integrand b (e r) = exp ((anglePhase X Q α.angle : ℝ) * I) *
      phaseIntegrand (X.phaseForm.compl₁₂ e.toLinearMap e.toLinearMap)
        (fun t => shearForm X t ∘ₗ e.toLinearMap)
        (fun t => signedFactor (X.sign t) (dilogarithmFactor b Q))
        (fun t => ((angleParameter Q (α.angle t)).1 : ℝ))
        (fun t => (((X.sign t : ℤ) : ℝ) * (angleParameter Q (α.angle t)).2 : ℝ)) r := by
  rw [α.integrand_eq_prod hQ hb, anglePhase, phaseIntegrand, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.coe_coe, phaseForm_apply, mul_sum, ofReal_sum, ofReal_sum, sum_mul, sum_mul,
    exp_sum, exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  have hπ := Real.pi_ne_zero
  rw [extWeight_eq, mul_assoc]
  have e1 : π * Q * (α.angle t 2 / π) = (angleParameter Q (α.angle t)).1 := by
    simp only [angleParameter]
    field_simp
  have e2 : α.angle t 0 / π * (Q / 2) = (angleParameter Q (α.angle t)).2 := by
    simp only [angleParameter]
    field_simp
  rw [e1, e2]
  rfl

/-- The argument of the dilogarithm moves by the change of the first angle. -/
theorem shearVar_gaugeShift (Q : ℝ) (g : X.Edge → ℝ) (t : X.Tet) :
    X.shearVar (gaugeShift Q g) t =
      ((X.sign t : ℤ) : ℝ) * (Q / 2 * X.cyclicDiff t (X.pairSum g t) 0) := by
  have hε : ((X.sign t : ℤ) : ℝ) * ((X.sign t : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]
  have h : X.cyclicDiff t (X.pairSum g t) 0 =
      ((X.sign t : ℤ) : ℝ) * (X.pairSum g t 1 - X.pairSum g t 2) := rfl
  simp only [shearVar, gaugeShift, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, (faceShift_sub g t).1, h]
  linear_combination (-(Q / 2) * (X.pairSum g t 1 - X.pairSum g t 2)) * hε

/-- The phases of the gauge shift cancel the changes of the third angles. -/
theorem phaseForm_gaugeShift_add {g : X.Edge → ℝ} (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0)
    (Q : ℝ) {x : X.Face → ℝ} (hx : X.faceForms x = 0) :
    ∑ t, π * Q * X.cyclicDiff t (X.pairSum g t) 2 * X.shearVar x t =
      -(X.phaseForm x (gaugeShift Q g) + X.phaseForm (gaugeShift Q g) x) := by
  rw [← sub_eq_zero, phaseForm_apply, phaseForm_apply, ← mul_add, ← sum_add_distrib, mul_sum,
    sub_neg_eq_add, ← sum_add_distrib]
  have h : ∀ t, π * Q * X.cyclicDiff t (X.pairSum g t) 2 * X.shearVar x t +
      2 * π * (((X.sign t : ℤ) : ℝ) * (x (X.face t 0) * X.shearVar (gaugeShift Q g) t) +
        ((X.sign t : ℤ) : ℝ) * (gaugeShift Q g (X.face t 0) * X.shearVar x t)) =
      -(π * Q) * (((X.sign t : ℤ) : ℝ) *
        ∑ i : Fin 4, (-1) ^ (i : ℕ) * x (X.face t i) * sideCharge g (t, i)) := fun t => by
    have h2 : X.cyclicDiff t (X.pairSum g t) 2 =
      ((X.sign t : ℤ) : ℝ) * (X.pairSum g t 0 - X.pairSum g t 1) := rfl
    rw [sum_charge_tet g t (fun i => x (X.face t i)) (congrFun hx t), h2]
    simp only [shearVar, gaugeShift, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, (faceShift_sub g t).1, (faceShift_sub g t).2]
    obtain ⟨p0, p1, p2⟩ := pairSum_eq g t
    rw [p0, p1, p2]
    ring
  simp only [h, ← mul_sum]
  rw [sum_sideCharge_eq_zero hg x, mul_zero]

end RefinedNotions.StateContinuation

end

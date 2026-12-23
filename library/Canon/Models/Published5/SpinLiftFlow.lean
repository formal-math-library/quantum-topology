import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Teichmuller.HolonomyLift.Sanity
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Closed curves over the covering transformations of a hyperbolic surface

A matrix of `SL(2, ℝ)` of trace at least `2` lies on a one-parameter group.  When the matrix is a
covering transformation of a hyperbolic surface, an orbit of this group projects to a closed curve
of the surface, and the matrix is the lift of the holonomy along it.
-/

open UpperHalfPlane Manifold
open scoped Manifold ContDiff MatrixGroups

namespace Published5.SpinLiftModel

/-- The coefficients of a one-parameter group in terms of a matrix of trace `2 x`. -/
theorem exists_coefficients {x : ℝ} (hx : 1 ≤ x) : ∃ C D : ℝ → ℝ, ContDiff ℝ ∞ C ∧
    ContDiff ℝ ∞ D ∧ C 0 = 1 ∧ D 0 = 0 ∧ C 1 = x ∧ D 1 = 1 ∧ HasDerivAt C 0 0 ∧
    (∃ d, d ≠ 0 ∧ HasDerivAt D d 0) ∧ (∀ t, C t ^ 2 - (x ^ 2 - 1) * D t ^ 2 = 1) ∧
    (∀ t s, C (t + s) = C t * C s + (x ^ 2 - 1) * (D t * D s)) ∧
    ∀ t s, D (t + s) = C t * D s + D t * C s := by
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨fun _ => 1, id, contDiff_const, contDiff_id, rfl, rfl, rfl, rfl, hasDerivAt_const _ _,
      ⟨1, one_ne_zero, hasDerivAt_id _⟩, fun t => by norm_num, fun t s => by norm_num,
      fun t s => by simp [add_comm]⟩
  set ℓ := Real.arcosh x
  have hℓ : 0 < ℓ := Real.arcosh_pos hx
  have hc : Real.cosh ℓ = x := Real.cosh_arcosh hx.le
  have hs : 0 < Real.sinh ℓ := Real.sinh_pos_iff.2 hℓ
  have hsq : x ^ 2 - 1 = Real.sinh ℓ ^ 2 := by rw [← hc, Real.cosh_sq]; ring
  have h1 : HasDerivAt (fun t : ℝ => ℓ * t) ℓ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ℓ
  refine ⟨fun t => Real.cosh (ℓ * t), fun t => Real.sinh (ℓ * t) / Real.sinh ℓ, by fun_prop,
    by fun_prop, by simp, by simp, by simpa using hc, by simp [hs.ne'], ?_,
    ⟨ℓ / Real.sinh ℓ, (div_pos hℓ hs).ne', ?_⟩, fun t => ?_, fun t s => ?_, fun t s => ?_⟩
  · simpa using h1.cosh
  · simpa using h1.sinh.div_const (Real.sinh ℓ)
  · show Real.cosh (ℓ * t) ^ 2 - _ * (Real.sinh (ℓ * t) / Real.sinh ℓ) ^ 2 = 1
    rw [hsq, Real.cosh_sq]
    field_simp
    ring
  · show Real.cosh (ℓ * (t + s)) = Real.cosh (ℓ * t) * Real.cosh (ℓ * s) +
      _ * (Real.sinh (ℓ * t) / Real.sinh ℓ * (Real.sinh (ℓ * s) / Real.sinh ℓ))
    rw [hsq, mul_add, Real.cosh_add]
    field_simp
  · show Real.sinh (ℓ * (t + s)) / Real.sinh ℓ = Real.cosh (ℓ * t) *
      (Real.sinh (ℓ * s) / Real.sinh ℓ) + Real.sinh (ℓ * t) / Real.sinh ℓ * Real.cosh (ℓ * s)
    rw [mul_add, Real.sinh_add]
    ring

/-- A matrix of trace at least `2` lies on a one-parameter group of matrices. -/
theorem exists_flow {B : SL(2, ℝ)} (hB : 2 ≤ B 0 0 + B 1 1) : ∃ (g : ℝ → SL(2, ℝ)) (d : ℝ),
    g 0 = 1 ∧ g 1 = B ∧ (∀ t s, g (t + s) = g t * g s) ∧ (∀ i j, ContDiff ℝ ∞ fun t => g t i j) ∧
    d ≠ 0 ∧ HasDerivAt (fun t => g t 0 0) (d * ((B 0 0 - B 1 1) / 2)) 0 ∧
    HasDerivAt (fun t => g t 0 1) (d * B 0 1) 0 ∧ HasDerivAt (fun t => g t 1 0) (d * B 1 0) 0 ∧
    HasDerivAt (fun t => g t 1 1) (-(d * ((B 0 0 - B 1 1) / 2))) 0 := by
  obtain ⟨C, D, hC, hD, hC0, hD0, hC1, hD1, hC', ⟨d, hd, hD'⟩, hdet, haddC, haddD⟩ :=
    exists_coefficients (x := (B 0 0 + B 1 1) / 2) (by linarith)
  set a := (B 0 0 - B 1 1) / 2 with ha
  have hB' : ((B 0 0 + B 1 1) / 2) ^ 2 - 1 = a ^ 2 + B 0 1 * B 1 0 := by
    rw [ha]
    linear_combination Teichmuller.sl2_det B
  rw [hB'] at hdet haddC
  let g (t : ℝ) : SL(2, ℝ) := ⟨!![C t + D t * a, D t * B 0 1; D t * B 1 0, C t - D t * a], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet t⟩
  refine ⟨g, d, ?_, ?_, fun t s => ?_, fun i j => ?_, hd, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [g, hC0, hD0]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [g, hC1, hD1, ha] <;> ring
  · ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_two, haddC, haddD] <;> ring
  · fin_cases i <;> fin_cases j <;> simp [g] <;> fun_prop
  · simpa [g] using hC'.fun_add (hD'.mul_const a)
  · simpa [g] using hD'.mul_const (B 0 1)
  · simpa [g] using hD'.mul_const (B 1 0)
  · simpa [g] using hC'.fun_sub (hD'.mul_const a)

/-- The velocity of a curve of the upper half-plane. -/
theorem hasMFDerivAt_curve {κ : ℝ → ℍ} {t : ℝ} {v : ℂ}
    (h : HasDerivAt (fun s => (κ s : ℂ)) v t) (hκ : Continuous κ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) κ t (ContinuousLinearMap.toSpanSingleton ℝ v) :=
  ⟨hκ.continuousAt, h.hasFDerivAt.hasFDerivWithinAt⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {p : ℍ → S}

/-- A smooth immersed curve of the upper half-plane that a covering transformation moves along
itself projects to a smooth immersed closed curve of the surface. -/
theorem exists_closedCurve (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {κ : ℝ → ℍ}
    (hsm : ContDiff ℝ ∞ fun t => (κ t : ℂ)) (hκ : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0)
    (hper : ∀ t, p (κ (t + 1)) = p (κ t)) : ∃ γ : C(Circle, S),
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
    ∀ t, γ (Circle.exp (2 * Real.pi * t)) = p (κ t) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set r : ℝ := (2 * Real.pi)⁻¹ with hr
  have hκc := Teichmuller.continuous_of_coe κ hsm.continuous
  let c (t : ℝ) : S := p (κ (r * t))
  have hc : Function.Periodic c (2 * Real.pi) := fun t => by
    show p (κ (r * (t + 2 * Real.pi))) = _
    rw [mul_add, hr, inv_mul_cancel₀ hpi, hper]
  have hκs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ κ :=
    ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_coe hsm.contMDiff
  have hcs : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
    hp.contMDiff.comp (hκs.comp (contDiff_const.mul contDiff_id).contMDiff)
  have hce : (fun t : ℝ => circleDescent c (Circle.exp t)) = c := funext (circleDescent_exp hc)
  refine ⟨⟨circleDescent c, (contMDiff_circleDescent hcs hc).continuous⟩, ?_, fun t h => ?_,
    fun t => ?_⟩
  · show ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => circleDescent c (Circle.exp t)
    rwa [hce]
  · change mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => circleDescent c (Circle.exp t)) t = 0 at h
    rw [hce] at h
    have h1 : HasDerivAt (fun s : ℝ => r * s) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have h2 : HasDerivAt (fun s : ℝ => (κ (r * s) : ℂ))
        (r • deriv (fun s => (κ s : ℂ)) (r * t)) t :=
      HasDerivAt.scomp t ((hsm.differentiable (by simp)) (r * t)).hasDerivAt h1
    have h3 := (hp.contMDiff.mdifferentiable (by simp) (κ (r * t))).hasMFDerivAt.comp t
      (hasMFDerivAt_curve h2 (by fun_prop))
    have h4 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (h3.mfderiv.symm.trans h)
    have h5 : (1 : ℝ) • r • deriv (fun s => (κ s : ℂ)) (r * t) = 0 :=
      ((hp (κ (r * t))).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h4
    rw [one_smul] at h5
    exact smul_ne_zero (inv_ne_zero hpi) (hκ _) h5
  · show circleDescent c _ = _
    rw [circleDescent_exp hc]
    show p (κ (r * (2 * Real.pi * t))) = _
    rw [hr, inv_mul_cancel_left₀ hpi]

/-- A covering transformation of a hyperbolic surface that is not trivial and has a matrix of
positive trace: this matrix is the lift of the holonomy along a closed curve. -/
theorem exists_isHolonomyLift {Γ : Subgroup SL(2, ℝ)} (hΓ : Teichmuller.IsUniformization Γ p)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {B : SL(2, ℝ)} (hB : ∀ z, p (B • z) = p z)
    (hfree : ∀ z : ℍ, B • z ≠ z) (hτ : 0 < B 0 0 + B 1 1) : ∃ γ : C(Circle, S),
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
    Teichmuller.IsHolonomyLift p id (fun t => γ (Circle.exp (2 * Real.pi * t))) B := by
  have h2 : 2 ≤ B 0 0 + B 1 1 := by
    by_contra h
    obtain ⟨z, hz⟩ := Teichmuller.exists_fix_of_trace_sq_lt B (by nlinarith)
    exact hfree z hz
  obtain ⟨g, d, hg0, hg1, hadd, hg, hd, h00, h01, h10, h11⟩ := exists_flow h2
  have hgc : Continuous g := Teichmuller.continuous_sl2 g fun i j => (hg i j).continuous
  have hv := Teichmuller.hasDerivAt_sl2_path_zero g hg0 _ _ _ _ h00 h01 h10 h11 UpperHalfPlane.I
  have hsm := Teichmuller.contDiff_sl2_smul g hg UpperHalfPlane.I
  have hκ := Teichmuller.deriv_flow_ne_zero g hg0 hadd UpperHalfPlane.I _ hv fun h => by
    refine hfree UpperHalfPlane.I (UpperHalfPlane.ext ?_)
    show ((B • UpperHalfPlane.I : ℍ) : ℂ) = _
    rw [Teichmuller.sl2_smul_coe, div_eq_iff (Teichmuller.sl2_denom_ne_zero B _)]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    refine mul_left_cancel₀ hd' ?_
    push_cast at h ⊢
    linear_combination h
  have hstep (t : ℝ) : g (t + 1) • UpperHalfPlane.I = B • g t • UpperHalfPlane.I := by
    rw [add_comm, hadd, hg1, mul_smul]
  obtain ⟨γ, h1, h2, hγ⟩ := exists_closedCurve hp hsm hκ fun t => by rw [hstep, hB]
  refine ⟨γ, h1, h2, (Teichmuller.HolonomyLiftSanity.isHolonomyLift_iff_of_isUniformization Γ p hΓ
    _ B).2 ⟨fun t => ?_, fun t => g t • UpperHalfPlane.I,
      Teichmuller.continuous_of_coe _ hsm.continuous, fun t => (hγ t).symm, hsm.of_le (by simp), hκ,
      ?_⟩⟩
  · exact (hγ (t + 1)).trans ((congrArg p (hstep t)).trans ((hB _).trans (hγ t).symm))
  · have h := Teichmuller.HolonomyLiftSanity.isTangentLift_flow g hgc hg0 hadd UpperHalfPlane.I
    rwa [hg1] at h

end Published5.SpinLiftModel

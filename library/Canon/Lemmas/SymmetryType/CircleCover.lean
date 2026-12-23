/-
Lorentzian real forms of the coverings of the group of rotations of the plane.
-/
import Canon.Lemmas.Checks.SymmetryType.TimeReversal
import Canon.Lemmas.SymmetryType.CircleRotation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lorentzian real forms of the coverings of `SO(2)`

The circle with the rotation by `z ^ m` is the `m`-fold covering of `SO(2)`.  For `m = 2` this is the
covering by `Spin(2)`, and it has a Lorentzian real form.  For `m ≥ 3` there is none.  The Lie
algebra of the complex group `ℂˣ` has the real form of the boosts, but no complex conjugation of
`ℂˣ` that fixes the boosts fixes the roots of unity of the kernel.

## Main results

* `SymmetryType.isEmpty_lorentzianRealForm_circleCover`: for `m ≥ 3` it has no Lorentzian real form.
* `SymmetryType.exists_symmetryType_circleCover_two`: the twofold covering is a symmetry type.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SymmetryType

/-! ### One-parameter groups -/

section OneParameter

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A continuous one-parameter group in a complete normed algebra is differentiable: `f' = f X`. -/
theorem exists_forall_hasDerivAt {f : ℝ → A} (hf : Continuous f) (h0 : f 0 = 1)
    (hadd : ∀ s t, f (s + t) = f s * f t) : ∃ X : A, ∀ t, HasDerivAt f (f t * X) t := by
  let F : ℝ → A := fun a => ∫ s in (0 : ℝ)..a, f s
  have hF : ∀ a, HasDerivAt F (f a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  obtain ⟨a, ha⟩ : ∃ a, IsUnit (F a) := by
    have h1 := (hF 0).tendsto_slope_zero
    rw [h0] at h1
    obtain ⟨t, ht, hne⟩ :=
      ((h1.eventually (Units.isOpen.mem_nhds (isUnit_one (M := A)))).and self_mem_nhdsWithin).exists
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have hne' : t ≠ 0 := hne
    have ht' : IsUnit (t⁻¹ • F t) := by rwa [zero_add, hF0, sub_zero] at ht
    have h := ht'.smul (Units.mk0 t hne')
    have e : Units.mk0 t hne' • t⁻¹ • F t = F t := smul_inv_smul₀ hne' _
    exact ⟨t, e ▸ h⟩
  obtain ⟨u, hu⟩ := ha
  have hmul : ∀ t, f t * F a = F (t + a) - F t := fun t => by
    have e1 : f t * F a = ∫ s in (0 : ℝ)..a, f (t + s) := by
      simp only [hadd]
      exact ((ContinuousLinearMap.mul ℝ A (f t)).intervalIntegral_comp_comm
        (hf.intervalIntegrable _ _)).symm
    rw [e1, intervalIntegral.integral_comp_add_left f t, add_zero]
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  refine ⟨(f a - 1) * ↑u⁻¹, fun t => ?_⟩
  have e : f = fun t => (F (t + a) - F t) * ↑u⁻¹ := by
    funext t
    rw [← hmul, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have h1 : HasDerivAt (fun t => (F (t + a) - F t) * (↑u⁻¹ : A)) ((f (t + a) - f t) * ↑u⁻¹) t :=
    (((hF (t + a)).comp_add_const t a).sub (hF t)).mul_const _
  rw [← e] at h1
  convert h1 using 1
  rw [hadd, ← mul_assoc, mul_sub, mul_one]

end OneParameter

/-- A continuous one-parameter group of complex matrices is an exponential. -/
theorem exists_forall_eq_exp_smul {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f)
    (h0 : f 0 = 1) (hadd : ∀ s t, f (s + t) = f s * f t) :
    ∃ X : Matrix (Fin N) (Fin N) ℂ, ∀ t, f t = NormedSpace.exp (t • X) := by
  obtain ⟨X, hX⟩ := exists_forall_hasDerivAt hf h0 hadd
  refine ⟨X, fun t => ?_⟩
  have hg : ∀ t, HasDerivAt (fun t => f t * NormedSpace.exp (t • -X)) 0 t := fun t => by
    have h := (hX t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t)
    rwa [mul_assoc, ← mul_add, neg_mul, add_neg_cancel, mul_zero] at h
  have hc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv)
    t 0
  simp only [zero_smul, NormedSpace.exp_zero, h0, mul_one] at hc
  have hi : NormedSpace.exp (t • -X) * NormedSpace.exp (t • X) = 1 := by
    rw [smul_neg]
    exact LorentzMatrix.exp_neg_mul_exp (t • X)
  rw [← mul_one (f t), ← hi, ← mul_assoc, hc, one_mul]

/-- Two matrices commute if the exponentials of the real multiples of the first commute with the
second. -/
theorem commute_of_forall_exp_smul {N : ℕ} {X B : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ t : ℝ, Commute (NormedSpace.exp (t • X)) B) : Commute X B := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const B
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).const_mul B
  rw [funext fun t => (h t : NormedSpace.exp (t • X) * B = B * NormedSpace.exp (t • X))] at h1
  have h3 := h1.unique h2
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h3

/-! ### Complex conjugations of groups of matrices -/

/-- A complex conjugation that fixes the matrices `exp (t Y)` for real `t` maps `exp (z Y)` to
`exp (z̄ Y)`. -/
theorem IsConjugation.coe_apply_eq {N : ℕ} {G : Subgroup (GL (Fin N) ℂ)} {σ : G →* G}
    (hσ : IsConjugation σ) {Y : Matrix (Fin N) (Fin N) ℂ} {e : ℂ → G}
    (he : ∀ z, ((e z : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (z • Y))
    (hfix : ∀ t : ℝ, σ (e t) = e t) (z : ℂ) : σ (e z) = e (starRingEnd ℂ z) := by
  obtain ⟨-, U, F, hU, hF, hUF⟩ := hσ
  replace hUF : ∀ g : G, ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) ∈ U ∧
    F ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      ((σ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ) := hUF
  have hexp : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • A) :=
    fun A z => (hasDerivAt_exp_smul_const (𝕂 := ℂ) A z).differentiableAt
  have hconj : ∀ z : ℂ, (NormedSpace.exp (z • Y)).map (starRingEnd ℂ) =
      NormedSpace.exp (starRingEnd ℂ z • Y.map (starRingEnd ℂ)) := fun z => by
    rw [LorentzMatrix.exp_map_conj]
    congr 1
    ext i j
    simp
  have h1 : Differentiable ℂ fun z : ℂ => F (NormedSpace.exp (z • Y)) := fun w =>
    ((hF _ (he w ▸ (hUF (e w)).1)).differentiableAt (hU.mem_nhds (he w ▸ (hUF (e w)).1))).comp w
      (hexp Y w)
  have heq : (fun z : ℂ => F (NormedSpace.exp (z • Y))) =
      fun z : ℂ => NormedSpace.exp (z • Y.map (starRingEnd ℂ)) := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun w _ => h1.analyticAt w)
      (fun w _ => (hexp _).analyticAt w) ?_
    have h0 := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨h0, by
        filter_upwards [self_mem_nhdsWithin] with t ht using by simpa using ht⟩
    refine ht.frequently (Filter.Eventually.of_forall fun t => ?_).frequently
    rw [← he, (hUF (e t)).2, hfix, he, hconj, Complex.conj_ofReal]
  have h2 := congrFun heq z
  simp only [← he] at h2
  rw [(hUF (e z)).2] at h2
  refine Subtype.ext (Units.ext (Matrix.map_injective (starRingEnd ℂ).injective (h2.trans ?_)))
  dsimp only
  rw [he, hconj, Complex.conj_conj]

/-! ### Homomorphisms from the circle -/

/-- In the complex group of a Lorentzian real form of a homomorphism from the circle, the product of
the element of `exp (i t)` and its complex conjugate is the square of the element at `t` of a
one-parameter group in the Lorentz group. -/
theorem LorentzianRealForm.exists_incl_mul_apply_eq {n : ℕ}
    {ρ : Circle →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ)
    {σ : MonoidHom D.complexGroup.toSubgroup D.complexGroup.toSubgroup}
    (hσ : IsConjugation σ) (hfix : ∀ g ∈ D.lorentzGroup, σ g = g) :
    ∃ c : Multiplicative ℝ →* D.lorentzGroup, ∀ t : ℝ,
      D.incl (Circle.exp t) * σ (D.incl (Circle.exp t)) = c (.ofAdd t) * c (.ofAdd t) := by
  let mat : D.complexGroup.toSubgroup → Matrix (Fin D.N) (Fin D.N) ℂ :=
    fun g => (g : GL (Fin D.N) ℂ)
  have hmat : ∀ {a b}, mat a = mat b → a = b := fun h => Subtype.ext (Units.ext h)
  have hmul : ∀ a b, mat (a * b) = mat a * mat b := fun _ _ => rfl
  obtain ⟨X, hX⟩ := exists_forall_eq_exp_smul (f := fun t : ℝ => mat (D.incl (Circle.exp t)))
    (Units.continuous_val.comp (continuous_subtype_val.comp
      (D.isEmbedding_incl.continuous.comp Circle.exp.continuous)))
    (by simp only [Circle.exp_zero, map_one]; rfl)
    (fun s t => by simp only [Circle.exp_add, map_mul, hmul])
  have hXr : ∀ A ∈ matrixLieAlgebra (D.incl.range.map D.complexGroup.toSubgroup.subtype),
      ∀ B ∈ matrixLieAlgebra (D.incl.range.map D.complexGroup.toSubgroup.subtype), Commute A B := by
    intro A hA B hB
    rw [mem_matrixLieAlgebra_map_subtype_iff] at hA hB
    refine commute_of_forall_exp_smul fun t => (commute_of_forall_exp_smul fun s => ?_).symm
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hA t
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hB s
    rw [← ha, ← hb]
    exact congrArg mat (by rw [← map_mul, mul_comm, map_mul] : D.incl b * D.incl a = _)
  have hcomm : ∀ A ∈ matrixLieAlgebra D.complexGroup.toSubgroup,
      ∀ B ∈ matrixLieAlgebra D.complexGroup.toSubgroup, Commute A B := by
    intro A hA B hB
    obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := (D.isRealForm_range_incl.2.2 A).1 hA
    obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := (D.isRealForm_range_incl.2.2 B).1 hB
    exact ((hXr _ hA₁ _ hB₁).add_right ((hXr _ hA₁ _ hB₂).smul_right _)).add_left
      (((hXr _ hA₂ _ hB₁).smul_left _).add_right (((hXr _ hA₂ _ hB₂).smul_left _).smul_right _))
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hXY⟩ := (D.isRealForm_lorentzGroup.2.2 X).1
    ((mem_matrixLieAlgebra_iff _ _).2 fun t => ⟨_, (D.incl (Circle.exp t)).2, hX t⟩)
  have h₁₂ : Commute Y₁ Y₂ := hcomm _ (matrixLieAlgebra_map_subtype_subset _ hY₁) _
    (matrixLieAlgebra_map_subtype_subset _ hY₂)
  have hY₂C := D.smul_I_mem_matrixLieAlgebra _ (matrixLieAlgebra_map_subtype_subset _ hY₂)
  rw [mem_matrixLieAlgebra_map_subtype_iff] at hY₁ hY₂
  rw [mem_matrixLieAlgebra_iff] at hY₂C
  have hez : ∀ z : ℂ, ∃ g, mat g = NormedSpace.exp (z • Y₂) := fun z => by
    obtain ⟨g, -, hg⟩ := hY₂ z.re
    obtain ⟨g', hg', h⟩ := hY₂C z.im
    refine ⟨g * ⟨g', hg'⟩, ?_⟩
    have e : z • Y₂ = z.re • Y₂ + z.im • Complex.I • Y₂ := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul]
      rfl
    have h₂ : Commute (z.re • Y₂) (z.im • Complex.I • Y₂) :=
      (((Commute.refl Y₂).smul_right _).smul_right _).smul_left _
    rw [e, Matrix.exp_add_of_commute _ _ h₂, ← hg, ← h]
    rfl
  choose c hcL hc using hY₁
  choose e he using hez
  have hadd : ∀ s t, c (s + t) = c s * c t := fun s t => hmat <| by
    have h : Commute (s • Y₁) (t • Y₁) := ((Commute.refl Y₁).smul_left _).smul_right _
    rw [hmul, show mat (c s) = _ from hc s, show mat (c t) = _ from hc t,
      ← Matrix.exp_add_of_commute _ _ h, ← add_smul]
    exact hc (s + t)
  refine ⟨.mk' (fun t => ⟨c t.toAdd, hcL _⟩) fun s t => Subtype.ext (hadd _ _), fun t => ?_⟩
  change _ = c t * c t
  have hce : e (t * Complex.I) * c t = c t * e (t * Complex.I) := hmat <| by
    rw [hmul, hmul, he, show mat (c t) = _ from hc t]
    have h : Commute ((t * Complex.I) • Y₂) (t • Y₁) := (h₁₂.symm.smul_left _).smul_right _
    exact h.exp
  have hee : e (t * Complex.I) * e (starRingEnd ℂ (t * Complex.I)) = 1 := hmat <| by
    rw [hmul, he, he, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul]
    exact LorentzMatrix.exp_mul_exp_neg _
  have hincl : D.incl (Circle.exp t) = c t * e (t * Complex.I) := hmat <| by
    rw [hmul, he, show mat (c t) = _ from hc t, show mat (D.incl (Circle.exp t)) = _ from hX t, hXY,
      ← Matrix.exp_add_of_commute _ _ ((h₁₂.smul_left _).smul_right _), smul_add, mul_smul]
    rfl
  have hσe : ∀ s : ℝ, σ (e s) = e s := fun s => by
    obtain ⟨g, hg, hgs⟩ := hY₂ s
    have h : e s = g := hmat ((he s).trans hgs.symm)
    rw [h, hfix g hg]
  rw [hincl, map_mul, hσ.coe_apply_eq he hσe, hfix _ (hcL t), mul_assoc, ← mul_assoc _ (c t), hce,
    mul_assoc (c t) _ (e _), hee, mul_one]

/-! ### The coverings of `SO(2)` -/

/-- An orthochronous Lorentz matrix of size `2` and of finite order is an involution. -/
theorem mul_self_eq_one_of_pow_eq_one {Λ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : Λ ∈ orthochronousLorentz 2) {k : ℕ} (hk : k ≠ 0) (hpow : Λ ^ k = 1) : Λ * Λ = 1 := by
  have hp : 0 < Λ 0 0 := h.2 0 rfl
  have h00 := congrFun (congrFun h.1 0) 0
  have h01 := congrFun (congrFun h.1 0) 1
  have h11 := congrFun (congrFun h.1 1) 1
  simp [lorentzForm, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  have hdet : (Λ 0 0 * Λ 1 1 - Λ 0 1 * Λ 1 0 - 1) * (Λ 0 0 * Λ 1 1 - Λ 0 1 * Λ 1 0 + 1) = 0 := by
    linear_combination -h11 - (Λ 0 1 * Λ 0 1 - Λ 1 1 * Λ 1 1) * h00 +
      (Λ 0 0 * Λ 0 1 - Λ 1 0 * Λ 1 1) * h01
  rcases mul_eq_zero.1 hdet with hd | hd
  · -- a boost, with the eigenvector `(1, 1)`
    have e1 : Λ 1 1 = Λ 0 0 := by linear_combination (-Λ 1 1) * h00 + Λ 1 0 * h01 + Λ 0 0 * hd
    have e2 : Λ 0 1 = Λ 1 0 := by linear_combination (-Λ 0 1) * h00 + Λ 0 0 * h01 + Λ 1 0 * hd
    have hpos : 0 < Λ 0 0 + Λ 1 0 := by
      by_contra hn
      nlinarith
    have hv : ∀ n : ℕ, Λ ^ n *ᵥ ![1, 1] = (Λ 0 0 + Λ 1 0) ^ n • ![1, 1] := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have hs : Λ *ᵥ ![1, 1] = (Λ 0 0 + Λ 1 0) • ![1, 1] := by
          ext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1, e2, add_comm]
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hs, smul_smul, pow_succ]
    have h1 := congrFun (hv k) 0
    rw [hpow] at h1
    have h2 : Λ 0 0 + Λ 1 0 = 1 :=
      (pow_eq_one_iff_of_nonneg hpos.le hk).1 (by simpa using h1.symm)
    have a0 : Λ 0 0 = 1 := by nlinarith
    have a1 : Λ 1 0 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e2, a0, a1]
  · have e1 : Λ 1 1 = -Λ 0 0 := by linear_combination (-Λ 1 1) * h00 + Λ 1 0 * h01 + Λ 0 0 * hd
    have e2 : Λ 0 1 = -Λ 1 0 := by linear_combination (-Λ 0 1) * h00 + Λ 0 0 * h01 + Λ 1 0 * hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e2] <;>
      linarith

/-- **The coverings of `SO(2)` of degree at least three have no Lorentzian real form.** -/
theorem isEmpty_lorentzianRealForm_circleCover {m : ℕ} (hm : 3 ≤ m) :
    IsEmpty (LorentzianRealForm (circleCover m)) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨σ, hσ, hfix⟩ := D.exists_isConjugation
  obtain ⟨c, hc⟩ := D.exists_incl_mul_apply_eq hσ hfix
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hcn : ∀ (k : ℕ) (t : ℝ), c (.ofAdd (k * t)) = c (.ofAdd t) ^ k := fun k t => by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  -- a root of unity in the kernel
  let T : ℝ := 2 * Real.pi / m
  have hT : Circle.exp T ^ m = 1 := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hm0, Circle.exp_two_pi]
  have hω : D.incl (Circle.exp T) ∈ D.lorentzGroup :=
    ((D.ρC_eq_one_iff _).2 ⟨_, circleCover_eq_one_iff.2 hT, rfl⟩).1
  have hωω := hc T
  rw [hfix _ hω] at hωω
  -- the square `g` of an element of the Lorentz group has finite order, and `g ^ m = ω ^ 2`
  set a := c (.ofAdd (T / m)) with ha
  have hga : (a * a) ^ m = ⟨_, hω⟩ * ⟨_, hω⟩ := by
    rw [(Commute.refl a).mul_pow, ha, ← hcn, mul_div_cancel₀ _ hm0]
    exact Subtype.ext hωω.symm
  have hg1 : a ^ (2 * (m * m)) = 1 := by
    have h := hc (2 * Real.pi)
    rw [Circle.exp_two_pi, map_one, map_one, one_mul] at h
    rw [mul_comm 2, pow_mul, pow_mul, ha, ← hcn, ← hcn, mul_div_cancel₀ _ hm0,
      mul_div_cancel₀ _ hm0, pow_two]
    exact Subtype.ext h.symm
  obtain ⟨Λ, hΛ, hΛa⟩ := D.exists_ρC_eq_wickRotate a a.2
  have hΛpow : ∀ k : ℕ, ((D.ρC (a ^ k : D.lorentzGroup) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = wickRotate 2 (Λ ^ k) := fun k => by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, OneMemClass.coe_one, map_one, wickRotate_one]
      rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Subgroup.coe_mul, map_mul, wickRotate_mul, ← ih, ← hΛa]
      rfl
  have hΛ2 := mul_self_eq_one_of_pow_eq_one hΛ (by positivity : 2 * (m * m) ≠ 0)
    (wickRotate_injective 2 (by
      rw [← hΛpow, hg1, OneMemClass.coe_one, map_one, wickRotate_one]
      rfl))
  obtain ⟨k, hk, hka⟩ := (D.ρC_eq_one_iff ((a * a : D.lorentzGroup))).1 ⟨(a * a).2, by
    refine Subtype.ext (Units.ext ?_)
    rw [← pow_two, hΛpow, pow_two, hΛ2, wickRotate_one]
    rfl⟩
  have h1 : D.incl (Circle.exp T * Circle.exp T) = 1 := by
    have h := congrArg Subtype.val hga
    rw [SubmonoidClass.coe_pow, ← hka, ← map_pow, circleCover_eq_one_iff.1 hk, map_one] at h
    rw [map_mul]
    exact h.symm
  have h2 := D.isEmbedding_incl.injective (h1.trans (map_one _).symm)
  rw [← Circle.exp_add, Circle.exp_eq_one] at h2
  obtain ⟨n, hn⟩ := h2
  have h3 : (2 : ℝ) = n * m := by
    have h4 : 2 * Real.pi * 2 = 2 * Real.pi * (n * m) := by
      calc 2 * Real.pi * 2 = (T + T) * m := by simp only [T]; field_simp; ring
        _ = _ := by rw [hn]; ring
    exact mul_left_cancel₀ (by positivity) h4
  have h4 : (2 : ℤ) = n * m := by exact_mod_cast h3
  have h5 := Int.le_of_dvd two_pos ⟨n, h4.trans (mul_comm _ _)⟩
  omega

/-- The covering of `SO(2)` by `Spin(2)`, that is by the circle with `z ↦` the rotation by `z ^ 2`,
is a symmetry type. -/
theorem exists_symmetryType_circleCover_two :
    ∃ S : SymmetryType 2 Circle, S.ρ = circleCover 2 := by
  let P : orthogonalGroup (Fin 2) ℝ := ⟨lorentzForm 2, by
    rw [mem_orthogonalGroup_iff, lorentzForm, diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩
  have hPP : P * P = 1 := Subtype.ext (LorentzMatrix.form_mul_form (lorentzForm_eq 2))
  have hP : ∀ z, (circleRotation z⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
      lorentzForm 2 * circleRotation z * lorentzForm 2 := fun z => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleRotation, lorentzForm]
  refine Checks.LorentzianForm.IsTimeReversal.exists_symmetryType (φ := circleRotation) (P := P)
    ⟨fun z => ⟨z⁻¹, ?_, ?_⟩, fun z => hPP ▸ Commute.one_left _, fun z hz => ?_⟩
    continuous_circleRotation circleRotation_injective
    (continuous_circleRotation.comp (continuous_pow 2)) fun A hA => ?_
  · rw [inv_eq_of_mul_eq_one_right hPP]
    exact Subtype.ext (hP z)
  · have h := hP (z ^ 2)
    rw [← inv_pow] at h
    exact h
  · have h : z⁻¹ = z := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two]
      exact circleCover_eq_one_iff.1 hz
    have h1 := hP z
    rw [h] at h1
    refine Subtype.ext ?_
    change lorentzForm 2 * (circleRotation z).1 = (circleRotation z).1 * lorentzForm 2
    conv_rhs => rw [h1, Matrix.mul_assoc, LorentzMatrix.form_mul_form (lorentzForm_eq 2),
      Matrix.mul_one]
  · obtain ⟨w, hw⟩ := exists_circleRotation_eq hA
    refine ⟨Circle.exp (Complex.arg w / 2), ?_⟩
    have h : Circle.exp (Complex.arg w / 2) ^ 2 = w := by
      rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]
    rw [← hw]
    exact congrArg (fun z => (circleRotation z).1) h

end SymmetryType

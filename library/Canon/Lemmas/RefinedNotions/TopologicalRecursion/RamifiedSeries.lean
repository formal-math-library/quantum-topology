/-
The series of the non-perturbative root in the forms that belong to `v du`.
-/
import Canon.FurtherTheory.RamifiedRoot
import Canon.Lemmas.FurtherTheory.FinitePart.Basic
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.KernelSeries

/-!
# The series `J^np` with the forms of `v du`

From a base point that is a ramification point the integrals of the forms are taken as their finite
parts.  Like the series of the kernels, that of the root `J^np` is then made of the forms
`(-1)^n S.form h n`, in powers of `ħ` itself.

## Main results

* `RefinedNotions.TopologicalRecursion.evalNegHom_finitePartSeries`: the exponential of the finite
  parts.
* `RefinedNotions.TopologicalRecursion.sq_eq_of_isRamifiedRoot`: the square of the series `J^np`.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter Set PowerSeries _root_.TopologicalRecursion FurtherTheory
open scoped Topology Manifold ContDiff Real

/-- A constant factor of the integrand is one of the finite part. -/
theorem hasFinitePart_smul {z f : ℝ → ℂ} {a : ℂ} (c : ℂ) (h : HasFinitePart z f a) :
    HasFinitePart z (fun t => c * f t) (c * a) := by
  obtain ⟨hz, hf, P, hP, hlim⟩ := h
  refine ⟨hz, fun s hs => (hf s hs).const_mul c, Polynomial.C c * P, by simp [hP], ?_⟩
  refine (hlim.const_mul c).congr fun s => ?_
  rw [intervalIntegral.integral_const_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_sub]

/-- The same for the finite part itself, also where there is none. -/
theorem finitePart_smul {c : ℂ} (hc : c ≠ 0) (z f : ℝ → ℂ) :
    finitePart z (fun t => c * f t) = c * finitePart z f := by
  by_cases h : ∃ a, HasFinitePart z f a
  · obtain ⟨a, ha⟩ := h
    rw [ha.finitePart_eq, (hasFinitePart_smul c ha).finitePart_eq]
  · have h' : ¬∃ a, HasFinitePart z (fun t => c * f t) a := fun ⟨a, ha⟩ =>
      h ⟨_, by simpa [hc] using hasFinitePart_smul c⁻¹ ha⟩
    rw [finitePart, finitePart, dif_neg h, dif_neg h', mul_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The finite part of the integral of a multiple of a form in `n` points. -/
theorem iteratedFinitePart_smul {c : ℂ} (hc : c ≠ 0) (z : ℝ → ℂ) :
    ∀ (n : ℕ) (γ : Fin n → ℝ → X) (f : (Fin n → X) → ℂ),
      iteratedFinitePart z n γ (c • f) = c * iteratedFinitePart z n γ f
  | 0, _, _ => rfl
  | n + 1, γ, f => by
    have h (p : X) : iteratedFinitePart z n (Fin.tail γ) (fun q => (c • f) (Fin.cons p q)) =
        c * iteratedFinitePart z n (Fin.tail γ) fun q => f (Fin.cons p q) :=
      iteratedFinitePart_smul hc z n (Fin.tail γ) fun q => f (Fin.cons p q)
    simp only [iteratedFinitePart, h]
    exact (congrArg (finitePart z) (funext fun t => mul_assoc _ _ _)).trans (finitePart_smul hc z _)

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ}
  {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The exponential of the finite parts of the integrals of `S.form`, taken at `-ħ`, is the one for
the forms `(-1)^n S.form h n`. -/
theorem evalNegHom_finitePartSeries (z : ℝ → ℂ) {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (γ : ι → ℝ → X) :
    evalNegHom (finitePartSeries S z w γ) = (exp ℂ).subst (PowerSeries.mk fun χ =>
      if χ = 0 then 0 else ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
        ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
          iteratedFinitePart z (χ + 2 - 2 * h) (γ ∘ e)
            ((-1 : ℂ) ^ (χ + 2 - 2 * h) • S.form h (χ + 2 - 2 * h))) := by
  unfold finitePartSeries
  rw [evalNegHom_exp_subst (by simp)]
  congr 1
  ext χ
  rw [AdditionalLemmas.TopologicalRecursion.coeff_evalNegHom, coeff_mk, coeff_mk]
  split_ifs with hχ
  · exact mul_zero _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [iteratedFinitePart_smul (pow_ne_zero _ (by simp)), mul_left_comm]
  refine congrArg _ ?_
  obtain hn | hn := Nat.eq_zero_or_pos (χ + 2 - 2 * h)
  · have h0 : iteratedFinitePart z (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h)) = 0 := by
      revert e
      rw [hn]
      intro e
      simp [iteratedFinitePart, EynardOrantin.SpectralCurve.form]
    rw [h0, mul_zero, mul_zero]
  · have h1 : χ + 2 - 2 * h + 2 * h = χ + 2 := by omega
    have h2 : (-1 : ℂ) ^ χ = (-1) ^ (χ + 2 - 2 * h) := by
      have h3 := congrArg (fun m => (-1 : ℂ) ^ m) h1
      simpa [pow_add, pow_mul] using h3.symm
    rw [h2]

/-- **The series `J^np`** from a ramification point.  Its square is the formula of Borot and Eynard
for the kernel, with the forms `(-1)^n S.form h n` and with the finite parts of the integrals from
the base point and its image. -/
theorem sq_eq_of_isRamifiedRoot {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X}
    {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ} {μ ν : Fin g → ℂ}
    {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ} {T : ℂ⟦X⟧}
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) (h0 : γ 0 ∈ S.ramification) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
    let form (k n : ℕ) : (Fin n → X) → ℂ := (-1 : ℂ) ^ n • S.form k n
    let series (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {ι : Type} [Fintype ι]
        (w : ι → ℂ) (γ : ι → ℝ → X) : ℂ⟦X⟧ :=
      (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
        ∑ k ∈ Finset.range (χ + 2), ((χ + 2 - 2 * k).factorial : ℂ)⁻¹ *
          ∑ e : Fin (χ + 2 - 2 * k) → ι, (∏ i, w (e i)) *
            I (χ + 2 - 2 * k) (γ ∘ e) (form k (χ + 2 - 2 * k)))
    let mean (z : Fin g → ℂ) (F : (Fin g → ℂ) → ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.mk fun χ =>
      (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p * coeff χ (F fun i => p i + μ i)) /
        RiemannSurface.thetaWithCharacteristic τ μ ν z
    T ^ 2 = mean (ζ + a) (fun p => series (iteratedFinitePart z) (Sum.elim (fun _ => 1) p)
      (Sum.elim ![γ, σ ∘ γ] B)) * (mean ζ fun p => series iteratedIntegral p B)⁻¹ := by
  intro action ζ a form series mean
  obtain ⟨_, _, K, -, -, -, -, -, hK, -, hT, -⟩ := h
  have h1 : T ^ 2 = K.2 := congrArg Prod.snd hT
  rw [h1, (hK h0).2, IsRamifiedRoot.thetaQuotient]
  simp only [thetaMean_eq, evalNegHom_chainSeries, evalNegHom_finitePartSeries]
  rfl

end RefinedNotions.TopologicalRecursion

end

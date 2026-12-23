/-
The kernels of Borot and Eynard as quotients of partition functions.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.KernelRoot

/-!
# The kernels as quotients of partition functions

Borot and Eynard define the kernel `ψ^[n|n]` as the quotient of the non-perturbative partition
functions of two spectral curves: the one on which `ħ ∑ dS` is added to `v du`, and the given one.
They compute it from special geometry, that is, from the derivatives of the free energies `F_h` and
of the forms `ω^h_n` in such families of curves.  This is done here.

## Main definitions

* `RefinedNotions.TopologicalRecursion.HasFormDerivatives`: special geometry for integrated forms.
* `RefinedNotions.TopologicalRecursion.partitionSeries`: the series of the partition function.

## Main result

* `RefinedNotions.TopologicalRecursion.nonperturbativeKernel_snd_eq_quotient`: the kernel is the
  quotient of two partition functions.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter Set PowerSeries _root_.TopologicalRecursion
open scoped Topology Manifold

section Derivatives

variable {ι : Type*} [Fintype ι]

/-- The functions `W h n y e` depend on the parameters `y` as the forms `ω^h_n` do by the special
geometry of Eynard and Orantin, which Borot and Eynard state on p.22 of their article: the
derivative in the parameter with the number `j` is `W h (n + 1) y (j, e)`.  Here `W h n y e` stands
for the integral of `ω^h_n` over the paths with the numbers `e` on the curve with the parameters
`y`, and `W h 0 y` for its free energy `F_h`.  Where that integral diverges, as it can for `h = 0`
and `n ≤ 2` on paths up to a pole of a form `dS`, `W` is any function with these derivatives: the
results below ask it to be the integral for `2 h + n > 2` only. -/
def HasFormDerivatives (W : (h n : ℕ) → (ι → ℂ) → (Fin n → ι) → ℂ) : Prop :=
  ∀ h n (e : Fin n → ι), ∀ᶠ y in 𝓝 0, HasFDerivAt (fun y => W h n y e)
    (∑ j, W h (n + 1) y (Fin.cons j e) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j) y

/-- The derivatives of the free energies along a line. -/
theorem HasFormDerivatives.iteratedDeriv_eq {W : (h n : ℕ) → (ι → ℂ) → (Fin n → ι) → ℂ}
    (hW : HasFormDerivatives W) (h n : ℕ) (w : ι → ℂ) :
    iteratedDeriv n (fun t : ℂ => W h 0 (t • w) Fin.elim0) =ᶠ[𝓝 0]
      fun t => ∑ e : Fin n → ι, (∏ i, w (e i)) * W h n (t • w) e := by
  induction n with
  | zero =>
    refine .of_forall fun t => ?_
    simp only [iteratedDeriv_zero, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    have h1 : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℂ w)
    filter_upwards [h1.eventually (eventually_all.2 fun e => hW h n e)] with t ht
    have h2 : HasDerivAt (fun t : ℂ => t • w) w t := by
      simpa using (hasDerivAt_id t).smul_const w
    have h3 : HasDerivAt (fun t => ∑ e : Fin n → ι, (∏ i, w (e i)) * W h n (t • w) e)
        (∑ e : Fin n → ι, (∏ i, w (e i)) * ∑ j, W h (n + 1) (t • w) (Fin.cons j e) * w j) t :=
      HasDerivAt.fun_sum fun e _ =>
        (((ht e).comp_hasDerivAt t h2).congr_deriv (by simp)).const_mul _
    rw [h3.deriv, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Fin.consEquiv fun _ => ι) (j, e) = Fin.cons j e from rfl, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- The exponential of `∑ ħ^(2h-2) F_h` for the curve with the parameters `ħ w`, as a series in `ħ`.
The terms whose order is not positive are left out, as they belong to the leading factor of the
partition function, and so are the free energies at the parameters `0`, which cancel in the quotient
of two partition functions. -/
def energySeries (F : ℕ → (ι → ℂ) → ℂ) (w : ι → ℂ) : ℂ⟦X⟧ :=
  (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ Finset.range (χ + 2) with 2 * h < χ + 2, ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
      iteratedDeriv (χ + 2 - 2 * h) (fun t : ℂ => F h (t • w)) 0)

/-- Paths with the weight `0` do not count. -/
theorem formSeries_sumElim_zero {X κ : Type*} [Fintype κ] (form : (h n : ℕ) → (Fin n → X) → ℂ)
    (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) (w : ι → ℂ) (γ : κ → ℝ → X)
    (B : ι → ℝ → X) : formSeries form I (Sum.elim 0 w) (Sum.elim γ B) = formSeries form I w B := by
  have h1 (n : ℕ) (f : (Fin n → X) → ℂ) :
      ∑ e : Fin n → κ ⊕ ι, (∏ i, (Sum.elim 0 w : κ ⊕ ι → ℂ) (e i)) * I n (Sum.elim γ B ∘ e) f =
        ∑ e : Fin n → ι, (∏ i, w (e i)) * I n (B ∘ e) f := by
    refine (Fintype.sum_of_injective (fun e : Fin n → ι => Sum.inr ∘ e)
      (Sum.inr_injective.comp_left) _ _ (fun e he => ?_) fun e => rfl).symm
    obtain ⟨i, k, hi⟩ : ∃ i k, e i = Sum.inl k := by
      by_contra! h
      choose f hf using fun i => (Sum.exists.1 ⟨e i, rfl⟩).resolve_left fun ⟨k, hk⟩ => h i k hk
      exact he ⟨f, funext fun i => (hf i).symm⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl), zero_mul]
  simp only [formSeries, h1]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- By special geometry this is the exponential of the integrals of the forms. -/
theorem energySeries_eq_formSeries {W : (h n : ℕ) → (ι → ℂ) → (Fin n → ι) → ℂ}
    (hW : HasFormDerivatives W) {form : (h n : ℕ) → (Fin n → X) → ℂ} {γ : ι → ℝ → X}
    (h0 : ∀ h n e, 0 < n → 2 < 2 * h + n → W h n 0 e = iteratedIntegral n (γ ∘ e) (form h n))
    (w : ι → ℂ) : energySeries (fun h y => W h 0 y Fin.elim0) w =
      formSeries form iteratedIntegral w γ := by
  rw [energySeries, formSeries]
  congr 2
  funext χ
  refine if_ctx_congr Iff.rfl (fun _ => rfl) fun hχ => ?_
  refine Finset.sum_congr rfl fun h hh => congrArg _ ?_
  have h1 := (Finset.mem_filter.1 hh).2
  rw [(hW.iteratedDeriv_eq h _ w).self_of_nhds]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  rw [zero_smul, h0 _ _ _ (by omega) (by omega)]

end Derivatives

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g N : ℕ} {A B : Fin g → ℝ → X}

/-- The series of the non-perturbative partition function of the curve on which `v du` is changed by
`ħ ∑ w_k dS_k` (Borot and Eynard, pp.26 and 28).  The parameters of the free energies `F h` are the
factors of the forms `dS_k` and the changes of the filling fractions.  The article has the
derivatives of the free energies in the filling fractions as an operator on the theta function.  On
its term at `p` the gradient `∇ / 2πi` is the vector `p + μ`, and the Taylor series gives the free
energies at the filling fractions that are shifted by `ħ (p + μ)`, so that the sum is over these
shifts. -/
def partitionSeries (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν z : Fin g → ℂ)
    (F : ℕ → (Fin N ⊕ Fin g → ℂ) → ℂ) (w : Fin N → ℂ) : ℂ⟦X⟧ :=
  thetaSeries τ μ ν z fun p => energySeries F (Sum.elim w p)

variable {S : EynardOrantin.SpectralCurve x ℓ A B} {form : (h n : ℕ) → (Fin n → X) → ℂ}
  {γ : Fin N → ℝ → X} {W : (h n : ℕ) → (Fin N ⊕ Fin g → ℂ) → (Fin n → Fin N ⊕ Fin g) → ℂ}

/-- The formula of the page for the series of the kernels is a quotient of partition functions, if
special geometry holds for the forms. -/
theorem kernelFormula_snd_eq_quotient (hW : HasFormDerivatives W) (h0 : ∀ h n e, 0 < n →
      2 < 2 * h + n → W h n 0 e = iteratedIntegral n (Sum.elim γ B ∘ e) (form h n))
    (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
    (ħ : ℂ) (v : Fin N → ℝ → ℂ) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
    let F (h : ℕ) (y : Fin N ⊕ Fin g → ℂ) : ℂ := W h 0 y Fin.elim0
    (kernelFormula S form η τ vA vB μ ν ħ γ v).2 =
      partitionSeries τ μ ν (ζ + a) F 1 * (partitionSeries τ μ ν ζ F 0)⁻¹ := by
  intro action ζ a F
  have h1 := energySeries_eq_formSeries hW h0
  simp only [partitionSeries, F, h1, formSeries_sumElim_zero]
  rfl

/-- **The kernel is the quotient of partition functions** by which the page defines it: that of the
curve on which `ħ ∑ dS_k` is added to `v du`, and that of the given curve.  The forms are those of
the recursion whose kernel has the factor `1/2`.  Their integrals over the paths and the cycles `B`
are `W h n 0`, and by the special geometry of Eynard and Orantin, p.22, they have the derivatives
that `HasFormDerivatives` asks for, if `v du` is changed by the forms `dS_k` and by holomorphic
forms. -/
theorem nonperturbativeKernel_snd_eq_quotient (hform : IsRecursive S (1 / 2) form)
    {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} (hη : IsPeriodData A B η τ)
    (hB : ∀ i t, B i t ∉ S.ramification) {vA vB : Fin g → ℝ → ℂ} {v : Fin N → ℝ → ℂ}
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (hγ : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, γ k t ∉ S.ramification)
    (hW : HasFormDerivatives W) (h0 : ∀ h n e, 0 < n → 2 < 2 * h + n →
      W h n 0 e = iteratedIntegral n (Sum.elim γ B ∘ e) (form h n)) (μ ν : Fin g → ℂ) (ħ : ℂ) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
    let F (h : ℕ) (y : Fin N ⊕ Fin g → ℂ) : ℂ := W h 0 y Fin.elim0
    (nonperturbativeKernel S h hv μ ν ħ).2 =
      partitionSeries τ μ ν (ζ + a) F 1 * (partitionSeries τ μ ν ζ F 0)⁻¹ := by
  rw [nonperturbativeKernel_eq_kernelFormula hform hη hB h hv hγ μ ν ħ]
  exact kernelFormula_snd_eq_quotient hW h0 η τ vA vB μ ν ħ v

end RefinedNotions.TopologicalRecursion

end

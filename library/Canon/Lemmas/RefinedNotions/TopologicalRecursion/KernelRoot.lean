/-
The kernels of Borot and Eynard by their formula for any family of forms.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Involution
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.RamifiedSeries
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.SourceForms

/-!
# The formula of Borot and Eynard for the kernels and for `J^np`

The page gives the kernels `ψ^[n|n]` by a formula in the forms `ω^h_n`, which are those of the
recursion for `v du`.  Here the formula is written for any family of forms.  It gives
`TopologicalRecursion.nonperturbativeKernel` and `FurtherTheory.IsRamifiedRoot` for the family whose
recursion kernel has the factor `1/2`, for which special geometry holds as printed.

## Main definitions

* `RefinedNotions.TopologicalRecursion.kernelFormula`: the formula for the kernels.
* `RefinedNotions.TopologicalRecursion.IsKernelRoot`: the series `J^np` from a ramification point.

## Main results

* `RefinedNotions.TopologicalRecursion.nonperturbativeKernel_eq_kernelFormula`: the kernels.
* `RefinedNotions.TopologicalRecursion.isRamifiedRoot_iff_isKernelRoot`: the series `J^np`.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter Set PowerSeries _root_.TopologicalRecursion FurtherTheory
open scoped Topology Manifold ContDiff Real

section Formula

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}

/-- The exponential of the series `∑ ħ^(2h-2+n) / n! ∫_c ⋯ ∫_c ω^h_n` over all `h` and `n > 0` with
`2h - 2 + n > 0`, for the chain `c = ∑ i, w i • γ i` and the forms `ω^h_n = form h n`.  At `ħ^χ` it
is `n = χ + 2 - 2h`.  The number `I n γ f` stands for the integral of the form `f` in `n` points
over the paths `γ`. -/
def formSeries (form : (h n : ℕ) → (Fin n → X) → ℂ)
    (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (γ : ι → ℝ → X) : ℂ⟦X⟧ :=
  (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ Finset.range (χ + 2) with 2 * h < χ + 2, ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
      ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
        I (χ + 2 - 2 * h) (γ ∘ e) (form h (χ + 2 - 2 * h)))

/-- Finite parts depend on the integrand on `(0, 1]` only. -/
theorem finitePart_congr {z f f' : ℝ → ℂ} (h : EqOn f f' (Ioc 0 1)) :
    finitePart z f = finitePart z f' := by
  by_cases hc : ∃ c, HasFinitePart z f c
  · obtain ⟨c, hc⟩ := hc
    rw [hc.finitePart_eq, (hc.congr h).finitePart_eq]
  · rw [finitePart, finitePart, dif_neg hc, dif_neg fun ⟨c, hc'⟩ => hc ⟨c, hc'.congr h.symm⟩]

/-- Integrals over paths that avoid a set depend on the form off this set only. -/
theorem iteratedIntegral_congr {R : Set X} : ∀ {n : ℕ} {γ : Fin n → ℝ → X} {f f' : (Fin n → X) → ℂ},
    (∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ R) → (∀ p, (∀ i, p i ∉ R) → f p = f' p) →
      iteratedIntegral n γ f = iteratedIntegral n γ f'
  | 0, _, _, _, _, h => h _ fun i => i.elim0
  | _ + 1, _, _, _, hγ, h => by
    refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    exact congrArg (· * _) (iteratedIntegral_congr (fun i => hγ i.succ) fun p hp =>
      h _ (Fin.cases (hγ 0 t ht) hp))

/-- The same for their finite parts. -/
theorem iteratedFinitePart_congr {R : Set X} {z : ℝ → ℂ} :
    ∀ {n : ℕ} {γ : Fin n → ℝ → X} {f f' : (Fin n → X) → ℂ},
      (∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ R) → (∀ p, (∀ i, p i ∉ R) → f p = f' p) →
        iteratedFinitePart z n γ f = iteratedFinitePart z n γ f'
  | 0, _, _, _, _, h => h _ fun i => i.elim0
  | _ + 1, _, _, _, hγ, h => finitePart_congr fun t ht =>
      congrArg (· * _) (iteratedFinitePart_congr (fun i => hγ i.succ) fun _ hp =>
        h _ (Fin.cases (hγ 0 t ht) hp))

end Formula

/-- The operator that the series `F` gives on the theta function at `z`, divided by this function.
On the term of the theta function at `p` the gradient `∇ / 2πi` is the vector `p + μ`. -/
def thetaSeries {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν z : Fin g → ℂ)
    (F : (Fin g → ℂ) → ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.mk fun χ => (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p *
    coeff χ (F fun i => p i + μ i)) / RiemannSurface.thetaWithCharacteristic τ μ ν z

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}

/-- The kernel `ψ^[n|n](p₁, o₁; …; pₙ, oₙ)` at `ħ` by the formula of the page, for the forms
`ω^h_n = form h n`, as a pair of its leading factor and a series in powers of `ħ`.  The path `γ k`
leads from `o_k` to `p_k`, and `v k`, `vA i`, `vB i` are branches of `v` along the paths and the
cycles.  The leading factor consists of prime forms, of `exp (ħ⁻¹ ∑ ∫ v du)` and of the quotient of
the theta functions at `ζ + a` and `ζ`, where `a` is made of the integrals of the holomorphic forms
`η i`.  In the series the forms are integrated over the paths, and over the cycles `B` for their
derivatives in the filling fractions.

See more: borot-eynard-all-order-asymptotics p.27
See more: borot-eynard-all-order-asymptotics p.26
Convention: the terms with `d_j = 0` and `n_j > 0` are there, as in the quotient on p.30. -/
def kernelFormula (S : EynardOrantin.SpectralCurve x ℓ A B) (form : (h n : ℕ) → (Fin n → X) → ℂ)
    (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
    (ħ : ℂ) {N : ℕ} (γ : Fin N → ℝ → X) (v : Fin N → ℝ → ℂ) : ℂ × ℂ⟦X⟧ :=
  let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
  let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
  (primeFactor S γ * Complex.exp (ħ⁻¹ * ∑ k, action (γ k) (v k)) *
      (RiemannSurface.thetaWithCharacteristic τ μ ν (ζ + a) /
        RiemannSurface.thetaWithCharacteristic τ μ ν ζ),
    thetaSeries τ μ ν (ζ + a) (fun p => formSeries form iteratedIntegral
        (Sum.elim (fun _ => 1) p) (Sum.elim γ B)) *
      (thetaSeries τ μ ν ζ fun p => formSeries form iteratedIntegral p B)⁻¹)

/-- `J^np(p) = r T` is the square root of the kernel `ψ^[2|2](p, o; σ p, σ o)`, by the formula of
the page for the forms `ω^h_n = form h n`, if the base point `o` is a ramification point.  The
integrals from `o` and from `σ o` are taken as their finite parts in the coordinate
`z = √(u - u(o))`.  The leading factor for the base point `γ s` grows like `1 / z s`, and `r²` is
the limit of its product with `z s`.

See more: borot-eynard-all-order-asymptotics p.35
See more: borot-eynard-all-order-asymptotics p.27 -/
structure IsKernelRoot (S : EynardOrantin.SpectralCurve x ℓ A B)
    (form : (h n : ℕ) → (Fin n → X) → ℂ) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : X → X) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ) (γ : ℝ → X) (v z : ℝ → ℂ) (ħ r : ℂ)
    (T : ℂ⟦X⟧) : Prop where
  /-- Branches of `v` along the cycles. -/
  isLogBranch_cycle : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)
  /-- A branch of `v` along the path from `o` to `p`. -/
  isLogBranch : IsLogBranch ℓ γ v
  /-- The path is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ
  /-- It meets no ramification point after `o`. -/
  notMem : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification
  /-- The coordinate `√(u - u(o))`. -/
  continuousOn : ContinuousOn z (Icc 0 1)
  /-- Its square is `u - u(o)`. -/
  sq_eq : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t
  /-- The number is not zero. -/
  ne_zero : r ≠ 0
  /-- Its square is the finite part of the leading factor. -/
  tendsto : Tendsto (fun s => z s * (kernelFormula S form η τ vA vB μ ν ħ
    ![cut s γ, σ ∘ cut s γ] ![cut s v, -cut s v]).1) (𝓝[>] 0) (𝓝 (r ^ 2))
  /-- The series begins with `1`. -/
  constantCoeff : PowerSeries.constantCoeff T = 1
  /-- Its square is the series of the kernel. -/
  series : T ^ 2 =
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
    thetaSeries τ μ ν (ζ + a) (fun p => formSeries form (iteratedFinitePart z)
        (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)) *
      (thetaSeries τ μ ν ζ fun p => formSeries form iteratedIntegral p B)⁻¹

variable {S : EynardOrantin.SpectralCurve x ℓ A B} {form : (h n : ℕ) → (Fin n → X) → ℂ}

/-- The series for forms whose recursion kernel has the factor `1/2`. -/
theorem formSeries_eq (hform : IsRecursive S (1 / 2) form)
    {I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ} (hI0 : ∀ γ f, I 0 γ f = f Fin.elim0)
    (hI : ∀ {n : ℕ} {γ : Fin n → ℝ → X} {f f' : (Fin n → X) → ℂ},
      (∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ S.ramification) →
        (∀ p, (∀ i, p i ∉ S.ramification) → f p = f' p) → I n γ f = I n γ f')
    {ι : Type*} [Fintype ι] (w : ι → ℂ) {γ : ι → ℝ → X}
    (hγ : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ S.ramification) :
    formSeries form I w γ = (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
      ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
        ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
          I (χ + 2 - 2 * h) (γ ∘ e)
            ((-1 : ℂ) ^ (χ + 2 - 2 * h) • S.form h (χ + 2 - 2 * h))) := by
  rw [formSeries]
  congr 2
  funext χ
  refine if_congr Iff.rfl rfl ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  generalize hn : χ + 2 - 2 * h = n
  rcases n with _ | n
  · rw [if_neg (by omega)]
    simp [hI0, EynardOrantin.SpectralCurve.form]
  · rw [if_pos (by omega)]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => congrArg _ ?_)
    exact hI (fun i => hγ (e i)) fun p hp => hform.eq_neg_one_pow_smul (by omega) hp

variable {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {vA vB : Fin g → ℝ → ℂ}

/-- The leading factor of the kernels, in which the forms `ω^h_n` do not occur. -/
theorem nonperturbativeKernel_fst_eq (hη : IsPeriodData A B η τ) {N : ℕ} {γ : Fin N → ℝ → X}
    {v : Fin N → ℝ → ℂ} (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin g → ℂ) (ħ : ℂ) :
    (nonperturbativeKernel S h hv μ ν ħ).1 = (kernelFormula S form η τ vA vB μ ν ħ γ v).1 := by
  rw [FurtherTheory.nonperturbativeKernel_eq S μ ν ħ h hv hη]
  simp only [kernelFormula]
  rw [mul_comm (primeFactor S γ), div_eq_inv_mul]

/-- **The kernels by the formula of the page**, for the forms whose recursion kernel has the factor
`1/2`. -/
theorem nonperturbativeKernel_eq_kernelFormula (hform : IsRecursive S (1 / 2) form)
    (hη : IsPeriodData A B η τ) (hB : ∀ i t, B i t ∉ S.ramification) {N : ℕ} {γ : Fin N → ℝ → X}
    {v : Fin N → ℝ → ℂ} (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (hγ : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, γ k t ∉ S.ramification)
    (μ ν : Fin g → ℂ) (ħ : ℂ) :
    nonperturbativeKernel S h hv μ ν ħ = kernelFormula S form η τ vA vB μ ν ħ γ v := by
  have h1 (p : Fin g → ℂ) := formSeries_eq hform (fun _ _ => rfl) iteratedIntegral_congr
    (Sum.elim (fun _ : Fin N => 1) p) (γ := Sum.elim γ B) (Sum.forall.2 ⟨hγ, fun i t _ => hB i t⟩)
  have h2 (p : Fin g → ℂ) := formSeries_eq hform (fun _ _ => rfl) iteratedIntegral_congr p
    (γ := B) fun i t _ => hB i t
  refine Prod.ext (nonperturbativeKernel_fst_eq hη h hv μ ν ħ) ?_
  rw [FurtherTheory.nonperturbativeKernel_eq S μ ν ħ h hv hη]
  simp only [kernelFormula, thetaSeries, h1, h2, thetaMean_eq, evalNegHom_chainSeries]

/-- **The series `J^np`** from a ramification point by the formula of the page, for the forms whose
recursion kernel has the factor `1/2`. -/
theorem isRamifiedRoot_iff_isKernelRoot (hform : IsRecursive S (1 / 2) form)
    (hη : IsPeriodData A B η τ) (hB : ∀ i t, B i t ∉ S.ramification) {σ : X → X}
    (hσ : IsInversion x ℓ σ) {μ ν : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ} {T : ℂ⟦X⟧}
    (h0 : γ 0 ∈ S.ramification) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      IsKernelRoot S form η τ σ vA vB μ ν γ v z ħ r T := by
  have h1 (hγ : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (p : Fin g → ℂ) :
      formSeries form (iteratedFinitePart z) (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B) =
        evalNegHom (finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)) := by
    rw [evalNegHom_finitePartSeries]
    refine formSeries_eq hform (fun _ _ => rfl) iteratedFinitePart_congr _
      (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨hγ, fun t ht => ?_⟩, fun i t _ => hB i t⟩)
    exact (Supplements.RamifiedRoot.involution_mem_ramification hσ).not.2 (hγ t ht)
  have h2 (p : Fin g → ℂ) :
      formSeries form iteratedIntegral p B = evalNegHom (chainSeries S p B) := by
    rw [evalNegHom_chainSeries]
    exact formSeries_eq hform (fun _ _ => rfl) iteratedIntegral_congr p fun i t _ => hB i t
  constructor
  · rintro ⟨h, hv, ⟨K, K'⟩, hsmooth, hγ, hz, hz2, -, hK, hr, hT, hT1⟩
    obtain ⟨h3, h4⟩ := hK h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (r ^ 2, T ^ 2) = (K, K') from hT)
    refine ⟨h, hv, hsmooth, hγ, hz, hz2, hr, ?_, hT1, ?_⟩
    · simpa only [nonperturbativeKernel_fst_eq (form := form) hη] using h3
    · simp only [thetaSeries, h1 hγ, h2]
      simpa only [IsRamifiedRoot.thetaQuotient, thetaMean_eq] using h4
  · intro H
    refine ⟨H.isLogBranch_cycle, H.isLogBranch, (r ^ 2, T ^ 2), H.contMDiff, H.notMem,
      H.continuousOn, H.sq_eq, fun h => (h h0).elim, fun _ => ⟨?_, ?_⟩, H.ne_zero, rfl,
      H.constantCoeff⟩
    · simpa only [nonperturbativeKernel_fst_eq (form := form) hη] using H.tendsto
    · have h4 := H.series
      simp only [thetaSeries, h1 H.notMem, h2] at h4
      simpa only [IsRamifiedRoot.thetaQuotient, thetaMean_eq] using h4

end RefinedNotions.TopologicalRecursion

import Canon.NumberTheory.Automorphic.JacquetLanglands.ContinuousSpectrum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ComplexConjugate

noncomputable section

namespace AutomorphicForm

section Plain

variable {A : Type*} [CommRing A] [MeasurableSpace A]

/-- Degenerate: for `c₁ = 1` there is no truncation region and (16.2.6) vanishes.
Catalogue: nt-def-the-deferred-integral-16-2-6. -/
theorem deferredIntegral_one [MeasurableSpace (GL (Fin 2) A)] {Kc : Subgroup (GL (Fin 2) A)}
    (c : ℝ) (dn : Measure A) (dk : Measure Kc) (Φ : GL (Fin 2) A → ℂ) (γ : GL (Fin 2) A) :
    deferredIntegral c 1 dn dk Φ γ = 0 := by
  simp only [deferredIntegral, Real.log_one, Complex.ofReal_zero, mul_zero, zero_mul]

/-- With `K = 1` and `dn` the point mass at `x₀`, (16.2.6) is `2c log c₁ Φ(n(x₀)⁻¹ γ n(x₀))`: the
integrand conjugates `γ` by `n` (not `n⁻¹`).
Catalogue: nt-def-the-deferred-integral-16-2-6. -/
theorem deferredIntegral_bot_dirac [MeasurableSpace (GL (Fin 2) A)] [MeasurableSingletonClass A]
    (c c₁ : ℝ) (x₀ : A) (dk : Measure (⊥ : Subgroup (GL (Fin 2) A))) [IsProbabilityMeasure dk]
    (Φ : GL (Fin 2) A → ℂ) (γ : GL (Fin 2) A) :
    deferredIntegral c c₁ (Measure.dirac x₀) dk Φ γ =
      2 * c * Real.log c₁ * Φ ((upperRightHom x₀)⁻¹ * γ * upperRightHom x₀) := by
  have h1 : ((default : (⊥ : Subgroup (GL (Fin 2) A))) : GL (Fin 2) A) = 1 :=
    Subgroup.mem_bot.1 (default : (⊥ : Subgroup (GL (Fin 2) A))).2
  rw [deferredIntegral, integral_dirac, integral_unique, probReal_univ, one_smul, h1, inv_one,
    one_mul, mul_one]

/-- Agreement: Mathlib's Fourier integral (kernel `ψ(-xy)`) at `-y` is the source's
`Ψ(y, g) = ∫_A Φ(g⁻¹ n(x) g) ψ(xy) dx` (kernel `ψ(xy)`).
Catalogue: nt-con-the-partial-fourier-transform-y-g-of-along-the-unipotent-dir. -/
theorem partialFourierTransform_eq_integral (dx : Measure A) (ψ : AddChar A Circle)
    (Φ : GL (Fin 2) A → ℂ) (y : A) (g : GL (Fin 2) A) :
    partialFourierTransform dx ψ Φ y g =
      ∫ x, Φ (g⁻¹ * upperRightHom x * g) * (ψ (x * y) : ℂ) ∂dx := by
  simp only [partialFourierTransform, Fourier.fourierIntegral_def, mul_neg, neg_neg,
    Circle.smul_def, smul_eq_mul, mul_comm]

/-- At `y = 0` the partial Fourier transform is the unipotent integral `∫ Φ(g⁻¹ n(x) g) dx`.
Catalogue: nt-con-the-partial-fourier-transform-y-g-of-along-the-unipotent-dir. -/
theorem partialFourierTransform_zero (dx : Measure A) (ψ : AddChar A Circle)
    (Φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    partialFourierTransform dx ψ Φ 0 g = ∫ x, Φ (g⁻¹ * upperRightHom x * g) ∂dx := by
  simp only [partialFourierTransform_eq_integral, mul_zero, AddChar.map_zero_eq_one,
    Circle.coe_one, mul_one]

end Plain

/-- Test (over `ℝ` with Lebesgue measure): `Ψ(y, a g) = |α/β| Ψ((α/β) y, g)` for
`a = diag(α, β)` (the source's scan leaves the power unclear; this is the computed one).
Catalogue: nt-con-the-partial-fourier-transform-y-g-of-along-the-unipotent-dir. -/
theorem partialFourierTransform_diagonal_mul (ψ : AddChar ℝ Circle) (Φ : GL (Fin 2) ℝ → ℂ)
    (y : ℝ) (α β : ℝˣ) (g : GL (Fin 2) ℝ) :
    partialFourierTransform volume ψ Φ y (diagonalOfUnits ℝ α β * g) =
      ((|(α / β : ℝ)| : ℝ) : ℂ) * partialFourierTransform volume ψ Φ ((α / β : ℝ) * y) g := by
  have ha := α.ne_zero
  have hb := β.ne_zero
  have hr : (α / β : ℝ) ≠ 0 := div_ne_zero ha hb
  have hD : ((diagonalOfUnits ℝ α β : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(α : ℝ), β] := rfl
  have key : ∀ x : ℝ, upperRightHom x * diagonalOfUnits ℝ α β =
      diagonalOfUnits ℝ α β * upperRightHom ((α / β : ℝ)⁻¹ * x) := by
    intro x
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    simp only [Units.val_mul, hD, Matrix.mul_diagonal, Matrix.diagonal_mul, upperRightHom_apply]
    fin_cases i <;> fin_cases j <;> simp
    all_goals (try field_simp)
  have hd : ∀ x : ℝ, (diagonalOfUnits ℝ α β * g)⁻¹ * upperRightHom x *
      (diagonalOfUnits ℝ α β * g) = g⁻¹ * upperRightHom ((α / β : ℝ)⁻¹ * x) * g := by
    intro x
    calc (diagonalOfUnits ℝ α β * g)⁻¹ * upperRightHom x * (diagonalOfUnits ℝ α β * g)
        = g⁻¹ * (diagonalOfUnits ℝ α β)⁻¹ * (upperRightHom x * diagonalOfUnits ℝ α β) * g := by
          group
      _ = g⁻¹ * upperRightHom ((α / β : ℝ)⁻¹ * x) * g := by rw [key]; group
  have hxy : ∀ x : ℝ, (α / β : ℝ)⁻¹ * x * ((α / β : ℝ) * y) = x * y := fun x => by
    calc (α / β : ℝ)⁻¹ * x * ((α / β : ℝ) * y) = ((α / β : ℝ)⁻¹ * (α / β : ℝ)) * (x * y) := by
          ring
      _ = x * y := by rw [inv_mul_cancel₀ hr, one_mul]
  have h := Measure.integral_comp_inv_mul_left
    (fun u : ℝ => Φ (g⁻¹ * upperRightHom u * g) * (ψ (u * ((α / β : ℝ) * y)) : ℂ)) (α / β : ℝ)
  simp only [hxy] at h
  rw [partialFourierTransform_eq_integral, partialFourierTransform_eq_integral,
    ← Complex.real_smul, ← h]
  simp only [hd]

section Iwasawa

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]

/-- `χ(n(x) d(a₁, a₂) k) = 1` exactly when `|a₁/a₂| ≥ c₁` (`|a₁/a₂| = exp (ℓ a₁ - ℓ a₂)`), `k ∈ K`.
Catalogue: nt-con-siegel-domain-truncation-and-the-reduction-element. -/
theorem siegelIndicator_iwasawa (I : GL2Iwasawa A) (c₁ : ℝ) (x : A) (a₁ a₂ : Aˣ)
    {k : GL (Fin 2) A} (hk : k ∈ I.K) :
    I.siegelIndicator c₁ (upperRightHom x * diagonalOfUnits A a₁ a₂ * k) =
      if c₁ ≤ Real.exp (Multiplicative.toAdd (I.ℓ a₁) - Multiplicative.toAdd (I.ℓ a₂)) then 1
      else 0 := by
  rw [GL2Iwasawa.siegelIndicator, I.height_mul, I.height_mem k hk, add_zero]

/-- For `c₁ > 1` the maximal compact `K` (where `|α/β| = 1`) lies outside the Siegel domain.
Catalogue: nt-con-siegel-domain-truncation-and-the-reduction-element. -/
theorem siegelIndicator_of_mem (I : GL2Iwasawa A) {c₁ : ℝ} (hc : 1 < c₁) {k : GL (Fin 2) A}
    (hk : k ∈ I.K) : I.siegelIndicator c₁ k = 0 := by
  rw [GL2Iwasawa.siegelIndicator, I.height_mem k hk, Real.exp_zero, if_neg (not_le.2 hc)]

/-- Degenerate: `λ(1) = 1` when `w ∈ K` (then `w · 1` is its own Iwasawa decomposition).
Catalogue: nt-con-the-bruhat-factor-n. -/
theorem bruhatFactor_zero (I : GL2Iwasawa A) (hw : weylElement A ∈ I.K) : I.bruhatFactor 0 = 1 := by
  rw [GL2Iwasawa.bruhatFactor, AddChar.map_zero_eq_one, mul_one, I.height_mem _ hw, Real.exp_zero]

/-- The lower unipotent `(1 0; y 1)`. -/
def continuousSpectrumLowerUnipotent (R : Type*) [CommRing R] (y : R) : GL (Fin 2) R :=
  ⟨!![1, 0; y, 1], !![1, 0; -y, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- For a unit `u` with `(1 0; u⁻¹ 1) ∈ K` (e.g. `u⁻¹` integral at a `p`-adic place),
`w n(u) = n(-u⁻¹) d(-u⁻¹, -u) (1 0; u⁻¹ 1)`, so `λ(n(u)) = |u|⁻²` (not `|u|²`).
Catalogue: nt-con-the-bruhat-factor-n. -/
theorem bruhatFactor_unit (I : GL2Iwasawa A) (u : Aˣ)
    (hk : continuousSpectrumLowerUnipotent A ((u⁻¹ : Aˣ) : A) ∈ I.K) :
    I.bruhatFactor u = Real.exp (-2 * Multiplicative.toAdd (I.ℓ u)) := by
  have hdec : weylElement A * upperRightHom (u : A) = upperRightHom (-((u⁻¹ : Aˣ) : A)) *
      diagonalOfUnits A (-u⁻¹) (-u) * continuousSpectrumLowerUnipotent A ((u⁻¹ : Aˣ) : A) := by
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [weylElement, diagonalOfUnits, continuousSpectrumLowerUnipotent, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have hℓ : ∀ a b : Aˣ, Multiplicative.toAdd (I.ℓ (a * b)) =
      Multiplicative.toAdd (I.ℓ a) + Multiplicative.toAdd (I.ℓ b) := fun a b => by
    rw [map_mul]; rfl
  have hinv : Multiplicative.toAdd (I.ℓ u⁻¹) = -Multiplicative.toAdd (I.ℓ u) := by
    rw [map_inv]; rfl
  rw [GL2Iwasawa.bruhatFactor, hdec, I.height_mul, I.height_mem _ hk, add_zero,
    show -u⁻¹ = (-1) * u⁻¹ from (neg_one_mul _).symm, show -u = (-1) * u from (neg_one_mul _).symm,
    hℓ, hℓ, hinv]
  congr 1
  ring

end Iwasawa

section Reduction

variable {F : Type*} [Field F]

/-- The Weyl element `w` is a reduction element for every diagonal `γ₀ ∈ A_F`.
Catalogue: nt-con-siegel-domain-truncation-and-the-reduction-element. -/
theorem isReductionElement_weyl (a b : Fˣ) :
    IsReductionElement (diagonalOfUnits F a b) (weylElement F) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : ((weylElement F : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := h
    simp [weylElement] at h'
  · show ((weylElement F * diagonalOfUnits F a b * (weylElement F)⁻¹ : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp [weylElement, diagonalOfUnits, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal]

/-- Non-instance: `1 ∈ P_F` is never a reduction element.
Catalogue: nt-con-siegel-domain-truncation-and-the-reduction-element. -/
theorem not_isReductionElement_one (γ : GL (Fin 2) F) : ¬ IsReductionElement γ 1 :=
  fun h => h.1 (one_mem _)

end Reduction

section Spectral

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [TopologicalSpace A]
  {η : Aˣ →* Circle}

/-- `m(s) = Σ_{(µ,ν)} a(µ,ν,s) E(µ,ν,s)` with `a = Λ(1-s, νµ⁻¹)/Λ(1+s, µν⁻¹)` (finite `P`).
Catalogue: nt-con-spectral-projection-e-s-onto-a-principal-series-component-of. -/
theorem normalizingFactor_eq_sum {ℓ : Aˣ →* Multiplicative ℝ} (P : EisensteinParameters F ℓ η)
    [Fintype P.carrier] (Λ : (Aˣ →* Circle) → ℂ → ℂ) (s : ℂ)
    (Φ : P.carrier → GL (Fin 2) A → ℂ) :
    P.normalizingFactor Λ s Φ = ∑ p, (Λ (p.1.ν * p.1.μ⁻¹) (1 - s) / Λ (p.1.μ * p.1.ν⁻¹) (1 + s)) •
      P.componentProjection p Φ := by
  funext q g
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single q]
  · simp [EisensteinParameters.normalizingFactor, EisensteinParameters.componentProjection]
  · intro p _ hpq
    simp [EisensteinParameters.componentProjection, Ne.symm hpq]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- `E(µ,ν,s) E(µ',ν',s) = 0` for `(µ,ν) ≠ (µ',ν')`: the projections are mutually orthogonal.
Catalogue: nt-con-spectral-projection-e-s-onto-a-principal-series-component-of. -/
theorem componentProjection_comp_of_ne {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) {p q : P.carrier} (h : p ≠ q) :
    P.componentProjection p ∘ₗ P.componentProjection q = 0 := by
  refine LinearMap.ext fun Φ => ?_
  funext r g
  simp [EisensteinParameters.componentProjection, Pi.single_apply, h]

/-- `E(µ,ν,s)` is idempotent.
Catalogue: nt-con-spectral-projection-e-s-onto-a-principal-series-component-of. -/
theorem componentProjection_idem {ℓ : Aˣ →* Multiplicative ℝ} (P : EisensteinParameters F ℓ η)
    (p : P.carrier) :
    P.componentProjection p ∘ₗ P.componentProjection p = P.componentProjection p := by
  refine LinearMap.ext fun Φ => ?_
  simp [EisensteinParameters.componentProjection]

open scoped Classical in
/-- A rank-one coefficient `ρ = δ_{(p₀,i₀,j₀)}` gives
`∫ e₁(g, φ_{i₀}, it) \overline{e₂(h, φ_{j₀}, it)} dt`: `ρ_{ij}` pairs `φ_i` at `g` with the
conjugate of `φ_j` at `h`, on the unitary axis.
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
theorem eisensteinKernel_single {ℓ : Aˣ →* Multiplicative ℝ} (P : EisensteinParameters F ℓ η)
    {ι : Type*} (b : P.carrier → ι → GL (Fin 2) A → ℂ)
    (e₁ e₂ : P.carrier → (GL (Fin 2) A → ℂ) → ℂ → GL (Fin 2) A → ℂ) (dt : Measure ℝ)
    (p₀ : P.carrier) (i₀ j₀ : ι) (g h : GL (Fin 2) A) :
    P.eisensteinKernel (ι := fun _ => ι)
        (fun p i j _ => if p = p₀ ∧ i = i₀ ∧ j = j₀ then 1 else 0) b e₁ e₂ dt g h =
      ∫ t, e₁ p₀ (b p₀ i₀) (t * Complex.I) g * conj (e₂ p₀ (b p₀ j₀) (t * Complex.I) h) ∂dt := by
  rw [EisensteinParameters.eisensteinKernel, tsum_eq_single ⟨p₀, (i₀, j₀)⟩]
  · simp
  · rintro ⟨p, i, j⟩ hx
    have hne : ¬ (p = p₀ ∧ i = i₀ ∧ j = j₀) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hx rfl
    simp [hne]

variable [IsTopologicalRing A] [LocallyCompactSpace A] [MeasurableSpace (GL (Fin 2) A)]
  (dg : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) A)))))

/-- Agreement: at `s = 0` (`T_0 = 1`), `ρ(Φ, 0)` is right convolution `∫ Φ(g) φ(hg) dg`.
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
theorem flatConvolution_zero (I : GL2Iwasawa A) (Φ φ : GL (Fin 2) A → ℂ) (h : GL (Fin 2) A) :
    I.flatConvolution dg Φ 0 φ h = ∫ q, Φ q.out * φ (h * q.out) ∂dg := by
  simp [GL2Iwasawa.flatConvolution, GL2Iwasawa.flatTranslate, GL2Iwasawa.toFlat, rightTranslate]

/-- Agreement at `h = 1` for every `s`: since `height 1 = 0`, `(T_s ρ(g) T_s⁻¹ φ)(1)` is
`exp (s/2 · height g) φ(g)`, so `ρ(Φ, s) φ (1) = ∫ Φ(g) exp (s/2 · height g) φ(g) dg`; this pins
the `T_s` conjugation (not `T_{-s}`, not dropped).
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
theorem flatConvolution_one (I : GL2Iwasawa A) (Φ φ : GL (Fin 2) A → ℂ) (s : ℂ) :
    I.flatConvolution dg Φ s φ 1 =
      ∫ q, Φ q.out * (Complex.exp (s / 2 * I.height q.out) * φ q.out) ∂dg := by
  have h1 : I.height 1 = 0 := I.height_mem 1 I.K.one_mem
  simp [GL2Iwasawa.flatConvolution, GL2Iwasawa.flatTranslate, GL2Iwasawa.toFlat,
    rightTranslate, h1]

/-- `ρ_{ij} = ⟪φ_i, ρ(Φ) φ_j⟫` is conjugate-linear in `φ_i` (Mathlib's inner-product convention).
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
theorem flatMatrixCoeff_smul_left (I : GL2Iwasawa A) (dk : Measure I.K) (Φ : GL (Fin 2) A → ℂ)
    (s c : ℂ) (φᵢ φⱼ : GL (Fin 2) A → ℂ) :
    I.flatMatrixCoeff dg dk Φ s (c • φᵢ) φⱼ = conj c * I.flatMatrixCoeff dg dk Φ s φᵢ φⱼ := by
  simp only [GL2Iwasawa.flatMatrixCoeff, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← integral_const_mul]
  congr 1
  funext κ
  ring

end Spectral

section L2

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] {η : Aˣ →* Circle}
  [MeasurableSpace (GL (Fin 2) A)]
  (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))

/-- A member of `A(η)` read at `Quotient.out` is in `L²(μ)` once it is a.e. strongly measurable. -/
theorem memLp_two_out_of_mem_gl2L2 {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ gl2L2 F A η μ)
    (hm : AEStronglyMeasurable (fun q => φ q.out) μ) : MemLp (fun q => φ q.out) 2 μ := by
  obtain ⟨-, -, -, Φ, hΦ, hb⟩ := hφ
  refine hΦ.of_le hm (Filter.Eventually.of_forall fun q => ?_)
  have := hb q.out
  rw [Quotient.out_eq] at this
  exact this.trans (Real.le_norm_self _)

/-- An `L²(μ)` function `u` with `∫ u ū dμ = 0` vanishes `μ`-a.e.. -/
theorem ae_eq_zero_of_integral_mul_conj_self_eq_zero
    {u : Quotient (QuotientGroup.rightRel (gl2RationalCentre F A)) → ℂ} (hu : MemLp u 2 μ)
    (h : ∫ q, u q * conj (u q) ∂μ = 0) : u =ᵐ[μ] 0 := by
  have hi := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have h' : ∫ q, ‖u q‖ ^ 2 ∂μ = 0 := by
    have : ∫ q, u q * conj (u q) ∂μ = ((∫ q, ‖u q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1
      funext q
      rw [RCLike.mul_conj]
      push_cast
      rfl
    exact_mod_cast this ▸ h
  have := (integral_eq_zero_iff_of_nonneg (fun q => by positivity) hi).1 h'
  filter_upwards [this] with q hq
  simpa using hq

end L2

section Eisenstein

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [TopologicalSpace A]
  [IsTopologicalRing A] [LocallyCompactSpace A] {η : Aˣ →* Circle}

/-- Degenerate: when `c₁` exceeds every `|α/β|` (`χ = 0`), `E₁ = 0`.
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
theorem eisensteinLeadingTerm_of_lt (I : GL2Iwasawa A)
    (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) {c₁ : ℝ}
    (hc : ∀ g, Real.exp (I.height g) < c₁) (φ : GL (Fin 2) A → ℂ) (s : ℂ) (g : GL (Fin 2) A) :
    I.eisensteinLeadingTerm F M c₁ φ s g = 0 := by
  have h : ∀ g, ¬ c₁ ≤ Real.exp (I.height g) := fun g => not_le.2 (hc g)
  simp [GL2Iwasawa.eisensteinLeadingTerm, GL2Iwasawa.siegelIndicator, h]

/-- `χ` is read at `δg`: if every translate `δg` (`δ ∈ P_F\G_F`) has `|α/β| < c₁`, then
`E₁(g) = 0`, whatever `|α/β|` is at `g` itself (any Iwasawa datum).
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
theorem eisensteinLeadingTerm_of_forall_coset_lt (I : GL2Iwasawa A)
    (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) {c₁ : ℝ} (φ : GL (Fin 2) A → ℂ) (s : ℂ)
    {g : GL (Fin 2) A}
    (hc : ∀ γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
      Real.exp (I.height (map (n := Fin 2) (algebraMap F A) γ.out * g)) < c₁) :
    I.eisensteinLeadingTerm F M c₁ φ s g = 0 := by
  have h : ∀ γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
      ¬ c₁ ≤ Real.exp (I.height (map (n := Fin 2) (algebraMap F A) γ.out * g)) :=
    fun γ => not_le.2 (hc γ)
  simp [GL2Iwasawa.eisensteinLeadingTerm, GL2Iwasawa.siegelIndicator, h]

/-- Degenerate: when `χ = 0`, `E₂ = E`.
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
theorem truncationRemainder_of_lt {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E : EisensteinSeries F I p) (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) {c₁ : ℝ}
    (hc : ∀ g, Real.exp (I.height g) < c₁) (φ : GL (Fin 2) A → ℂ) (s : ℂ) (g : GL (Fin 2) A) :
    E.truncationRemainder M c₁ φ s g = E.E φ s g := by
  rw [EisensteinSeries.truncationRemainder, eisensteinLeadingTerm_of_lt I M hc, sub_zero]

/-- Agreement: with `χ = 1` and `M = 0`, `E₁` is the defining series of `E` for `Re s > 1`, so
`E₂ = 0` (`E₁` uses `T_s⁻¹ φ`, as `E` does).
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
theorem truncationRemainder_eq_zero {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E : EisensteinSeries F I p) {c₁ : ℝ} (hc : ∀ g, c₁ ≤ Real.exp (I.height g))
    {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ))) {s : ℂ}
    (hs : 1 < s.re) (g : GL (Fin 2) A) :
    E.truncationRemainder (fun _ _ => 0) c₁ φ s g = 0 := by
  rw [EisensteinSeries.truncationRemainder, E.eq_tsum φ hφ s hs g, sub_eq_zero]
  simp [GL2Iwasawa.eisensteinLeadingTerm, GL2Iwasawa.siegelIndicator, hc]

/-- With `χ = 1`, `E₁ = Σ_δ T_s⁻¹φ(δg) + Σ_δ M(s)T_s⁻¹φ(δg)`: the section plus its `M(s)`-image.
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
theorem eisensteinLeadingTerm_of_le (I : GL2Iwasawa A)
    (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) {c₁ : ℝ}
    (hc : ∀ g, c₁ ≤ Real.exp (I.height g)) (φ : GL (Fin 2) A → ℂ) (s : ℂ) (g : GL (Fin 2) A)
    (h₁ : Summable fun γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)) =>
      (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) γ.out * g))
    (h₂ : Summable fun γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)) =>
      M s ((I.toFlat s).symm φ) (map (n := Fin 2) (algebraMap F A) γ.out * g)) :
    I.eisensteinLeadingTerm F M c₁ φ s g =
      (∑' γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
        (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) γ.out * g)) +
      ∑' γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
        M s ((I.toFlat s).symm φ) (map (n := Fin 2) (algebraMap F A) γ.out * g) := by
  rw [← h₁.tsum_add h₂]
  simp [GL2Iwasawa.eisensteinLeadingTerm, GL2Iwasawa.siegelIndicator, hc]

variable [MeasurableSpace (GL (Fin 2) A)] {I : GL2Iwasawa A} (P : EisensteinParameters F I.ℓ η)
  (E : ∀ p : P.carrier, EisensteinSeries F I p.1)
  (dg : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) A)))))
  (dk : Measure I.K) (Φ : GL (Fin 2) A → ℂ) {ι : P.carrier → Type*}
  (b : ∀ p, ι p → GL (Fin 2) A → ℂ) (dt : Measure ℝ)
  (M : P.carrier → ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ)

/-- When `χ(δg) = 0` for every `δ ∈ P_F\G_F` (so `E₁(g) = 0` and `E₂(g) = E(g)` at this `g`, for
any Iwasawa datum), `Φ₂₂(g)` (index `(1, 1)`) is the whole diagonal kernel of `Eρ(Φ)` at `g`.
Catalogue: nt-con-decomposition-of-the-diagonal-kernel-of-the-eisenstein-contr. -/
theorem kernelComponent_one_one_of_lt {c₁ : ℝ} {g : GL (Fin 2) A}
    (hc : ∀ γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
      Real.exp (I.height (map (n := Fin 2) (algebraMap F A) γ.out * g)) < c₁) :
    P.kernelComponent E dg dk Φ b dt M c₁ 1 1 g = P.spectralKernel E dg dk Φ b dt g g := by
  have htr : ∀ p φ s, (E p).truncationRemainder (M p) c₁ φ s g = (E p).E φ s g := fun p φ s => by
    rw [EisensteinSeries.truncationRemainder,
      eisensteinLeadingTerm_of_forall_coset_lt I (M p) φ s hc, sub_zero]
  simp only [EisensteinParameters.kernelComponent, EisensteinParameters.spectralKernel,
    EisensteinParameters.eisensteinKernel, Matrix.cons_val_one, Matrix.cons_val_zero, htr]

/-- When `χ(δg) = 0` for every `δ ∈ P_F\G_F` (any Iwasawa datum), `Φ₁₁(g) = Φ₁₂(g) = 0`
(index `m = 0`): `E₁` vanishes at `g`.
Catalogue: nt-con-decomposition-of-the-diagonal-kernel-of-the-eisenstein-contr. -/
theorem kernelComponent_zero_of_lt {c₁ : ℝ} {g : GL (Fin 2) A}
    (hc : ∀ γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
      Real.exp (I.height (map (n := Fin 2) (algebraMap F A) γ.out * g)) < c₁) (n : Fin 2) :
    P.kernelComponent E dg dk Φ b dt M c₁ 0 n g = 0 := by
  have h₁ : ∀ p φ s, I.eisensteinLeadingTerm F (M p) c₁ φ s g = 0 := fun p φ s =>
    eisensteinLeadingTerm_of_forall_coset_lt I (M p) φ s hc
  simp only [EisensteinParameters.kernelComponent, EisensteinParameters.eisensteinKernel,
    Matrix.cons_val_zero, h₁, mul_zero, zero_mul, integral_zero, tsum_zero]

omit [MeasurableSpace (GL (Fin 2) A)] in
/-- If every `E(g, φ(t), it)` vanishes, so does `φ̃(g)`: `φ̃` integrates over the unitary axis.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
theorem eisensteinWavePacket_eq_zero (φ : ℝ → P.carrier → GL (Fin 2) A → ℂ) (g : GL (Fin 2) A)
    (h : ∀ t p, (E p).E (φ t p) (t * Complex.I) g = 0) : P.eisensteinWavePacket E φ g = 0 := by
  simp [EisensteinParameters.eisensteinWavePacket, h]

variable (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))

/-- The wave packet `φ̃` of a simple tensor `φ(t) = c(t) Φ` (`c ∈ C_c(ℝ)`, `Φ ∈ L̂`) lying in
`A(η)` lies in `A₁(η)`.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
theorem eisensteinWavePacket_mem {c : ℝ → ℂ} {Φ : P.carrier → GL (Fin 2) A → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) (hΦ : Φ ∈ P.algebraicSum I)
    (hW : P.eisensteinWavePacket E (fun t => c t • Φ) ∈ gl2L2 F A η μ) :
    P.eisensteinWavePacket E (fun t => c t • Φ) ∈ P.continuousSpectrum E μ :=
  ⟨hW, fun ε hε => ⟨_, Submodule.subset_span ⟨⟨c, Φ, hc, hcs, hΦ, rfl⟩, hW⟩, 0, measurable_const,
    fun q => by simp only [sub_self, enorm_zero, Pi.zero_apply, le_refl], by simpa using hε⟩⟩

/-- Degenerate: for the zero measure every `φ ∈ A(η)` is an `L²` limit, so `A₁(η) = A(η)` (an
`L²` closure, not the algebraic span of the wave packets).
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
theorem continuousSpectrum_zero_measure : P.continuousSpectrum E 0 = gl2L2 F A η 0 :=
  le_antisymm (fun _ h => h.1) fun _ hφ => ⟨hφ, fun ε hε => ⟨0, zero_mem _, fun _ => ⊤,
    measurable_const, fun _ => le_top, by simpa using hε⟩⟩

/-- `E` fixes `A₁(η)`: for `φ ∈ A₁(η)`, `Eφ = φ` `μ`-a.e. (read at `Quotient.out`), given that
the members of `A₁(η)` read at `Quotient.out` are a.e. strongly measurable.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
theorem continuousSpectrumProjection_ae_eq_of_mem {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ P.continuousSpectrum E μ)
    (hm : ∀ χ ∈ P.continuousSpectrum E μ, AEStronglyMeasurable (fun q => χ q.out) μ) :
    (fun q => P.continuousSpectrumProjection E μ φ q.out) =ᵐ[μ] fun q => φ q.out := by
  have h : ∃ ψ ∈ P.continuousSpectrum E μ, ∀ χ ∈ P.continuousSpectrum E μ,
      ∫ q, (φ q.out - ψ q.out) * conj (χ q.out) ∂μ = 0 :=
    ⟨φ, hφ, fun χ _ => by simp only [sub_self, zero_mul, integral_zero]⟩
  obtain ⟨hψ, horth⟩ := h.choose_spec
  have hd : φ - h.choose ∈ P.continuousSpectrum E μ := sub_mem hφ hψ
  have hz := ae_eq_zero_of_integral_mul_conj_self_eq_zero μ
    (memLp_two_out_of_mem_gl2L2 μ hd.1 (hm _ hd)) (horth _ hd)
  simp only [EisensteinParameters.continuousSpectrumProjection, dif_pos h]
  filter_upwards [hz] with q hq
  exact (sub_eq_zero.1 hq).symm

/-- `E` kills `A₁(η)^⊥`: for `φ ∈ A(η)` with `∫ φ χ̄ dμ = 0` for every `χ ∈ A₁(η)`, `Eφ = 0`
`μ`-a.e. (read at `Quotient.out`), given a.e. strong measurability of `φ` and of `A₁(η)` there.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
theorem continuousSpectrumProjection_ae_eq_zero_of_orthogonal {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ gl2L2 F A η μ) (hφm : AEStronglyMeasurable (fun q => φ q.out) μ)
    (hm : ∀ χ ∈ P.continuousSpectrum E μ, AEStronglyMeasurable (fun q => χ q.out) μ)
    (horth : ∀ χ ∈ P.continuousSpectrum E μ, ∫ q, φ q.out * conj (χ q.out) ∂μ = 0) :
    (fun q => P.continuousSpectrumProjection E μ φ q.out) =ᵐ[μ] 0 := by
  have h : ∃ ψ ∈ P.continuousSpectrum E μ, ∀ χ ∈ P.continuousSpectrum E μ,
      ∫ q, (φ q.out - ψ q.out) * conj (χ q.out) ∂μ = 0 :=
    ⟨0, zero_mem _, fun χ hχ => by simpa only [Pi.zero_apply, sub_zero] using horth χ hχ⟩
  obtain ⟨hψ, hψorth⟩ := h.choose_spec
  have hφ2 := memLp_two_out_of_mem_gl2L2 μ hφ hφm
  have hψ2 := memLp_two_out_of_mem_gl2L2 μ hψ.1 (hm _ hψ)
  have hc : MemLp (fun q => conj (h.choose q.out)) 2 μ :=
    hψ2.of_le hψ2.1.star (Filter.Eventually.of_forall fun q => by simp)
  have i1 : Integrable (fun q => φ q.out * conj (h.choose q.out)) μ := hφ2.integrable_mul hc
  have i2 : Integrable (fun q => h.choose q.out * conj (h.choose q.out)) μ :=
    hψ2.integrable_mul hc
  have hself : ∫ q, h.choose q.out * conj (h.choose q.out) ∂μ = 0 := by
    have e := hψorth _ hψ
    simp only [sub_mul] at e
    rw [integral_sub i1 i2, horth _ hψ, zero_sub, neg_eq_zero] at e
    exact e
  simp only [EisensteinParameters.continuousSpectrumProjection, dif_pos h]
  exact ae_eq_zero_of_integral_mul_conj_self_eq_zero μ hψ2 hself

end Eisenstein

end AutomorphicForm

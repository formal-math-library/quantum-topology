/-
The conjecture of Borot and Eynard with their formula for the series.
-/
import Canon.ColoredJones.NonperturbativeRecursion.Statements
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.KernelRoot
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.SourceLaw

/-!
# The conjecture of Borot and Eynard by their formula

The statement `ColoredJones.asymptotics_eq_topologicalRecursion` takes the series `J^np` of
hyperbolic knots from `FurtherTheory.IsRamifiedRoot`.  It is equivalent to the statement with the
forms and the formula of Borot and Eynard in its place.

## Main result

* `RefinedNotions.TopologicalRecursion.asymptotics_eq_topologicalRecursion_iff`
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter LaurentPolynomial _root_.TopologicalRecursion ColoredJones
open scoped Topology Manifold ContDiff Real

/-- **The conjecture in the terms of the pages.**  The left side is part (a) of the statement
`ColoredJones.asymptotics_eq_topologicalRecursion`.  On the right side the forms `ω^h_n = form h n`
obey the recursion of Borot and Eynard, pp. 20 and 21, with the factor `κ` in the recursion kernel
for which the special geometry of p. 22 holds.  It is `1/2`, by `hasSpecialGeometry_iff`, while
p. 20 has `-1/2`, with which the law holds with a minus.  The series `J^np` is the square root of
the kernel `ψ^[2|2]` by the formula of p. 27 for these forms, the integrals from the ramification
point `o` and from its image being taken as their finite parts. -/
theorem asymptotics_eq_topologicalRecursion_iff :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.Link.IsHyperbolic K →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
        (_ : CompactSpace X) (_ : ConnectedSpace X) (mSq ℓ : X → ℂ) (c : X) (σ : X → X)
        (hσ : IsInversion mSq ℓ σ), Knot.IsGeometricCurve K mSq ℓ c ∧
        ((∀ a r, meromorphicOrderAt (logDeriv (mSq ∘ (chartAt ℂ a).symm)) (chartAt ℂ a a) = r →
            0 < r → r = 1 ∧ logDeriv (ℓ ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0) →
          (∃ (g : ℕ) (A B : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A B η τ) ∧
          ∀ (g : ℕ) (A₀ B₀ : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A₀ B₀ η τ →
            ∃ (A B : Fin g → ℝ → X) (S : EynardOrantin.SpectralCurve mSq ℓ A B)
              (hη : IsPeriodData A B η τ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
              (D : Determination mSq ℓ) (o : X) (Vol CS : X → ℝ) (K₀ : ℂ) (C Bu : ℂ → ℂ),
              (∀ i t, ∀ p ∈ ({A i t, B i t} : Set X),
                mSq p * ℓ p ≠ 0 ∧ p ∉ S.ramification) ∧
              (∃ k : ℕ, 0 < k ∧ ∀ i, ∀ w ∈ ({(A i, vA i), (B i, vB i)} : Set ((ℝ → X) × (ℝ → ℂ))),
                ∃ s : ℤ, ∫ t in (0 : ℝ)..1,
                  w.2 t * (deriv (mSq ∘ w.1) t / (2 * mSq (w.1 t))) = 2 * π ^ 2 / k * s) ∧
              2 * π * Complex.I ∈ D.range ∧ D.point (2 * π * Complex.I) = c ∧ o ∈ S.ramification ∧
              D.IsAnalyticVolume K c Vol CS ∧
              (∀ᶠ a : ℝ in 𝓝 0, Vol (D.point (2 * π * Complex.I * (1 + a))) =
                (Hyperbolic.deformedVolume (Sing := K.carrier) a).toReal -
                  (Hyperbolic.deformedVolume (Sing := K.carrier) 0).toReal) ∧
              ∀ᶠ u in 𝓝[≠] (π * Complex.I), ∃ P : Set (ℝ → X),
                (∀ γ, γ ∈ P ↔ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ γ 0 = o ∧ γ 1 = D.point (2 * u) ∧
                  Set.InjOn γ unitInterval ∧ (∀ t ∈ Set.Ioc 0 1, γ t ∈ D.sheet) ∧
                  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, σ (γ s) ≠ γ t) ∧
                P.Nonempty ∧ ∀ γ ∈ P, ∃ v z : ℝ → ℂ, v 1 = D.logL (γ 1) ∧
                  ∫ t in (0 : ℝ)..1, v t * (deriv (mSq ∘ γ) t / (2 * mSq (γ t))) =
                    Complex.I / 2 * (Vol (γ 1) + Complex.I * CS (γ 1)) + K₀ ∧
                  ∃ (E : ℂ) (r : ℕ → ℂ) (J : ℕ → PowerSeries ℂ),
                    (∀ᶠ N : ℕ in atTop, FurtherTheory.IsRamifiedRoot S hη hσ vA vB μ ν γ v z
                      (u / N) (r N) (J N) ∧
                        IsContinuedFactor S η τ σ vA vB μ ν γ v E (u / N) (r N)) ∧
                    ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
                      (∃ k : ℕ, ∀ᶠ i in atTop, ∀ M : ℤ, M ≠ N i →
                        ((N i : ℝ) ^ k)⁻¹ ≤ ‖π * Complex.I / (u / N i) - M‖) →
                      HasAllOrderExpansion
                        (fun i => eval₂ (Int.castRingHom ℂ)
                          (Units.mk0 (Complex.exp (u / N i / 2)) (Complex.exp_ne_zero _))
                          (ofLink K (N i)))
                        (fun i => C (u / N i) * Bu u * r (N i)) (fun i => u / N i)
                        fun i => J (N i))) ↔
    ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.Link.IsHyperbolic K →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
        (_ : CompactSpace X) (_ : ConnectedSpace X) (mSq ℓ : X → ℂ) (c : X) (σ : X → X),
        IsInversion mSq ℓ σ ∧ Knot.IsGeometricCurve K mSq ℓ c ∧
        ((∀ a r, meromorphicOrderAt (logDeriv (mSq ∘ (chartAt ℂ a).symm)) (chartAt ℂ a a) = r →
            0 < r → r = 1 ∧ logDeriv (ℓ ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0) →
          (∃ (g : ℕ) (A B : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A B η τ) ∧
          ∀ (g : ℕ) (A₀ B₀ : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A₀ B₀ η τ →
            ∃ (A B : Fin g → ℝ → X) (S : EynardOrantin.SpectralCurve mSq ℓ A B)
              (κ : ℂ) (form : (h n : ℕ) → (Fin n → X) → ℂ) (vA vB : Fin g → ℝ → ℂ)
              (μ ν : Fin g → ℂ) (D : Determination mSq ℓ) (o : X) (Vol CS : X → ℝ) (K₀ : ℂ)
              (C Bu : ℂ → ℂ),
              IsPeriodData A B η τ ∧ HasSpecialGeometry κ ∧ IsRecursive S κ form ∧
              (∀ i t, ∀ p ∈ ({A i t, B i t} : Set X),
                mSq p * ℓ p ≠ 0 ∧ p ∉ S.ramification) ∧
              (∃ k : ℕ, 0 < k ∧ ∀ i, ∀ w ∈ ({(A i, vA i), (B i, vB i)} : Set ((ℝ → X) × (ℝ → ℂ))),
                ∃ s : ℤ, ∫ t in (0 : ℝ)..1,
                  w.2 t * (deriv (mSq ∘ w.1) t / (2 * mSq (w.1 t))) = 2 * π ^ 2 / k * s) ∧
              2 * π * Complex.I ∈ D.range ∧ D.point (2 * π * Complex.I) = c ∧ o ∈ S.ramification ∧
              D.IsAnalyticVolume K c Vol CS ∧
              (∀ᶠ a : ℝ in 𝓝 0, Vol (D.point (2 * π * Complex.I * (1 + a))) =
                (Hyperbolic.deformedVolume (Sing := K.carrier) a).toReal -
                  (Hyperbolic.deformedVolume (Sing := K.carrier) 0).toReal) ∧
              ∀ᶠ u in 𝓝[≠] (π * Complex.I), ∃ P : Set (ℝ → X),
                (∀ γ, γ ∈ P ↔ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ γ 0 = o ∧ γ 1 = D.point (2 * u) ∧
                  Set.InjOn γ unitInterval ∧ (∀ t ∈ Set.Ioc 0 1, γ t ∈ D.sheet) ∧
                  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, σ (γ s) ≠ γ t) ∧
                P.Nonempty ∧ ∀ γ ∈ P, ∃ v z : ℝ → ℂ, v 1 = D.logL (γ 1) ∧
                  ∫ t in (0 : ℝ)..1, v t * (deriv (mSq ∘ γ) t / (2 * mSq (γ t))) =
                    Complex.I / 2 * (Vol (γ 1) + Complex.I * CS (γ 1)) + K₀ ∧
                  ∃ (E : ℂ) (r : ℕ → ℂ) (J : ℕ → PowerSeries ℂ),
                    (∀ᶠ N : ℕ in atTop, IsKernelRoot S form η τ σ vA vB μ ν γ v z
                      (u / N) (r N) (J N) ∧
                        IsContinuedFactor S η τ σ vA vB μ ν γ v E (u / N) (r N)) ∧
                    ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
                      (∃ k : ℕ, ∀ᶠ i in atTop, ∀ M : ℤ, M ≠ N i →
                        ((N i : ℝ) ^ k)⁻¹ ≤ ‖π * Complex.I / (u / N i) - M‖) →
                      HasAllOrderExpansion
                        (fun i => eval₂ (Int.castRingHom ℂ)
                          (Units.mk0 (Complex.exp (u / N i / 2)) (Complex.exp_ne_zero _))
                          (ofLink K (N i)))
                        (fun i => C (u / N i) * Bu u * r (N i)) (fun i => u / N i)
                        fun i => J (N i)) := by
  constructor
  · intro h K hK
    obtain ⟨X, i1, i2, i3, i4, i5, mSq, ℓ, c, σ, hσ, hc, H⟩ := h K hK
    refine ⟨X, i1, i2, i3, i4, i5, mSq, ℓ, c, σ, hσ, hc, fun hram => ⟨(H hram).1,
      fun g A₀ B₀ η τ h0 => ?_⟩⟩
    obtain ⟨A, B, S, hη, vA, vB, μ, ν, D, o, Vol, CS, K₀, C, Bu, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      (H hram).2 g A₀ B₀ η τ h0
    refine ⟨A, B, S, _, _, vA, vB, μ, ν, D, o, Vol, CS, K₀, C, Bu, hη,
      hasSpecialGeometry_iff.2 rfl, isRecursive S _, h1, h2, h3, h4, h5, h6, h7, h8.mono ?_⟩
    rintro u ⟨P, hP, hP0, hPγ⟩
    refine ⟨P, hP, hP0, fun γ hγ => ?_⟩
    obtain ⟨v, z, hv, hact, E, r, J, hJ, hexp⟩ := hPγ γ hγ
    exact ⟨v, z, hv, hact, E, r, J, hJ.mono fun N hN => ⟨(isRamifiedRoot_iff_isKernelRoot
      (isRecursive S _) hη (fun i t => (h1 i t _ (Or.inr rfl)).2) hσ
      (((hP γ).1 hγ).2.1 ▸ h5)).1 hN.1, hN.2⟩, hexp⟩
  · intro h K hK
    obtain ⟨X, i1, i2, i3, i4, i5, mSq, ℓ, c, σ, hσ, hc, H⟩ := h K hK
    refine ⟨X, i1, i2, i3, i4, i5, mSq, ℓ, c, σ, hσ, hc, fun hram => ⟨(H hram).1,
      fun g A₀ B₀ η τ h0 => ?_⟩⟩
    obtain ⟨A, B, S, κ, form, vA, vB, μ, ν, D, o, Vol, CS, K₀, C, Bu, hη, hκ, hform, h1, h2, h3,
      h4, h5, h6, h7, h8⟩ := (H hram).2 g A₀ B₀ η τ h0
    obtain rfl := hasSpecialGeometry_iff.1 hκ
    refine ⟨A, B, S, hη, vA, vB, μ, ν, D, o, Vol, CS, K₀, C, Bu, h1, h2, h3, h4, h5, h6, h7,
      h8.mono ?_⟩
    rintro u ⟨P, hP, hP0, hPγ⟩
    refine ⟨P, hP, hP0, fun γ hγ => ?_⟩
    obtain ⟨v, z, hv, hact, E, r, J, hJ, hexp⟩ := hPγ γ hγ
    exact ⟨v, z, hv, hact, E, r, J, hJ.mono fun N hN => ⟨(isRamifiedRoot_iff_isKernelRoot
      hform hη (fun i t => (h1 i t _ (Or.inr rfl)).2) hσ (((hP γ).1 hγ).2.1 ▸ h5)).2 hN.1, hN.2⟩,
      hexp⟩

end RefinedNotions.TopologicalRecursion

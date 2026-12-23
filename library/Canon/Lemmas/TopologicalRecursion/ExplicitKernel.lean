/-
The explicit formula for the non-perturbative kernels.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel
import Canon.Lemmas.TopologicalRecursion.ChainOperator

/-!
# The explicit formula for the non-perturbative kernels

The kernel `ψ^[n|n](p₁, o₁; …; pₙ, oₙ)` is the quotient of the partition functions of two curves.
Borot and Eynard write it as the product of an exponential, of prime forms and of a quotient of
theta functions to which a series of differential operators is applied.

## Main results

* `TopologicalRecursion.nonperturbativeKernel_eq_explicit`: this formula.
-/

noncomputable section

open FurtherTheory PowerSeries RiemannSurface
open scoped Manifold Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g n : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {vA vB : Fin g → ℝ → ℂ} {γ : Fin n → ℝ → X} {v : Fin n → ℝ → ℂ}

/-- **The explicit formula.**  Let `ψ^[n|n](p₁, o₁; …; pₙ, oₙ) = L K` be the kernel at `ħ`, with its
leading number `L` and its series `K`.  If the theta function `ϑ` does not vanish at `ζ` and at
`ζ + a`, then `L K = exp (ħ⁻¹ ∑ ∫ v du) · E · {N} ϑ(ζ + a) / {N₀} ϑ(ζ)`, with the integrals over the
paths from `o_k` to `p_k`.  Here `a` are the integrals of the holomorphic forms `da_j`, and the
factor `E` is made of prime forms.  The operators `N` and `N₀` are exponentials of the integrals of
the forms of the topological recursion, for `N` over the chain `∑ γ k + ∑ (∇_j / 2πi) B j` and for
`N₀` over the chain `∑ (∇_j / 2πi) B j`. -/
theorem nonperturbativeKernel_eq_explicit (S : EynardOrantin.SpectralCurve x ℓ A B)
    (hη : IsPeriodData A B η τ) (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin g → ℂ) (ħ : ℂ)
    {action : (ℝ → X) → (ℝ → ℂ) → ℂ}
    (haction : ∀ γ v, action γ v = ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) {ζ a : Fin g → ℂ}
    (hζ : ζ = thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ)
    (ha : ∀ i, a i = ∑ k, integralAlong (η i) (γ k))
    {N : ∀ k : ℕ, (Fin k → ℝ → X) → PowerSeries (MvPolynomial (Fin g) ℂ)}
    (hN : ∀ k Γ, N k Γ = (exp (MvPolynomial (Fin g) ℂ)).subst (mk fun χ => if χ = 0 then 0 else
      (-1) ^ χ * ∑ h ∈ Finset.range ((χ + 3) / 2), ∑ e : Fin (χ + 2 - 2 * h) → Fin k ⊕ Fin g,
        MvPolynomial.C (iteratedIntegral _ (Sum.elim Γ B ∘ e) (S.form h _) /
          (χ + 2 - 2 * h).factorial) * ∏ i, Sum.elim 1 MvPolynomial.X (e i))) :
    ∃ D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ,
      (∀ (d : ℕ) (j : Fin d → Fin g) (w : Fin g → ℂ), D (∏ i, MvPolynomial.X (j i)) w =
        (2 * π * Complex.I)⁻¹ ^ d * iteratedFDeriv ℂ d (thetaWithCharacteristic τ μ ν) w
          fun i => Pi.single (j i) 1) ∧
      (thetaWithCharacteristic τ μ ν ζ ≠ 0 → thetaWithCharacteristic τ μ ν (ζ + a) ≠ 0 →
        C (nonperturbativeKernel S h hv μ ν ħ).1 * (nonperturbativeKernel S h hv μ ν ħ).2 =
          C (Complex.exp ((∑ k, action (γ k) (v k)) / ħ) * primeFactor S γ) *
            (mk fun χ => D (coeff χ (N n γ)) (ζ + a)) *
              (mk fun χ => D (coeff χ (N 0 ![])) ζ)⁻¹) := by
  obtain rfl : action = fun γ v => ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t := funext₂ haction
  obtain rfl : a = fun i => ∑ k, integralAlong (η i) (γ k) := funext ha
  obtain rfl := funext₂ hN
  subst hζ
  set action := fun (γ : ℝ → X) (v : ℝ → ℂ) => ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  set ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
  set a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
  set ϑ := thetaWithCharacteristic τ μ ν
  set K := nonperturbativeKernel S h hv μ ν ħ
  have hτ := (Marking.isSymm_and_posDef hη).2
  obtain ⟨D, hD, -⟩ := existsUnique_isThetaGradient hτ μ ν
  refine ⟨D, hD, fun h0 ha => ?_⟩
  have h1 (q : Fin g → ℂ) : PowerSeries.map (MvPolynomial.eval q)
      (chainOperator S iteratedIntegral γ) =
        evalNegHom (chainSeries S (Sum.elim (fun _ => 1) q) (Sum.elim γ B)) :=
    map_chainOperator S iteratedIntegral (fun _ => rfl) γ q
  have h2 (q : Fin g → ℂ) : PowerSeries.map (MvPolynomial.eval q)
      (chainOperator S iteratedIntegral ![]) = evalNegHom (chainSeries S q B) := by
    refine (map_chainOperator S iteratedIntegral (fun _ => rfl) ![] q).trans (congrArg _ ?_)
    refine Eq.trans ?_ (chainSeries_comp_equiv S q B (Equiv.emptySum (Fin 0) (Fin g)))
    refine Eq.trans (rfl : _ = chainSeries S (Sum.elim (fun _ : Fin 0 => 1) q) (Sum.elim ![] B)) ?_
    congr 1 <;> ext (i | i) <;> first | exact i.elim0 | rfl
  have hK : K = (Complex.exp ((∑ k, action (γ k) (v k)) / ħ) * primeFactor S γ * (ϑ (ζ + a) / ϑ ζ),
      thetaMean τ μ ν (ζ + a) (fun q => chainSeries S (Sum.elim (fun _ => 1) q) (Sum.elim γ B)) *
        (thetaMean τ μ ν ζ fun q => chainSeries S q B)⁻¹) :=
    nonperturbativeKernel_eq S μ ν ħ h hv hη
  change _ = C _ * (mk fun χ => D (coeff χ (chainOperator S iteratedIntegral γ)) (ζ + a)) *
    (mk fun χ => D (coeff χ (chainOperator S iteratedIntegral ![])) ζ)⁻¹
  rw [hK, thetaMean_eq hτ hD _ h1, thetaMean_eq hτ hD _ h2, PowerSeries.mul_inv_rev,
    PowerSeries.C_inv, inv_inv]
  have h3 : C (ϑ (ζ + a) / ϑ ζ) * (C (ϑ (ζ + a))⁻¹ * C (ϑ ζ)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_one C]
    congr 1
    field_simp
  rw [map_mul]
  linear_combination C (Complex.exp ((∑ k, action (γ k) (v k)) / ħ) * primeFactor S γ) *
    (mk fun χ => D (coeff χ (chainOperator S iteratedIntegral γ)) (ζ + a)) *
      (mk fun χ => D (coeff χ (chainOperator S iteratedIntegral ![])) ζ)⁻¹ * h3

end TopologicalRecursion

end

/-
Free generation in the vocabulary of the stable classification.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Evaluation
import Canon.Lemmas.StableMappingClass.Recon.Gysin.FreeGeneration

/-!
# Independence and generation from free generation

For classes of degree twice their weights free generation in degree `2 i` says that the values of
the polynomials of weight `i` are independent and give every class, and in an odd degree it says
that the cohomology vanishes.

## Main results

* `StableMappingClass.Recon.isInjectiveUpTo_of_isFreelyGeneratedAt`,
  `StableMappingClass.Recon.isGeneratedAt_of_isFreelyGeneratedAt`.
* `StableMappingClass.Recon.eq_zero_of_isFreelyGeneratedAt_of_odd`.
-/

open DirectSum AlgebraicTopology StableMappingClass.Moduli MvPolynomial

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] {σ : Type*} {w : σ → ℕ} {wt : σ → ℕ}
  {hwt : ∀ i, Even (wt i)} {v : ∀ i, singularCohomologyB ℂ X ℂ (wt i)}
  {Φ : MvPolynomial σ ℂ →ₐ[ℂ] ComplexCohomology X}

/-- Doubled weights of a homogeneous polynomial. -/
theorem isWeightedHomogeneous_double (hw : ∀ i, wt i = 2 * w i) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous w P j) : IsWeightedHomogeneous wt P (2 * j) := fun d hd => by
  rw [← hP hd, funext hw, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun i _ => by simp only [smul_eq_mul]; ring

/-- Halved weights of a homogeneous polynomial. -/
theorem isWeightedHomogeneous_half (hw : ∀ i, wt i = 2 * w i) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P (2 * j)) : IsWeightedHomogeneous w P j := fun d hd => by
  have h := hP hd
  rw [funext hw, Finsupp.weight_apply] at h
  rw [Finsupp.weight_apply]
  refine Nat.eq_of_mul_eq_mul_left two_pos (Eq.trans ?_ h)
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun i _ => by simp only [smul_eq_mul]; ring

/-- An evaluation with the same values at the variables. -/
theorem eq_evenEval (hΦ : ∀ i, Φ (MvPolynomial.X i) = ComplexCohomology.of (wt i) (v i)) :
    Φ = evenEval ℂ wt hwt v :=
  MvPolynomial.algHom_ext fun i => (hΦ i).trans (evenEval_X ℂ wt hwt i).symm

/-- Free generation gives independence of the values. -/
theorem isInjectiveUpTo_of_isFreelyGeneratedAt (hw : ∀ i, wt i = 2 * w i)
    (hΦ : ∀ i, Φ (MvPolynomial.X i) = ComplexCohomology.of (wt i) (v i)) {j : ℕ}
    (h : ∀ i ≤ j, IsFreelyGeneratedAt ℂ wt hwt v (2 * i)) : IsInjectiveUpTo w Φ j := by
  classical
  intro i hi P hP h0
  have h1 := (h i hi).component_eq_zero (P := P) (by
    rw [← eq_evenEval hΦ, h0]
    rfl)
  rwa [weightedHomogeneousComponent_of_mem (n := 2 * i) (isWeightedHomogeneous_double hw hP),
    if_pos rfl] at h1

/-- Free generation gives generation by the values. -/
theorem isGeneratedAt_of_isFreelyGeneratedAt (hw : ∀ i, wt i = 2 * w i)
    (hΦ : ∀ i, Φ (MvPolynomial.X i) = ComplexCohomology.of (wt i) (v i)) {i : ℕ}
    (h : IsFreelyGeneratedAt ℂ wt hwt v (2 * i)) : IsGeneratedAt w Φ i := by
  rintro x ⟨a, rfl⟩
  obtain ⟨P, rfl⟩ := h.2 a
  refine ⟨P.1, isWeightedHomogeneous_half hw P.2, ?_⟩
  rw [eq_evenEval (hwt := hwt) hΦ, evenEval_eq_of ℂ wt hwt P.2]
  rfl

/-- Free generation in an odd degree makes the classes of that degree vanish. -/
theorem eq_zero_of_isFreelyGeneratedAt_of_odd {n : ℕ} (hn : Odd n)
    (h : IsFreelyGeneratedAt ℂ wt hwt v n) (a : singularCohomologyB ℂ X ℂ n) : a = 0 := by
  obtain ⟨P, rfl⟩ := h.2 a
  have hP : P.1 = 0 := by
    ext d
    rw [MvPolynomial.coeff_zero]
    by_contra hd
    refine (Nat.not_even_iff_odd.2 hn) ?_
    rw [← P.2 hd, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.even_sum _ fun i _ => (hwt i).mul_left (d i)
  change evenEval ℂ wt hwt v P.1 n = 0
  rw [hP, map_zero]
  rfl

end StableMappingClass.Recon

/-
Variables of polynomials in kappa and psi on smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Facts

/-!
# Variables on smooth curves

Substitutions that keep the weights keep weighted homogeneity, and the value of a variable on the
smooth curves is the restriction of its class.

## Main results

* `StableMappingClass.Recon.isWeightedHomogeneous_bind₁`,
  `StableMappingClass.Recon.isWeightedHomogeneous_rename`: substitution keeps weights.
* `StableMappingClass.Recon.tautClass_inl`, `StableMappingClass.Recon.smoothEval_var`: the values
  at the variables.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial

noncomputable section

namespace StableMappingClass.Recon

/-- A homogeneous substitution keeps weighted homogeneity. -/
theorem isWeightedHomogeneous_bind₁ {σ τ : Type*} {w : σ → ℕ} {w' : τ → ℕ}
    {f : σ → MvPolynomial τ ℂ} (hf : ∀ i, IsWeightedHomogeneous w' (f i) (w i)) {j : ℕ}
    {P : MvPolynomial σ ℂ} (hP : IsWeightedHomogeneous w P j) :
    IsWeightedHomogeneous w' (bind₁ f P) j := by
  classical
  rw [P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← hP (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]
  have h := (isWeightedHomogeneous_C w' (coeff d P)).mul
    (IsWeightedHomogeneous.prod d.support (fun i => f i ^ d i) (fun i => d i • w i)
      fun i _ => (hf i).pow (d i))
  simpa using h

/-- A renaming that keeps the weights keeps weighted homogeneity. -/
theorem isWeightedHomogeneous_rename {σ τ : Type*} {w : σ → ℕ} {w' : τ → ℕ} {f : σ → τ}
    (hf : ∀ i, w' (f i) = w i) {j : ℕ} {P : MvPolynomial σ ℂ}
    (hP : IsWeightedHomogeneous w P j) : IsWeightedHomogeneous w' (rename f P) j := by
  rw [show rename f P = bind₁ (X ∘ f) P from
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by simp) P]
  exact isWeightedHomogeneous_bind₁ (fun i => hf i ▸ isWeightedHomogeneous_X ℂ w' (f i)) hP

variable {M : ModuliIntersectionData.{1}}

/-- The variable of `κ_{i+1}` stands for that class. -/
theorem tautClass_inl (H : IntersectionFacts M) (g m i : ℕ) :
    tautClass M g m (Sum.inl i) = kappaClass M (i + 1) g m :=
  ((isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul (i + 1) g m
    ).degreePart_eq _).trans (if_pos rfl)

/-- The values at the variables. -/
theorem smoothEval_var (g m : ℕ) (s : ℕ ⊕ Fin m) :
    smoothEval M g m (X s) =
      ComplexCohomology.pullback (smoothInclusion M g m) (tautClass M g m s) := by
  rw [smoothEval, AlgHom.comp_apply, tautEval, evenAeval_X]

end StableMappingClass.Recon

import Canon.Lemmas.MatrixFactorization.DirectSumFunctor
import Canon.Lemmas.MatrixFactorization.Glue
import Canon.Lemmas.MatrixFactorization.GlueIso
import Canon.Lemmas.MatrixFactorization.RestrictComp

/-!
# The gluing formula for complexes of factorizations over a pushout of variable sets

Let the variables `ι` be the pushout of local variables `ν` and outside variables `lam` over
interface variables `μ`.  For a complex `X₁` of graded factorizations over the local variables,
whose potential lies in the interface variables, and a complex `X₀` over the outside variables,
the tensor product over all variables of the two renamed complexes, seen over boundary variables
among the outside variables, is the gluing (`MatrixFactorization.glueComplex`) to `X₀` of the
complex `X₁` seen over the interface variables.  Term by term this is the projection formula
over the pushout (`MatrixFactorization.glueIso`); the tensor product of complexes passes through
the restriction because restriction preserves direct sums, and the restriction to the boundary
variables is taken in two stages.

## Main results

* `MatrixFactorization.nonempty_iso_ofEqFunctor_restrictFunctor_comp`: restriction in two
  stages, for potentials equal to the renamed ones.
* `MatrixFactorization.complexEquiv_glueComplex_of_pushout`: the gluing formula.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

/-- Restriction of the variables in two stages, for factorizations of potentials that are equal
to the renamed potentials. -/
theorem nonempty_iso_ofEqFunctor_restrictFunctor_comp {lam : Type} (g : lam → ι)
    (hg : Function.Injective g) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
    {v : MvPolynomial ι ℚ} {u : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ}
    (h : v = MvPolynomial.rename g u) (hB : u = MvPolynomial.rename f₀ w)
    (hA : v = MvPolynomial.rename (g ∘ f₀) w) :
    Nonempty (ofEqFunctor hA ⋙ restrictFunctor (g ∘ f₀) (hg.comp hf₀) n w ≅
      (ofEqFunctor h ⋙ restrictFunctor g hg n u) ⋙
        ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w) := by
  subst hB
  subst h
  exact nonempty_iso_restrictFunctor_comp g hg f₀ hf₀ w

/-- Restriction of the variables of a complex in two stages. -/
theorem complexEquiv_ofEq_restrict_comp {lam : Type} {g : lam → ι}
    (hg : Function.Injective g) {f₀ : κ → lam} (hf₀ : Function.Injective f₀)
    {v : MvPolynomial ι ℚ} {u : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ}
    (h : v = MvPolynomial.rename g u) (hB : u = MvPolynomial.rename f₀ w)
    (hA : v = MvPolynomial.rename (g ∘ f₀) w)
    (Z : CochainComplex (GradedFactorization ι n v) ℤ) :
    ComplexEquiv
      (((ofEqFunctor hA ⋙ restrictFunctor (g ∘ f₀) (hg.comp hf₀) n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z)
      (((ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((ofEqFunctor h ⋙ restrictFunctor g hg n u).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Z)) := by
  obtain ⟨e⟩ := nonempty_iso_ofEqFunctor_restrictFunctor_comp (n := n) g hg f₀ hf₀ h hB hA
  exact ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app Z)

/-- **The gluing formula for complexes of factorizations.**  Let the variables `ι` be the
pushout of the local variables `ν` and the outside variables `lam` over the interface variables
`μ`.  For a complex `X₁` over the local variables whose potential lies in the interface
variables and a complex `X₀` over the outside variables, the tensor product over all variables
of the two renamed complexes, seen over boundary variables `κ` among the outside variables, is
the gluing to `X₀` of the complex `X₁` seen over the interface variables. -/
theorem complexEquiv_glueComplex_of_pushout {ν μ lam : Type} (jν : μ → ν) (iν : ν → ι)
    (g : lam → ι) (k : μ → lam) (f₀ : κ → lam) (hjν : Function.Injective jν)
    (hiν : Function.Injective iν) (hg : Function.Injective g) (hf₀ : Function.Injective f₀)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν)
    {u₁ : MvPolynomial ν ℚ} {u₀ : MvPolynomial lam ℚ} {w₁ : MvPolynomial μ ℚ}
    {w : MvPolynomial κ ℚ} (X₁ : CochainComplex (GradedFactorization ν n u₁) ℤ)
    (X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ)
    (hu₁ : u₁ = MvPolynomial.rename jν w₁)
    (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
    (hA : MvPolynomial.rename iν u₁ + MvPolynomial.rename g u₀ =
      MvPolynomial.rename (g ∘ f₀) w) :
    ComplexEquiv
      (((ofEqFunctor hA ⋙ restrictFunctor (g ∘ f₀) (hg.comp hf₀) n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (tensorComplex
            (((renameFunctor iν n u₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X₁)
            (((renameFunctor g n u₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj X₀)))
      (glueComplex k f₀ hf₀ X₀ hB
        (((ofEqFunctor hu₁ ⋙ restrictFunctor jν hjν n w₁).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X₁)) := by
  subst hu₁
  have h : MvPolynomial.rename iν (MvPolynomial.rename jν w₁) + MvPolynomial.rename g u₀ =
      MvPolynomial.rename g (MvPolynomial.rename k w₁ + u₀) := by
    rw [map_add, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    congr 2
    exact congrArg _ (funext hsq)
  -- the tensor product of the renamed complexes, seen over the outside variables
  obtain ⟨e₁⟩ := nonempty_iso_map_tensorComplex
    (ofEqFunctor h ⋙ restrictFunctor g hg n (MvPolynomial.rename k w₁ + u₀))
    ((preservesDirectSums_ofEqFunctor h).comp (preservesDirectSums_restrictFunctor g hg _))
    (((renameFunctor iν n _).mapHomologicalComplex (ComplexShape.up ℤ)).obj X₁)
    (((renameFunctor g n u₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj X₀)
    (((renameFunctor k n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((restrictFunctor jν hjν n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X₁))
    X₀
    (fun i j => glueIso jν iν g k hjν hiν hg hsq hcov hint h (X₁.X i) (X₀.X j))
    (fun i j => glueIso_hom_naturality_left jν iν g k hjν hiν hg hsq hcov hint h
      (X₁.d i (i + 1)) (X₀.X j))
    (fun i j => glueIso_hom_naturality_right jν iν g k hjν hiν hg hsq hcov hint h
      (X₁.X i) (X₀.d j (j + 1)))
  -- restriction in two stages
  refine (complexEquiv_ofEq_restrict_comp hg hf₀ h hB hA _).trans ?_
  unfold glueComplex
  exact ComplexEquiv.ofEq_restrict hf₀ hB (ComplexEquiv.of_iso e₁)

end MatrixFactorization

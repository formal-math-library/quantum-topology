/-
The cochain homotopy of a homotopy of maps is the transpose of its prism operator.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Links2.Proofs.SingularHomology.Prism
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains

/-!
# The prism operator on cochains modulo two

A homotopy of maps from `X` to `Y` gives an operator from the singular cochains of `Y` to those of
`X`, of degree minus one: the value on a singular simplex of `X` is the value of the cochain on the
prism over this simplex, carried to `Y` by the homotopy. In the proofs
(`Canon.ModTwoCochain.homotopyCochain`) the coefficients are the integers modulo two, the homotopy
is a map on `X × ℝ`, and the prism is cut into straight simplices. The operator is the transpose of
the prism operator `Published2.SingularHomology.prismOperator`.

## Main results

* `Published3.Links.homotopyCochain_eq_prismOperator`: the two operators are transposed to each
  other.
-/

open CategoryTheory Simplicial AlgebraicTopology Published2.Links.SingularHomology

namespace Published3.Links

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The **cochain homotopy** of a homotopy `F`, with values modulo two, is the transpose of the
**prism operator** of `F`: its value at a cochain `c` and a singular simplex `τ` is the value of `c`
on the chain `P τ`. Here `H` is any extension of `F` to all real times. -/
theorem homotopyCochain_eq_prismOperator {f g : C(X, Y)} (F : f.Homotopy g) (H : C(X × ℝ, Y))
    (hH : ∀ (t : unitInterval) (x : X), H (x, t) = F (t, x))
    (c : Canon.ModTwoCochain.Cochain Y (n + 1)) (τ : Canon.SingularSimplex X n) :
    Canon.ModTwoCochain.homotopyCochain H c τ =
      Finsupp.linearCombination ℤ (fun σ ↦ c (SingularSimplex.toMap σ))
        (Published2.SingularHomology.prismOperator ℤ F n
          (Finsupp.single (SingularSimplex.ofMap τ) (1 : ℤ))) := by
  -- the value of `c` is a linear map on chains
  suffices h : ∀ L : OverChains Y ℤ (n + 1) →ₗ[ℤ] ZMod 2, (∀ σ, L (overSimplex ℤ σ) = c σ) →
      Canon.ModTwoCochain.homotopyCochain H c τ =
        L (Published2.SingularHomology.prismOperator ℤ F n (overSimplex ℤ τ)) from
    h (Finsupp.linearCombination ℤ fun σ ↦ c (SingularSimplex.toMap σ)) fun σ ↦
      (Finsupp.linearCombination_single ℤ _ _).trans (by rw [one_smul]; rfl)
  intro L hL
  rw [prismOperator_overSimplex, map_sum, Canon.ModTwoCochain.homotopyCochain,
    Canon.prismChain_toChain, Canon.FiniteGauge.prismSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul, Canon.pushChain_toChain, Canon.evalChain_toChain, map_smul, hL]
  refine congrArg (((-1 : ℤ) ^ (i : ℕ)) • c ·) (ContinuousMap.ext fun t ↦ ?_)
  exact (congrArg H ((prismSimplex_apply 1 τ i t).trans (by rw [mul_one]; rfl))).trans (hH _ _)

end Published3.Links

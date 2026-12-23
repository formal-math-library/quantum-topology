/-
Completeness of the decorations by centres.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PlainCrossing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GlueRules
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Restricts

/-!
# Decorations by centres are complete

Connected pieces have centres; where every admissible real class has data any centres compare
along fillings along slopes and along linear gluings, so plain crossings can be decorated.

## Main results

* `SeibergWitten.TorsionSide.Comparison.ofDegree_isComplete`
-/

open Module

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **The decorations by centres are complete** where every admissible real class has data and
fillings along slopes and linear gluings have signs. -/
theorem ofDegree_isComplete
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, fillSign f σ)
    (hsignGlue : ∀ {E₁ E₂ M : TorusManifold} (g : TorusGluing E₁ E₂ M), g.IsLinear →
      ∃ σ : ℤˣ, glueSign g σ) :
    (ofDegree fillSign glueSign).IsComplete where
  nonempty_base E hE :=
    let ⟨m, hm⟩ := E.exists_isCentre
    ⟨⟨m, hE, hm⟩⟩
  exists_fill b b' f hf := exists_isFillComparison
    (TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex) hsign f hf b b'
  exists_glue b₁ b₂ b g hg := exists_isGlueComparison hex g hg (hsignGlue g hg) b₁ b₂ b

end SeibergWitten.TorsionSide.Comparison

end

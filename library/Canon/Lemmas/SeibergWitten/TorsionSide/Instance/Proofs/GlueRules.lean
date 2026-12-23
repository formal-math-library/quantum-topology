/-
The rules of the decorations by centres along gluings, from the existence of data and of signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CentreEven
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GlueCentre

/-!
# The rules of decorations by centres along gluings

Where every admissible real class has data, linear gluings of connected pieces carry centres to
centres.  With signs for these gluings the decorations by centres of two factors and of the glued
piece always compare, and a decoration of one factor extends to the other factor and to the glued
piece.

## Main results

* `SeibergWitten.TorsionSide.Comparison.isCentre_inclH_add_of_exists_data`: gluings.
* `SeibergWitten.TorsionSide.Comparison.exists_isGlueComparison`: comparisons along gluings.
* `SeibergWitten.TorsionSide.Comparison.exists_base_isGlueComparison`: extension along gluings.
-/

open Module

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
    ∀ x : Fin (finrank ℤ P.H) → ℝ,
      (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
        ∃ d : P.Data P.basisH, d.periods = x)
include hex

/-- **Linear gluings carry centres to centres.** -/
theorem isCentre_inclH_add_of_exists_data {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)
    (hf : f.IsLinear) [ConnectedSpace E₁.carrier] [ConnectedSpace E₂.carrier]
    [ConnectedSpace M.carrier] {m₁ : E₁.H} {m₂ : E₂.H} (h₁ : E₁.IsCentre m₁)
    (h₂ : E₂.IsCentre m₂) : M.IsCentre (f.inclH₁ m₁ + f.inclH₂ m₂) :=
  f.isCentre_inclH_add hf h₁ h₂
    (fun _ hm => TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex E₁ _ _ ‹_› hm h₁)
    fun _ hm => TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex E₂ _ _ ‹_› hm h₂

/-- **Decorations by centres compare along linear gluings.** -/
theorem exists_isGlueComparison {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)
    (hf : f.IsLinear) (hsign : ∃ σ : ℤˣ, glueSign f σ)
    (b₁ : (ofDegree fillSign glueSign).Base E₁) (b₂ : (ofDegree fillSign glueSign).Base E₂)
    (b : (ofDegree fillSign glueSign).Base M) :
    ∃ (s : M.H) (σ : ℤˣ), (ofDegree fillSign glueSign).IsGlueComparison b₁ b₂ b f s σ := by
  obtain ⟨m₁, hE₁, h₁⟩ := b₁
  obtain ⟨m₂, hE₂, h₂⟩ := b₂
  obtain ⟨m, hM, h⟩ := b
  obtain ⟨σ, hσ⟩ := hsign
  obtain ⟨s, hs⟩ := TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex M m _ hM h
    (isCentre_inclH_add_of_exists_data hex f hf h₁ h₂)
  exact ⟨s, σ, hs.symm, hσ⟩

/-- **Decorations by centres extend along linear gluings**: given one factor's decoration, the
other factor and the glued piece have decorations that compare with it. -/
theorem exists_base_isGlueComparison
    (hsign : ∀ {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M), f.IsLinear →
      ∃ σ : ℤˣ, glueSign f σ)
    {E P M : TorusManifold} [ConnectedSpace P.carrier] [ConnectedSpace M.carrier]
    (f : TorusGluing E P M) (hf : f.IsLinear) (b : (ofDegree fillSign glueSign).Base E) :
    ∃ (b₂ : (ofDegree fillSign glueSign).Base P) (bM : (ofDegree fillSign glueSign).Base M)
      (s : M.H) (σ : ℤˣ), (ofDegree fillSign glueSign).IsGlueComparison b b₂ bM f s σ := by
  obtain ⟨m, hE, hm⟩ := b
  obtain ⟨m₂, h₂⟩ := P.exists_isCentre
  obtain ⟨σ, hσ⟩ := hsign f hf
  exact ⟨⟨m₂, ‹_›, h₂⟩, ⟨_, ‹_›, isCentre_inclH_add_of_exists_data hex f hf hm h₂⟩, 0, σ,
    by simp, hσ⟩

end SeibergWitten.TorsionSide.Comparison

end

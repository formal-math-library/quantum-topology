/-
The rules of the decorations by centres, from the existence of data and of signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CentreEven
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.FillCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Fillable
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Restricts

/-!
# The rules of decorations by centres

Connected pieces have centres, and where every admissible real class has data they differ by
even classes and fillings along slopes carry them to centres.  With signs for those fillings the
decorations by centres are found backwards along fillings and every decorated piece with ends is
fillable.

## Main results

* `SeibergWitten.TorsionSide.Comparison.isCentre_inclH_add_core_of_exists_data`: fillings.
* `SeibergWitten.TorsionSide.Comparison.ofDegree_restricts_of_exists_data`: restriction.
* `SeibergWitten.TorsionSide.Comparison.ofDegree_fillable_of_exists_data`: fillable pieces.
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

/-- **Fillings along slopes carry centres, with the class of the core, to centres.** -/
theorem isCentre_inclH_add_core_of_exists_data {E M : TorusManifold} (f : TorusFilling E M)
    (m : E.H) (hf : f.IsSlopeStandard) (_hE : ConnectedSpace E.carrier) (hm : E.IsCentre m) :
    M.IsCentre (f.inclH m + f.core) :=
  f.isCentre_inclH_add_core hf hm fun m' hm' =>
    TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex E m' m inferInstance hm' hm

/-- **Decorations by centres are found backwards along fillings.** -/
theorem ofDegree_restricts_of_exists_data
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, fillSign f σ) :
    (ofDegree fillSign glueSign).Restricts :=
  ofDegree_restricts (TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex) hsign

/-- **Decorated pieces with ends are fillable.** -/
theorem ofDegree_fillable_of_exists_data
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, fillSign f σ)
    (P : (ofDegree fillSign glueSign).Piece) (α : P.manifold.H →+ ℤ)
    (hα : P.manifold.IsAdmissible α) (hends : 0 < P.manifold.numEnds) :
    ∃ (M : (ofDegree fillSign glueSign).Piece) (f : (ofDegree fillSign glueSign).Fill P M)
      (β : M.manifold.H →+ ℤ), β.comp f.filling.inclH = α ∧ β f.filling.core ≠ 0 :=
  ofDegree_fillable (TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex) hsign P α hα hends

end SeibergWitten.TorsionSide.Comparison

end

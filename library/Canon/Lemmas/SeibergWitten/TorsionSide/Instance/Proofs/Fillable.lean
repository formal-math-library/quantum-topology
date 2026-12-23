/-
Pieces with ends have fillings which a class survives.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.FillCentre

/-!
# Fillings of decorated pieces

An admissible class of a decorated piece with ends comes from a filling along the slope on which
it vanishes.  Where centres differ by even classes such fillings carry centres to centres, so
when they also have signs the filled manifold is again a decorated piece.

## Main results

* `SeibergWitten.TorsionSide.Comparison.ofDegree_fillable`
-/

open scoped Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

namespace Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **Decorated pieces are fillable**: an admissible class of a piece with ends comes from a
filling to a piece, where it is non-zero on the core. -/
theorem ofDegree_fillable
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, fillSign f σ)
    (P : (ofDegree fillSign glueSign).Piece) (α : P.manifold.H →+ ℤ)
    (hα : P.manifold.IsAdmissible α) (hends : 0 < P.manifold.numEnds) :
    ∃ (M : (ofDegree fillSign glueSign).Piece) (f : (ofDegree fillSign glueSign).Fill P M)
      (β : M.manifold.H →+ ℤ), β.comp f.filling.inclH = α ∧ β f.filling.core ≠ 0 := by
  obtain ⟨M, f, β, -, hstd, hcomp, hcore⟩ :=
    P.manifold.exists_filling_apply_core_ne_zero ⟨0, hends⟩ α (hα.2 _)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.manifold.carrier
  have : ConnectedSpace P.manifold.carrier := P.base.2.1
  have : PathConnectedSpace P.manifold.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := f.pathConnectedSpace
  obtain ⟨σ, hσ⟩ := hsign f hstd
  refine ⟨⟨M, f.inclH P.base.1 + f.core, inferInstance, f.isCentre_inclH_add_core hstd P.base.2.2
      fun m' hm' => heven _ m' _ inferInstance hm' P.base.2.2⟩,
    ⟨f, 0, σ, ?_, hσ⟩, β, hcomp, hcore⟩
  simp

end Comparison

end SeibergWitten.TorsionSide

end

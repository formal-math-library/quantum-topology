import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Product sheets

A product sheet is a disc that crosses the sutures twice, or an annulus off the sutures from `R₊`
to `R₋` with essential rims, whose class is not zero and whose rim is normal.

## Main definitions

* `Canon.Sutured.IsNullSheet`
* `Canon.Sutured.IsProductAnnulus`
* `Canon.Sutured.IsProductSheet`

## Main results

* `Canon.Sutured.IsProductSheet.meetsEdge`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The class of the map is zero on the piece. -/
def IsNullSheet (P : Piece N) (φ : N → ℂ) : Prop :=
  ∃ θ : N → ℝ, ContinuousOn θ P.side ∧ ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ x

/-- An annulus off the sutures from `R₊` to `R₋` with essential rims and a class that is not
zero. -/
def IsProductAnnulus (P : Piece N) (φ : N → ℂ) : Prop :=
  P.IsSheet φ ∧ IsConnected (P.sheet φ) ∧ ¬ IsNullSheet P φ ∧
    Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1) ∧ Disjoint (P.rim φ) P.sutures ∧
    (P.rim φ ∩ P.rPlus).Nonempty ∧ (P.rim φ ∩ P.rMinus).Nonempty ∧
    ∀ x ∈ P.rim φ, ¬ ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) P.side ∧ InjOn f (sphere 0 1) ∧
      f '' sphere 0 1 = connectedComponentIn (P.rim φ) x

/-- A product disc or a product annulus, with a normal rim and a class that is not zero. -/
def IsProductSheet (P : Piece N) (φ : N → ℂ) : Prop :=
  P.HasNormalRim φ ∧ (IsProductAnnulus P φ ∨ (P.IsSheet φ ∧ IsConnected (P.sheet φ) ∧
    ¬ IsNullSheet P φ ∧ Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1) ∧
    (P.rim φ ∩ P.sutures).ncard = 2))

/-- A product sheet meets the edge. -/
theorem IsProductSheet.meetsEdge {P : Piece N} {φ : N → ℂ} (h : IsProductSheet P φ) :
    P.MeetsEdge φ := by
  obtain ⟨hc, y, hy⟩ : IsPreconnected (P.sheet φ) ∧ (P.rim φ).Nonempty := by
    rcases h.2 with ⟨-, hc, -, -, -, ⟨y, hy, -⟩, -⟩ | ⟨-, hc, -, -, hcard⟩
    · exact ⟨hc.isPreconnected, y, hy⟩
    · exact ⟨hc.isPreconnected,
        (nonempty_of_ncard_ne_zero (hcard.trans_ne two_ne_zero)).mono inter_subset_left⟩
  exact fun x hx => ⟨y, hc.subset_connectedComponentIn hx subset_rfl ⟨hy.1.ge, hy.2⟩, hy.1⟩

end Canon.Sutured

end

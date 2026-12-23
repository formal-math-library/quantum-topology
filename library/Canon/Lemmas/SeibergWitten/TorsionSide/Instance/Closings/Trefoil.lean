/-
The trefoil among the closed braids of the geometric system.
-/
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Trefoil.Value
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings

/-!
# The trefoil among the closed braids

The third power of the crossing of two strands closes to the trefoil on the Clifford torus, so
its exterior, with any tube, is matched with that of the tube of the trefoil and its value
satisfies the equation of the trefoil.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.exists_trefoil_value`: the equation.
-/

open scoped Manifold ContDiff
open Knot GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure

attribute [local instance] TorusSystem.addCommGroupH Manifold.fact_finrank_euclideanSpace_succ

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}

/-- The equation, on whatever is matched with the exterior of a tube of the same knot. -/
private theorem exists_tube_value (hK : K.Restricts)
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M) (b₁ : K.Base Pants.piece) {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece Pants.piece b₁) Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L = Knot.torusKnot 3 2 (by decide)) :
    ∃ T : Tube L, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (_ : K.Base (linkPiece T (Manifold.sphereOrientation 3))) (M : TorusManifold)
        (F : EndMatching (linkPiece T (Manifold.sphereOrientation 3)) M), (∃ R, F.IsLinear R) →
        ∀ (b : K.Base M) (c : M.H →+ ℤ),
          c (TorusManifold.mapH F.map (T.pieceMeridian 0)) = 1 →
          ∃ (e' : ℤ) (ε' : ℤˣ), seriesAction (listDenominator [2, 3])
              (J.valueAlong (K.piece M b) c) =
            ⇑(single e' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff := by
  subst hL
  exact ⟨Trefoil.tube, Trefoil.preservesOrientation_tube, fun bV _ F hF b _ hc =>
    Trefoil.exists_seriesAction_valueAlong hK (hinv _ _) (hinv _ _) b₁ hbase bV F hF (hinv _ _)
      b hc⟩

/-- **The trefoil among the closed braids**: at every closure of the cube of the crossing of two
strands the value times `(t² - 1) (t³ - 1)` is a unit times `t⁶ - 1`. -/
theorem exists_trefoil_value (hK : K.Restricts)
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M) (b₁ : K.Base Pants.piece) {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece Pants.piece b₁) Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    {Γ : ClosingSigns (geometricSystem K)} (P : Decoration Γ)
    (C : BraidClosure ⟨2, σ (0 : Fin 1) ^ 3⟩) :
    ∃ (e' : ℤ) (ε' : ℤˣ), seriesAction (listDenominator [2, 3])
        (J.valueAlong (P.piece ⟨_, C⟩) (meridianClass ⟨_, C⟩)) =
      ⇑(single e' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨K₀, hcl, hK₀⟩ :=
    Braid.exists_isClosure_torusBraid 2 3 le_rfl (by norm_num) (by decide)
  obtain ⟨T, hT, hvalue⟩ := exists_tube_value hK hinv b₁ hbase hK₀
  rw [torusBraid_two, zpow_natCast] at hcl
  let C₀ : BraidClosure ⟨2, σ (0 : Fin 1) ^ 3⟩ := ⟨1, K₀, hcl, T, hT⟩
  obtain ⟨F, hF⟩ := exists_endMatching (d := ⟨_, C₀⟩) (d' := ⟨_, C⟩)
    (Braid.MarkovEquiv.refl _)
  refine hvalue (P.base ⟨_, C₀⟩) _ F (F.exists_isLinear_of_slope fun i => ?_) (P.base ⟨_, C⟩) _ ?_
  · obtain ⟨k, hk⟩ := hF.exists_torusMap_eq i
    exact ⟨1, 0, k, 1, by simp, hk⟩
  · show ((meridianClass ⟨_, C⟩).comp (TorusManifold.mapH F.map)) (T.pieceMeridian 0) = 1
    rw [hF.comp_meridianClass]
    exact meridianClass_pieceMeridian ⟨_, C₀⟩ (0 : Fin 1)

end SeibergWitten.TorsionSide.BraidClosure

end

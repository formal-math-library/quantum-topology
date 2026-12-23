import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.EigenvalueCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.Place
import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.Splitting
import Canon.Other.Proofs.Lemmas.CharacterVariety.SmoothModelPoint

/-!
# Sides of the Newton polygon give ideal points

A side of slope `p / q` of the Newton polygon of the A-polynomial gives an ideal point of a curve
of representations whose action on the tree is nontrivial and where, of the peripheral traces,
that of `μ ^ p * lam ^ q` is regular while that of `lam` or of `μ` has a pole.
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G] [Group.FG G] {μ lam : G} {A : ℂ[X][X]}

/-- A side of slope `p / q` of the Newton polygon of the A-polynomial gives an ideal point with a
nontrivial action at which the trace of `μ ^ p * lam ^ q` is regular and that of `lam` or `μ`
has a pole. -/
theorem exists_idealPoint_of_isNewtonSide (hA : IsAPolynomialOf μ lam A) {a b : ℤ × ℤ}
    (h : IsNewtonSide (exponentSupport A) a b) :
    ∃ p q : ℤ, IsCoprime p q ∧ HasSlope a b p q ∧
      ∃ (Q : Ideal (representationRing G)) (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField),
        IsIdealPoint Q y ∧
          BassSerreTree.IsNontrivialAction y (tautologicalRepresentation Q) ∧
          (tautologicalRepresentation Q (μ ^ p * lam ^ q)).1.trace ∈ y ∧
          ((tautologicalRepresentation Q lam).1.trace ∉ y ∨
            (tautologicalRepresentation Q μ).1.trace ∉ y) := by
  obtain ⟨p, q, hpq, K, _, _, O, l, m, hC, hl, hm, hAK, hunit, hnon⟩ :=
    exists_field_place_of_isNewtonSide h
  obtain ⟨Q, hQ, y, hy, hreg, hor⟩ :=
    exists_idealPoint_of_place hA O hC hl hm hAK hunit hnon
  refine ⟨p, q, hpq.2.1, hpq, Q, hQ, y, hy, ?_, hreg, hor⟩
  obtain ⟨g, hg⟩ : ∃ g, (tautologicalRepresentation Q g).1.trace ∉ y :=
    hor.elim (fun h => ⟨lam, h⟩) (fun h => ⟨μ, h⟩)
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible y
  exact fun v => ⟨g, fun hv => hg (BassSerreTree.trace_mem_of_fixes hπ hv)⟩

end Canon.CharacterVariety

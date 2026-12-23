/-
The closed manifold made of a solution and a tower, as the argument uses it.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Ambient
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# The closed model

A solution `V` of level `n.5` and a tower `W` on one boundary make a closed four-manifold in which
both are pieces that agree with it up to sign, whose second Betti number is at most the sum of
theirs and in which the top generators of the chains of the tower generate first homology.

## Main definitions

* `FarTopology.Rank.ClosedModel iV iW zV zW`: this manifold.

This file contains helper definitions only.
-/

open CategoryTheory AlgebraicTopology TopologicalFour.LTwo TopManifold

noncomputable section

namespace FarTopology.Rank

/-- A closed manifold `Y` in which `V` and `W` are pieces with disjoint interiors, agreeing with
its cycle up to sign, with no more second homology than the two; a loop that generates the
abelianised fundamental group of `W` stays outside the first rational derived term. -/
structure ClosedModel {M V W : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
    (iV : C(M, V)) (iW : C(M, W)) (zV : singularChain V 4) (zW : singularChain W 4) (Y : Type)
    [TopologicalSpace Y] where
  /-- The cycle of the closed manifold. -/
  z : singularChain Y 4
  /-- The copy of the solution. -/
  eV : C(V, Y)
  /-- The copy of the tower. -/
  eW : C(W, Y)
  /-- The sign of the solution. -/
  sV : ℤ
  /-- The sign of the tower. -/
  sW : ℤ
  /-- The space has charts to the Euclidean space of dimension four. -/
  exists_chart : ∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source
  /-- The cycle generates the local homology everywhere. -/
  isLocallyGenerating : IsLocallyGenerating z
  /-- The solution is a piece. -/
  isPiece_eV : IsPiece eV
  /-- The tower is a piece. -/
  isPiece_eW : IsPiece eW
  /-- The solution misses the interior of the tower. -/
  disjoint_eV : Disjoint (Set.range eV) (eW '' (boundary 4 W)ᶜ)
  /-- The tower misses the interior of the solution. -/
  disjoint_eW : Disjoint (Set.range eW) (eV '' (boundary 4 V)ᶜ)
  /-- The sign of the solution is a unit. -/
  sV_unit : sV = 1 ∨ sV = -1
  /-- The sign of the tower is a unit. -/
  sW_unit : sW = 1 ∨ sW = -1
  /-- The cycle of the solution agrees with that of the manifold. -/
  agrees_eV : Agrees eV sV zV z
  /-- The cycle of the tower agrees with that of the manifold. -/
  agrees_eW : Agrees eW sW zW z
  /-- The rank of the second homology is at most the sum of those of the two pieces. -/
  rank_homology : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) ≤
    ((Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of V)) +
    Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) : ℕ) : Cardinal)
  /-- A generating loop of the tower stays outside the first rational derived term. -/
  notLoopIn_one : ∀ β : C(Circle, W), Generates β → ¬ LoopIn 1 (eW.comp β)

end FarTopology.Rank

end

/-
Exchanges of states at the boundary are isotopic to exchanges of states off the wall.
-/
import Canon.Lemmas.Skein.Wall.ExchangeOff
import Canon.Lemmas.Skein.Wall.ExchangeParam
import Canon.Lemmas.Skein.Wall.HalfBallOff
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.VerticalPosition

/-!
# Exchanges of states off the wall, transverse

Let `W` be a wall curve of the surface `S`.  The three members of an exchange of states at the
boundary (`Skein.StatedTangle.IsStateExchange`) are isotopic to the members of an exchange of
states whose half-ball does not meet the wall `W × ℝ` and whose members are transverse to the
wall: `Skein.StatedTangle.exists_isStateExchangeOff`.

The proof is `Skein.StatedTangle.exists_isStateExchangeOff_of` applied to its four inputs:
isotopy of stated tangles is an equivalence relation (`Skein.KRel.isotopicB_equivalence`); the
half-ball is moved off the wall
(`Skein.StatedTangle.IsStateExchange.exists_isStateExchangeOff`); the first and the third member
have parametrisations which run along each other outside the half-ball
(`Skein.StatedTangle.exists_param_runsAlong_of_isStateExchange`); such parametrisations are put
in vertical position at the wall together, away from the half-ball
(`Skein.KRel.exists_isWallVertical_of_runsAlong`).
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace StatedTangle

open KRel

/-- **Exchanges of states at the boundary, off the wall.**  The three members of an exchange of
states are isotopic to the members of an exchange of states whose half-ball does not meet
`W × ℝ` and whose members are transverse to the wall over `W`. -/
theorem exists_isStateExchangeOff [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) (μ ν : ℤˣ) {T₁ T₂ T₃ : StatedSurfaceTangle I S}
    (h : IsStateExchange o μ ν T₁ T₂ T₃) :
    ∃ T₁' T₂' T₃' : StatedSurfaceTangle I S, IsStateExchangeOff o W μ ν T₁' T₂' T₃' ∧
      T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧
      T₁'.IsWallTransverse W ∧ T₂'.IsWallTransverse W ∧ T₃'.IsWallTransverse W :=
  exists_isStateExchangeOff_of o μ ν isotopicB_equivalence
    (fun h => IsStateExchange.exists_isStateExchangeOff o hW μ ν h)
    (fun h => exists_param_runsAlong_of_isStateExchange o hW μ ν h)
    (fun hp _ hQ hQW _ hBc hBQ hB hrun =>
      exists_isWallVertical_of_runsAlong hE o hW hp hQ hQW hBc hBQ hB hrun) h

end StatedTangle

end Skein

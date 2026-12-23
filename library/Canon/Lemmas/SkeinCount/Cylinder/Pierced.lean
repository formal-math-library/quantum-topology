/-
The discs of the standing cylinder when a further sheet of the four-chain crosses them.
-/
import Canon.Lemmas.SkeinCount.Cylinder.DiscFamily
import Canon.Lemmas.SkeinCount.Cylinder.Sheet

/-!
# Discs that cross the four-chain

The discs `z ↦ (z, a, b)` have the linking number `n` with the standing cylinder when the four-space
`{0} × ℂ²` is added to its chain with the weight `n`.

## Main definitions and results

* `SkeinsOnBranes.Cylinder.linkingNumber_pierced`: the linking number of the discs.
* `SkeinsOnBranes.Cylinder.piercedDiscs n`: the discs `z ↦ (z, x, 0)` as curves on this brane.
-/

noncomputable section

open Canon.Models.CayleyDisc
open scoped Manifold

namespace SkeinsOnBranes.Cylinder

variable (q : ℝ × ℝ)

theorem toFun_discAt : (discAt q).toFun = axisDisc q :=
  funext (discAt_apply q)

/-- A disc meets the chain in one point only. -/
theorem eq_piercing {p : Surface} {w : Chain ⊕ SkeinCount.Flat.Part}
    (hp : p ∈ (𝓡∂ 2).interior Surface)
    (h : (discAt q).toFun p = Sum.elim (chainMap 1) sheet w) :
    p = Disc.middle ∧ w = Sum.inr (piercing q) :=
  eq_of_axisDisc_eq q hp ((discAt_apply q p).symm.trans h)

/-- There it is transverse to the chain. -/
theorem piercedDeriv_bijective : Function.Bijective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4)
    𝓘(ℝ, Fin 3 → ℂ) (discAt q).toFun (Sum.elim (chainMap 1) sheet) Disc.middle
      (Sum.inr (piercing q))) := by
  rw [toFun_discAt]
  exact crossingDeriv_bijective q

/-- The discs leave the chain at their boundary. -/
theorem leavesChain_pierced (n : ℤ) (s : ℝ) :
    (discAt q).LeavesChain (pierced n).toBraneFamily s :=
  ⟨(leavesChain_discAt q s).1, fun p hp => ⟨fun w hw => by_contra fun h =>
    (pierced n).chainMap_notMem s w h (hw ▸ (leavesChain_discAt q s).1 hp),
    ((leavesChain_discAt q s).2 p hp).2⟩⟩

/-- **The linking number** of a disc with the cylinder, whose chain it crosses in the sheet of
weight `n`, is `n`. -/
theorem linkingNumber_pierced (n : ℤ) (s : ℝ) (j : ConnectedComponents space) :
    (discAt q).linkingNumber (pierced n) s = Finsupp.single j n := by
  classical
  rw [(leavesChain_pierced q n s).linkingNumber_eq, toFun_discAt]
  exact (finsum_crossings q (fun w e => Finsupp.single ((pierced n).chainComponent w)
    ((pierced n).chainWeight w * e)) fun w => by rw [mul_zero, Finsupp.single_zero]).trans
      (congrArg₂ Finsupp.single (Subsingleton.elim _ _) (mul_one n))

/-- The class of the discs. -/
def piercedClass (n : ℤ) : (pierced n).RelativeClass :=
  flatDiscClass 0

/-- The discs `z ↦ (z, x, 0)` as curves on the brane whose chain they cross, of which the parameter
`l` selects those with `x` in `m l`. -/
abbrev piercedDiscs (n : ℤ) {P : Type} [TopologicalSpace P] [PathConnectedSpace P] (m : P → Set ℝ) :
    CurveFamily (pierced n) (piercedClass n) :=
  { discs m with
    isCurveAt := (discs m).isCurveAt
    isCurveAt_time := (discs m).isCurveAt_time }

end SkeinsOnBranes.Cylinder

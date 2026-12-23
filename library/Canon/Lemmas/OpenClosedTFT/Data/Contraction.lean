/-
The datum of a surface whose boundary pieces are glued in pairs.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Euler
import Canon.Lemmas.Perm.FirstReturn
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Contractions of surface data

A datum `e` is a contraction of a datum `d` when it is the datum of the surface obtained from one
of datum `d` by gluing its circles and intervals in pairs along the involutions `gc` and `ga`,
whose fixed pieces remain. The components merge along the pairs; the free arc from a remaining
interval continues through the glued pairs, so that the successor is the first return of
`d.succ * ga`; the cycles of `d.succ * ga` among the glued intervals become windows; the Euler
characteristics add, less one for every pair of intervals.

## Main definitions

* `OpenClosedTFT.SurfaceDatum.glueRel`: two components share a glued pair.
* `OpenClosedTFT.SurfaceDatum.IsContraction`: the predicate.
-/

open Set Equiv

namespace OpenClosedTFT.SurfaceDatum

variable {γ γ' : Type} {α α' : Type}

/-- Two components share a pair of pieces which are glued. -/
def glueRel (d : SurfaceDatum.{0, 0, 0} γ α) (gc : Perm γ) (ga : Perm α) (x y : d.Comp) : Prop :=
  (∃ c, d.circ c = x ∧ d.circ (gc c) = y) ∨ ∃ a, d.intv a = x ∧ d.intv (ga a) = y

/-- The datum `e` arises from `d` by gluing the pieces paired by `gc` and `ga`; its pieces are
the fixed ones, through `ic` and `ia`. -/
structure IsContraction (d : SurfaceDatum.{0, 0, 0} γ α) (e : SurfaceDatum.{0, 0, 0} γ' α')
    (gc : Perm γ) (ga : Perm α) (ic : γ' → γ) (ia : α' → α) : Prop where
  involutive_circles : Function.Involutive gc
  involutive_intervals : Function.Involutive ga
  injective_circles : Function.Injective ic
  injective_intervals : Function.Injective ia
  range_circles : range ic = {c | gc c = c}
  range_intervals : range ia = {a | ga a = a}
  isFirstReturn : ∀ a, ∃ k, 0 < k ∧ ((d.succ * ga) ^ k) (ia a) = ia (e.succ a) ∧
    ∀ j, 0 < j → j < k → ((d.succ * ga) ^ j) (ia a) ∉ range ia
  exists_merge : ∃ q : d.Comp → e.Comp, Function.Surjective q ∧
    (∀ c, q (d.circ (ic c)) = e.circ c) ∧ (∀ a, q (d.intv (ia a)) = e.intv a) ∧
    (∀ x y, q x = q y ↔ Relation.EqvGen (d.glueRel gc ga) x y) ∧
    ∀ p,
      e.windows p = (∑ᶠ x ∈ q ⁻¹' {p}, d.windows x) + cycleCount (d.succ * ga)
        {a | q (d.intv a) = p ∧ ∀ b, (d.succ * ga).SameCycle a b → ga b ≠ b} ∧
      2 * e.eulerChar p + ({a | q (d.intv a) = p ∧ ga a ≠ a}.ncard : ℤ) =
        2 * ∑ᶠ x ∈ q ⁻¹' {p}, d.eulerChar x

end OpenClosedTFT.SurfaceDatum

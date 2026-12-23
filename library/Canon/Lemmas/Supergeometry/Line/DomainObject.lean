import Canon.Lemmas.Supergeometry.Line.ZeroTime
import Canon.Supergeometry.EuclideanLine.Bordism

/-!
# Open parts of `S × ℝ^{1|1}` as objects of the bordism category

## Main definitions

* `Supermanifold.LineObject.ofDomain q h h₀`: an open part of `S × ℝ^{1|1}` with the core `t = 0`.
* `Supermanifold.LineObject.reverse Y`: the object `Y` with the two sides exchanged.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

/-- The object with the two sides exchanged. -/
def LineObject.reverse {S : Supermanifold.{u}} (Y : LineObject S) : LineObject S :=
  { Y with
    plus := Y.minus
    minus := Y.plus
    disjoint_sides := Y.disjoint_sides.symm
    compl_core := Y.compl_core.trans (union_comm _ _)
    core_subset_closure := Y.core_subset_closure.trans (inter_comm _ _).subset }

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))}

/-- An open part of `S × ℝ^{1|1}` as an object, with the core `t = 0` and positive side `t > 0`. -/
def LineObject.ofDomain (q : ℕ) (h : ∀ x ∈ V, initial x ∈ W)
    (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) : LineObject (superDomain p q W) where
  toLineFamily := .ofDomain q h
  core := superDomain p (q + 1) W
  incl := zeroIncl q h₀
  isEmbedding_incl := isEmbedding_zeroIncl h h₀
  evenDim_core := rfl
  oddDim_core := rfl
  time_eq_zero := time_zeroIncl h h₀
  isProperMap_core := isProperMap_zeroIncl h h₀
  plus := afterZero V
  minus := beforeZero V
  disjoint_sides := disjoint_afterZero
  compl_core := compl_range_zeroIncl h h₀
  core_subset_closure := range_zeroIncl_subset_closure h h₀

end Supermanifold

end

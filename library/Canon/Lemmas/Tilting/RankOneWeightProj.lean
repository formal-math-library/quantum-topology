/-
The weight projections of the Weyl modules of rank one, as used by the R-matrix.
-/
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Lemmas.Tilting.RankOneProjection

/-!
# The weight projections of the Weyl modules of rank one

Let `C` be a Cartan datum of rank one and `V(n)` the Weyl module of highest weight `n` of its
restricted quantum group at a unit `ζ`.

* `Tilting.WeylModule.weightProj_rankOne`: the weight projections of `V(n)` that enter the
  R-matrix, `QuantumGroup.RestrictedUq.weightProj`, are the coordinate projections.
* `Tilting.WeylModule.finite_support_weightProj_rankOne`: only finitely many of them are not
  zero.
-/

namespace Tilting

namespace WeylModule

open QuantumGroup

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- The weight projections of the Weyl module of highest weight `n` in rank one are the
coordinate projections. -/
theorem weightProj_rankOne (y : I → ℤ) :
    RestrictedUq.weightProj (WeylModule.action C B ζ x) y = rankOneProj C B ζ x n hx y := by
  rw [RestrictedUq.weightProj, dif_pos (isCompl_weightSpace_rankOne C B ζ x n hx y)]
  exact projection_weightSpace_rankOne C B ζ x n hx y _

include hx in
/-- Only finitely many weight projections of the Weyl module of highest weight `n` in rank one
are not zero. -/
theorem finite_support_weightProj_rankOne :
    (Function.support (RestrictedUq.weightProj (WeylModule.action C B ζ x))).Finite := by
  refine (rankOneWeights (I := I) n).finite_toSet.subset fun y hy => ?_
  by_contra h
  exact hy (by rw [weightProj_rankOne C B ζ x n hx, rankOneProj_of_notMem C B ζ x n hx h])

end WeylModule

end Tilting

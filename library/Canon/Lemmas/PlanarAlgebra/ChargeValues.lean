/-
Values of the presentation by charges over a field.
-/
import Canon.Lemmas.PlanarAlgebra.ChargeLoop
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Values of the presentation by charges over a field

Over a field the presentation by charges is a planar algebra: all of its levels are the scalars.
Every tangle is presented by a non-zero scalar, and the unit of every level has non-zero right
trace and normalised trace.  The partition function of a closed network is the unit raised to
its charge, and the presentation is spherical when the unit is its own inverse.
-/

universe u

namespace PlanarAlgebraB

variable {K : Type*} [Field K] (L : ℕ → Type u) (c : Kˣ)

/-- In the presentation by charges every tangle is presented by a non-zero scalar. -/
theorem Presentation.ofCharge_toFun_of_ne_zero (k : ℕ) (T : TangleB L false k k) :
    (Presentation.ofCharge L c).toFun k (MonoidAlgebra.of K _ T) ≠ 0 :=
  (chargeFun_of c k T).trans_ne (Units.ne_zero _)

/-- Over a field the presentation by charges is a planar algebra, for every unit. -/
theorem Presentation.ofCharge_isPlanar : (Presentation.ofCharge L c).IsPlanar := by
  have htop : (⊥ : Subalgebra K K) = ⊤ :=
    Subalgebra.bot_eq_top_of_finrank_eq_one (Module.finrank_self K)
  refine ⟨Module.finrank_self K, ?_, Presentation.ofCharge_toFun_of_ne_zero L c 0 _,
    Presentation.ofCharge_toFun_of_ne_zero L c 1 _⟩
  have hb : (Presentation.ofCharge L c).straight 1 1 = ⊥ :=
    eq_bot_iff.mpr (le_top.trans_eq htop.symm)
  rw [hb]
  exact Subalgebra.finrank_bot

/-- In the presentation by charges the partition function of a closed network with unshaded
outer region is not zero. -/
theorem Presentation.ofCharge_partitionFunction_false_of_ne_zero (N : TangleB L false 0 0) :
    (Presentation.ofCharge L c).partitionFunction false (MonoidAlgebra.of K _ N) ≠ 0 := by
  rw [Presentation.ofCharge_partitionFunction_false]
  exact (chargeFun_of c 0 N).trans_ne (Units.ne_zero _)

/-- In the presentation by charges the partition function of a closed network is the unit
raised to the charge of the network, for both shadings of the outer region. -/
theorem Presentation.ofCharge_partitionFunction_of (s : Bool) (N : TangleB L s 0 0) :
    (Presentation.ofCharge L c).partitionFunction s (MonoidAlgebra.of K _ N) =
      ((c ^ N.charge : Kˣ) : K) := by
  cases s
  · rw [Presentation.ofCharge_partitionFunction_false, chargeFun_of]
  · rw [Presentation.ofCharge_partitionFunction_true, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single]
    exact (chargeFun_of c 1 N.addStrandLeft).trans (by rw [TangleB.charge_addStrandLeft])

/-- The presentation by charges for a unit that is its own inverse is spherical. -/
theorem Presentation.ofCharge_isSpherical (h : c = c⁻¹) :
    (Presentation.ofCharge L c).IsSpherical := by
  intro s T
  rw [Presentation.ofCharge_partitionFunction_of, Presentation.ofCharge_partitionFunction_of,
    TangleB.charge_closeRight, TangleB.charge_closeLeft, zpow_add, zpow_add]
  cases s
  · show ((c ^ T.charge * c ^ (1 : ℤ) : Kˣ) : K) = ((c ^ T.charge * c ^ (-1 : ℤ) : Kˣ) : K)
    rw [zpow_neg_one, zpow_one, ← h]
  · show ((c ^ T.charge * c ^ (-1 : ℤ) : Kˣ) : K) = ((c ^ T.charge * c ^ (1 : ℤ) : Kˣ) : K)
    rw [zpow_neg_one, zpow_one, ← h]

/-- In the presentation by charges the unit of every level has non-zero normalised trace. -/
theorem Presentation.ofCharge_normalizedTrace_one_ne_zero (k : ℕ) :
    (Presentation.ofCharge L c).normalizedTrace k 1 ≠ 0 := by
  have e : (Presentation.ofCharge L c).toFun k (MonoidAlgebra.of K _ 1) = 1 := by
    rw [map_one, map_one]
  unfold Presentation.normalizedTrace
  refine mul_ne_zero (pow_ne_zero k (inv_ne_zero ?_)) ?_
  · rw [Presentation.ofCharge_loopParameter_false]
    exact Units.ne_zero c
  · rw [← e, Presentation.rightTrace_toFun_of]
    exact Presentation.ofCharge_partitionFunction_false_of_ne_zero L c _

end PlanarAlgebraB

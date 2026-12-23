/-
The presentation by charges: a general planar algebra whose two closures of a string differ.
-/
import Canon.Lemmas.PlanarAlgebra.Charge
import Canon.Lemmas.PlanarAlgebra.LeftClosure

/-!
# The presentation by charges

For a unit `c` of the ground ring, the tangles are presented in the scalars by `c` raised to
their charge.  This is a presentation of a filtered algebra all of whose levels are the scalars
(`PlanarAlgebraB.Presentation.ofCharge`); its partition function is computed on all
combinations of closed networks, and closing a string around the right multiplies by `c` while
closing it around the left divides by `c`.
-/

universe u

namespace PlanarAlgebraB

variable {K : Type*} [CommRing K] (L : ℕ → Type u) (c : Kˣ)

/-- The presentation all of whose levels are the scalars, in which a tangle is presented by the
unit `c` raised to its charge: the number of its caps with shaded inside minus the number of its
cups with unshaded inside. -/
noncomputable def Presentation.ofCharge :
    Presentation K L (fun _ => K) (fun _ => AlgHom.id K K) where
  toFun := chargeFun c
  surjective := chargeFun_surjective c
  incl_injective := fun _ => Function.injective_id
  map_addStrand := chargeFun_addStrand c
  annular := fun _ _ A x h => chargeFun_annular c A x h

/-- The map of the presentation `Presentation.ofCharge L c` at level `k` is `chargeFun c k`. -/
theorem Presentation.ofCharge_toFun (k : ℕ) (x : MonoidAlgebra K (TangleB L false k k)) :
    (Presentation.ofCharge L c).toFun k x = chargeFun c k x :=
  rfl

/-- The partition function of a combination of closed networks with unshaded outer region is
its value under the charge homomorphism. -/
theorem Presentation.ofCharge_partitionFunction_false
    (x : MonoidAlgebra K (TangleB L false 0 0)) :
    (Presentation.ofCharge L c).partitionFunction false x = chargeFun c 0 x :=
  Presentation.partitionFunction_false_eq _ Function.injective_id _ _ rfl

/-- The partition function of a combination of closed networks with shaded outer region is its
value under the charge homomorphism, on the right of a straight string. -/
theorem Presentation.ofCharge_partitionFunction_true
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    (Presentation.ofCharge L c).partitionFunction true x =
      chargeFun c 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) :=
  Presentation.partitionFunction_true_eq _ Function.injective_id _ _ rfl

variable {L}

/-- Closing the string of a tangle on one string around the left lowers the charge by one. -/
theorem TangleB.charge_closureLeft_one (T : TangleB L false 1 1) :
    (TangleB.closureLeft 1 T).charge = T.charge + -1 := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  exact TangleB.charge_closeLeft (TangleB.ofWord w hw)

/-- Closing the string of a tangle on one string around the right raises the charge by one. -/
theorem TangleB.charge_closure_one (T : TangleB L false 1 1) :
    (TangleB.closure 1 T).charge = T.charge + 1 :=
  TangleB.charge_closeRight T

variable (L)

/-- In the presentation by charges, an operation from tangles to closed networks that adds `n`
to the charge multiplies the values of combinations of tangles by `c ^ n`. -/
theorem Presentation.ofCharge_partitionFunction_mapDomain (s : Bool) {k : ℕ}
    (f : TangleB L false k k → TangleB L s 0 0) (n : ℤ)
    (hf : ∀ T, (f T).charge = T.charge + n) (y : MonoidAlgebra K (TangleB L false k k)) :
    (Presentation.ofCharge L c).partitionFunction s (MonoidAlgebra.mapDomain f y) =
      ((c ^ n : Kˣ) : K) * chargeFun c k y := by
  cases s
  · rw [Presentation.ofCharge_partitionFunction_false]
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add g g' hg hg' => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hg, hg', mul_add]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single, chargeFun_single, chargeFun_single, hf, zpow_add,
        Units.val_mul]
      ring
  · rw [Presentation.ofCharge_partitionFunction_true]
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add g g' hg hg' =>
      rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, map_add, map_add, hg, hg',
        mul_add]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, chargeFun_single,
        chargeFun_single, TangleB.charge_addStrandLeft, hf, zpow_add, Units.val_mul]
      ring

/-- In the presentation by charges, closing the string of a combination of tangles on one
string around the left divides its value by `c`. -/
theorem Presentation.ofCharge_partitionFunction_closureLeft_one
    (y : MonoidAlgebra K (TangleB L false 1 1)) :
    (Presentation.ofCharge L c).partitionFunction (shade false 1)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft 1) y) =
      ((c⁻¹ : Kˣ) : K) * chargeFun c 1 y := by
  rw [Presentation.ofCharge_partitionFunction_mapDomain L c _ _ (-1)
    TangleB.charge_closureLeft_one, zpow_neg_one]

/-- In the presentation by charges, closing the string of a combination of tangles on one
string around the right multiplies its value by `c`. -/
theorem Presentation.ofCharge_partitionFunction_closure_one
    (y : MonoidAlgebra K (TangleB L false 1 1)) :
    (Presentation.ofCharge L c).partitionFunction false
        (MonoidAlgebra.mapDomain (TangleB.closure 1) y) =
      (c : K) * chargeFun c 1 y := by
  rw [Presentation.ofCharge_partitionFunction_mapDomain L c _ _ 1
    TangleB.charge_closure_one, zpow_one]

end PlanarAlgebraB

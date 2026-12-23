/-
Flows and face potentials on tangle codes.
-/
import Canon.Lemmas.Tangle.Raw.Basic

/-!
# Flows and face potentials on tangle codes

## Main definitions and results

* `TangleB.RawPD.IsFlow`
* `TangleB.RawPD.IsFacePotential`
* `TangleB.RawPD.IsFlow.sum_inr`
-/

open Equiv

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- An integer flow on a tangle diagram code: an integer function on the darts that changes sign
along every arc and whose four values at each crossing add up to zero. -/
def IsFlow (C : RawPD a b) (z : C.Dart → ℤ) : Prop :=
  (∀ d, z (C.edge d) = -z d) ∧ ∀ c : C.Crossing, ∑ i : ZMod 4, z (Sum.inl (c, i)) = 0

/-- A face potential of an integer function `z` on the darts: a rational function `g` on the
darts that is constant around every face of the diagram drawn on the sphere, the region outside
the strip being contracted to a vertex, with `z d = g d - g (edge d)`. -/
def IsFacePotential (C : RawPD a b) (z : C.Dart → ℤ) (g : C.Dart → ℚ) : Prop :=
  (∀ d, g (C.rotPerm (C.edge d)) = g d) ∧ ∀ d, (z d : ℚ) = g d - g (C.edge d)

/-- The values of a flow at the end points add up to zero. -/
theorem IsFlow.sum_inr {C : RawPD a b} {z : C.Dart → ℤ} (hz : C.IsFlow z) :
    ∑ p : Fin a ⊕ Fin b, z (Sum.inr p) = 0 := by
  have h1 : ∑ d : C.Dart, z d = 0 := by
    have h := Equiv.sum_comp C.edgePerm z
    have h' : ∑ d : C.Dart, z (C.edgePerm d) = -∑ d : C.Dart, z d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => hz.1 d
    omega
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h1
  have h2 : ∑ c : C.Crossing, ∑ i : ZMod 4, z (Sum.inl (c, i)) = 0 :=
    Finset.sum_eq_zero fun c _ => hz.2 c
  omega

end RawPD

end TangleB

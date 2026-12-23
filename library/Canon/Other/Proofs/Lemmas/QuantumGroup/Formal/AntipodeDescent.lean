import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Antipode

/-!
# The antipode as an antiendomorphism of `U_ℏ`

For a symmetrised Cartan matrix the antipode on series over the symbols passes to `U_ℏ`, where it
is a `k⟦ℏ⟧`-linear antihomomorphism, given here as a homomorphism into the opposite algebra.

## Main definitions

* `Canon.FormalQuantumGroup.antipodeHom`: the antipode of `U_ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.antipodeHom_E`, `antipodeHom_F`, `antipodeHom_H`: its values.
* `Canon.FormalQuantumGroup.antipodeHom_mk_expSeries`: its value at an exponential.
-/

open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  (hsym : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k))
  (hoff : ∀ i j, i ≠ j → a i j ≤ 0)

/-- The antipode of `U_ℏ`, as a homomorphism into the opposite algebra. -/
def antipodeHom :
    FormalQuantumGroup a d →ₐ[PowerSeries k] (FormalQuantumGroup a d)ᵐᵒᵖ :=
  let f : PowerSeries (Free I k) →ₐ[k] (FormalQuantumGroup a d)ᵐᵒᵖ :=
    (AlgHom.op (mk a d)).comp (antipodeSeries d)
  { toFun := Quotient.lift f fun x y h => by
      refine unop_injective ?_
      change mk a d (antipodeSeries d x).unop = mk a d (antipodeSeries d y).unop
      refine mk_eq_mk_iff.2 ?_
      rw [← unop_sub, ← map_sub]
      exact antipodeSeries_mem hsym hoff ((TwoSidedIdeal.rel_iff _ _ _).1 h)
    map_one' := map_one f
    map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul f x y
    map_zero' := map_zero f
    map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add f x y
    commutes' := fun r => congrArg (AlgHom.op (mk a d)) (antipodeSeries_scalarSeries d r) }

variable (u : PowerSeries (Free I k)) (i : I)

/-- The antipode on a class is the class of the antipode. -/
theorem unop_antipodeHom_mk :
    (antipodeHom hsym hoff (mk a d u)).unop = mk a d (antipodeSeries d u).unop :=
  rfl

/-- `S (H i) = -H i`. -/
theorem antipodeHom_H : (antipodeHom hsym hoff (H a d i)).unop = -H a d i := by
  rw [H, unop_antipodeHom_mk, antipodeSeries_H, map_neg]

/-- `S (E i) = -(K i)⁻¹ E i`. -/
theorem antipodeHom_E : (antipodeHom hsym hoff (E a d i)).unop =
    -(mk a d (kSeries d i (-freeH i)) * E a d i) := by
  rw [E, unop_antipodeHom_mk, antipodeSeries_E, map_neg, map_mul]

/-- `S (F i) = -F i K i`. -/
theorem antipodeHom_F : (antipodeHom hsym hoff (F a d i)).unop =
    -(F a d i * mk a d (kSeries d i (freeH i))) := by
  rw [F, unop_antipodeHom_mk, antipodeSeries_F, map_neg, map_mul]

/-- `S (exp (ℏ x)) = exp (ℏ y)` when the antipode takes the symbol `x` to the constant `y`. -/
theorem antipodeHom_mk_expSeries {x y : Free I k} (h : antipode d x = PowerSeries.C (op y)) :
    (antipodeHom hsym hoff (mk a d (expSeries (k := k) x))).unop =
      mk a d (expSeries (k := k) y) := by
  rw [unop_antipodeHom_mk, antipodeSeries_expSeries d h]

end Canon.FormalQuantumGroup

end

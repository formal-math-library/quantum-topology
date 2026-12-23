/-
The bar involution of the idempotented quantum group on the integral form.
-/
import Canon.QuantumGroup.IdempotentedBar

/-!
# The bar involution `ψ` preserves the integral form `AU̇`

The bar involution `ψ` of the idempotented quantum group `U̇` fixes the products of divided
powers `E_w 1_λ`, which span the integral form `AU̇` over `ℤ[q, q⁻¹]`, and it is semilinear along
`q ↦ q⁻¹`, which on the values of Laurent polynomials is the substitution `T ↦ T⁻¹`.  So `ψ`
maps `AU̇` into itself, and there it is an involution that respects the product.
-/

namespace QuantumGroup

namespace AUdot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The bar involution of `ℚ(q)` on the values of Laurent polynomials: it is the substitution
`T ↦ T⁻¹`. -/
theorem ratFuncBar_laurentEval (c : LaurentPolynomial ℤ) :
    ratFuncBar (laurentEval (RatFunc ℚ) Udot.indeterminate c) =
      laurentEval (RatFunc ℚ) Udot.indeterminate (LaurentPolynomial.invert c) := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, laurentEval_C,
      laurentEval_T, map_intCast]
    congr 1
    simp [Udot.indeterminate]

/-- The bar involution of `U̇` fixes the products of divided powers `E_w 1_lam`. -/
theorem bar_val_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) :
    Udot.bar C α h lam mu (divWord C α h w lam mu hw).1 = (divWord C α h w lam mu hw).1 :=
  Subtype.ext ((Udot.barFrom_mkFrom C α h lam _).trans (congrArg _ (Udot.bar_divWordFree C w)))

/-- The bar involution of `U̇` fixes the idempotent `1_lam`. -/
theorem bar_val_one (lam : X) :
    Udot.bar C α h lam lam (one C α h lam).1 = (one C α h lam).1 :=
  Subtype.ext ((Udot.barFrom_mkFrom C α h lam _).trans (congrArg _ (map_one _)))

/-- On `U̇` the bar involution turns the action of a Laurent polynomial `c` into the action of
`c` with `T⁻¹` substituted for `T`. -/
theorem bar_laurent_smul (lam mu : X) (c : LaurentPolynomial ℤ) (x : Udot.Hom C α h lam mu) :
    Udot.bar C α h lam mu (c • x) = LaurentPolynomial.invert c • Udot.bar C α h lam mu x :=
  ((Udot.bar C α h lam mu).map_smulₛₗ (laurentEval (RatFunc ℚ) Udot.indeterminate c) x).trans
    (congrArg (fun r : RatFunc ℚ => r • Udot.bar C α h lam mu x) (ratFuncBar_laurentEval c))

/-- The bar involution of `U̇` maps the integral form `AU̇` into itself. -/
theorem bar_mem_homSubmodule (lam mu : X) {x : Udot.Hom C α h lam mu}
    (hx : x ∈ AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu) :
    Udot.bar C α h lam mu x ∈
      AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [show Udot.bar C α h lam mu (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu
      hw) = UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw from
      bar_val_divWord C α h w lam mu hw]
    exact Submodule.subset_span ⟨w, hw, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h1 := bar_laurent_smul C α h lam mu c x
    exact h1 ▸ Submodule.smul_mem _ _ hx

/-- On the integral form the bar involution is semilinear along `T ↦ T⁻¹`. -/
theorem bar_val_smul (lam mu : X) (c : LaurentPolynomial ℤ) (x : Hom C α h lam mu) :
    Udot.bar C α h lam mu (c • x).1 = LaurentPolynomial.invert c • Udot.bar C α h lam mu x.1 :=
  bar_laurent_smul C α h lam mu c x.1

/-- The bar involution of `U̇` preserves the integral form `AU̇`. -/
theorem bar_val_mem (lam mu : X) (x : Hom C α h lam mu) :
    Udot.bar C α h lam mu x.1 ∈
      AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu :=
  bar_mem_homSubmodule C α h lam mu x.2

/-- The bar involution respects the product: `ψ (x y) = ψ x ψ y`. -/
theorem bar_val_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    Udot.bar C α h lam nu (comp C α h lam mu nu x y).1 =
      UdotOver.comp C α h (RatFunc ℚ) Udot.indeterminate lam mu nu (Udot.bar C α h mu nu x.1)
        (Udot.bar C α h lam mu y.1) := by
  obtain ⟨a, ha⟩ := mkFrom_surjective C α h (RatFunc ℚ) Udot.indeterminate mu x.1.1
  obtain ⟨b, hb⟩ := mkFrom_surjective C α h (RatFunc ℚ) Udot.indeterminate lam y.1.1
  apply Subtype.ext
  change Udot.barFrom C α h lam (mulFrom C α h (RatFunc ℚ) Udot.indeterminate lam mu y.1.1 y.1.2
      x.1.1) =
    mulFrom C α h (RatFunc ℚ) Udot.indeterminate lam mu (Udot.barFrom C α h lam y.1.1)
      (Udot.barFrom_mem C α h lam mu y.1.2) (Udot.barFrom C α h mu x.1.1)
  rw [← ha, Udot.barFrom_mkFrom, mulFrom_mkFrom, mulFrom_mkFrom]
  rw [← hb, smul_mkFrom, Udot.barFrom_mkFrom, Udot.barFrom_mkFrom, smul_mkFrom, map_mul]

/-- The bar involution is an involution. -/
theorem bar_val_bar (lam mu : X) (x : Hom C α h lam mu) :
    Udot.bar C α h lam mu (Udot.bar C α h lam mu x.1) = x.1 := by
  obtain ⟨a, ha⟩ := mkFrom_surjective C α h (RatFunc ℚ) Udot.indeterminate lam x.1.1
  apply Subtype.ext
  change Udot.barFrom C α h lam (Udot.barFrom C α h lam x.1.1) = x.1.1
  rw [← ha, Udot.barFrom_mkFrom, Udot.barFrom_mkFrom, LusztigFree.bar_bar]

end AUdot

end QuantumGroup

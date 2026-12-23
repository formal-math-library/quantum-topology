/-
Values of a series in two variables on intertwined endomorphisms.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.FormalHom.Intertwiner

/-!
# Series of endomorphisms built from two intertwined pairs

If every coefficient of a series of linear maps intertwines `a` with `a'` and `b` with `b'`, then
the series intertwines `Φ(ħ a, ħ b)` with `Φ(ħ a', ħ b')`, and likewise for `exp(ħ a / 2)`.

## Main results

* `FormalHom.comp_ofSeries_eval`, `FormalHom.comp_ofSeries_halfExp`.
-/

open Finset

universe u w w'

namespace FormalHom

variable {k : Type u} [CommRing k] {V : Type w} {W : Type w'} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A linear map intertwining two pairs of endomorphisms intertwines their noncommutative
polynomials. -/
theorem comp_lift_pair {a b : Module.End k V} {a' b' : Module.End k W} {h : V →ₗ[k] W}
    (ha : h ∘ₗ a = a' ∘ₗ h) (hb : h ∘ₗ b = b' ∘ₗ h) (x : FreeAlgebra k (Fin 2)) :
    h ∘ₗ FreeAlgebra.lift k ![a, b] x = FreeAlgebra.lift k ![a', b'] x ∘ₗ h := by
  induction x using FreeAlgebra.induction with
  | grade0 r => ext v; simp [Module.algebraMap_end_apply]
  | grade1 i => fin_cases i <;> simpa
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- A series whose coefficients intertwine the coefficients of two series intertwines them. -/
theorem comp_ofSeries_of_coeff {f : ℕ → V →ₗ[k] W} {A : PowerSeries (Module.End k V)}
    {B : PowerSeries (Module.End k W)}
    (h : ∀ n d, f n ∘ₗ PowerSeries.coeff d A = PowerSeries.coeff d B ∘ₗ f n) :
    comp f (ofSeries A) = comp (ofSeries B) f := by
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => h p.2 p.1

/-- A series whose coefficients intertwine two pairs intertwines the values of a series on
them. -/
theorem comp_ofSeries_eval {a b : Module.End k V} {a' b' : Module.End k W}
    {f : ℕ → V →ₗ[k] W} (ha : ∀ n, f n ∘ₗ a = a' ∘ₗ f n) (hb : ∀ n, f n ∘ₗ b = b' ∘ₗ f n)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    comp f (ofSeries (Associator.eval Φ a b)) = comp (ofSeries (Associator.eval Φ a' b')) f :=
  comp_ofSeries_of_coeff fun n d => by
    rw [Associator.coeff_eval, Associator.coeff_eval]
    exact comp_lift_pair (ha n) (hb n) _

/-- A series whose coefficients intertwine two endomorphisms intertwines their exponential
series. -/
theorem comp_ofSeries_halfExp [Algebra ℚ k] {a : Module.End k V} {a' : Module.End k W}
    {f : ℕ → V →ₗ[k] W} (ha : ∀ n, f n ∘ₗ a = a' ∘ₗ f n) :
    comp f (ofSeries (PowerSeries.halfExp k a)) = comp (ofSeries (PowerSeries.halfExp k a')) f :=
  comp_ofSeries_of_coeff fun n d => by
    rw [PowerSeries.coeff_halfExp, PowerSeries.coeff_halfExp, LinearMap.comp_smul,
      LinearMap.smul_comp]
    congr 1
    induction d with
    | zero => simp [Module.End.one_eq_id]
    | succ d ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, ha n, LinearMap.comp_assoc]

/-- The constant series of a linear map intertwines the values of a series. -/
theorem const_comp_ofSeries_eval {a b : Module.End k V} {a' b' : Module.End k W} {h : V →ₗ[k] W}
    (ha : h ∘ₗ a = a' ∘ₗ h) (hb : h ∘ₗ b = b' ∘ₗ h)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    comp (const h) (ofSeries (Associator.eval Φ a b)) =
      comp (ofSeries (Associator.eval Φ a' b')) (const h) :=
  comp_ofSeries_eval (fun n => by cases n <;> simp [ha]) (fun n => by cases n <;> simp [hb]) Φ

/-- The constant series of a linear map intertwines exponential series. -/
theorem const_comp_ofSeries_halfExp [Algebra ℚ k] {a : Module.End k V} {a' : Module.End k W}
    {h : V →ₗ[k] W} (ha : h ∘ₗ a = a' ∘ₗ h) :
    comp (const h) (ofSeries (PowerSeries.halfExp k a)) =
      comp (ofSeries (PowerSeries.halfExp k a')) (const h) :=
  comp_ofSeries_halfExp fun n => by cases n <;> simp [ha]

end FormalHom

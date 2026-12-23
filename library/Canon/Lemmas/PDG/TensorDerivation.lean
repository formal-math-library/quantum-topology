import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel

/-!
# Derivations on tensor products of algebras

`DA ⊗ 1 + 1 ⊗ DB` is a derivation of `A ⊗ B` (`PComplex.tensorDerivation_mul`), and its `p`-th
power is zero in characteristic `p` if those of `DA` and `DB` are
(`PComplex.tensorDerivation_pow`).
-/

open TensorProduct

namespace PComplex

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The sum of derivations of the factors is a derivation of the tensor product. -/
theorem tensorDerivation_mul {DA : A →ₗ[R] A} {DB : B →ₗ[R] B}
    (hA : ∀ a b, DA (a * b) = DA a * b + a * DA b)
    (hB : ∀ a b, DB (a * b) = DB a * b + a * DB b) {D : A ⊗[R] B →ₗ[R] A ⊗[R] B}
    (hD : D = TensorProduct.map DA LinearMap.id + TensorProduct.map LinearMap.id DB)
    (s t : A ⊗[R] B) : D (s * t) = D s * t + s * D t := by
  subst hD
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, hA, hB, TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul,
        mul_add]
      abel
    | add x y hx hy =>
      simp only [mul_add, map_add, hx, hy]
      abel
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]
    abel

/-- In characteristic `p`, `DA ⊗ 1 + 1 ⊗ DB` has zero `p`-th power if `DA` and `DB` have. -/
theorem tensorDerivation_pow {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0) {DA : Module.End R M}
    {DB : Module.End R N} (hA : DA ^ p = 0) (hB : DB ^ p = 0) :
    (TensorProduct.map DA LinearMap.id + TensorProduct.map LinearMap.id DB :
      Module.End R (M ⊗[R] N)) ^ p = 0 := by
  set X : Module.End R (M ⊗[R] N) := TensorProduct.map DA LinearMap.id
  set Y : Module.End R (M ⊗[R] N) := TensorProduct.map LinearMap.id DB
  have hcomm : Commute X Y := TensorProduct.ext' fun m n => rfl
  have hX : X ^ p = 0 := by
    rw [TensorProduct.map_pow, hA, TensorProduct.map_zero_left]
  have hY : Y ^ p = 0 := by
    rw [TensorProduct.map_pow, hB, TensorProduct.map_zero_right]
  rw [hcomm.add_pow]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [hY]
  rcases eq_or_lt_of_le (show i ≤ p by omega) with rfl | hlt
  · simp [hX]
  obtain ⟨c, hc⟩ := hp.dvd_choose_self hpos.ne' hlt
  rw [hc, Nat.cast_mul, ← map_natCast (algebraMap R (Module.End R (M ⊗[R] N))) p, hpR, map_zero,
    zero_mul, mul_zero]

end PComplex

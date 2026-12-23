import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Evaluating series in a finite free module over formal power series

In a finite free module over `k⟦X⟧` every series `∑ X^m u m` converges. So a homomorphism of an
algebra to the endomorphisms of such a module extends to series over the algebra.

## Main definitions

* `Canon.adicSum`: the sum of a series.
* `Canon.adicEval`: the extension of a homomorphism to series.

## Main results

* `Canon.adicSum_spec`, `Canon.adicSum_unique`: the sum is the only element congruent to the
  partial sums modulo every power of `X`.
* `Canon.adicEval_intertwine`: intertwined homomorphisms have intertwined extensions.
-/

open Finset (antidiagonal range)
open PowerSeries (X)

noncomputable section

namespace Canon

variable {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module (PowerSeries k) E]
  [Module k E] [IsScalarTower k (PowerSeries k) E] [Module.Free (PowerSeries k) E]

omit [Module k E] [IsScalarTower k (PowerSeries k) E] in
/-- An element divisible by every power of `X` is zero. -/
theorem eq_zero_of_X_pow_smul {x : E}
    (h : ∀ N : ℕ, ∃ r : E, x = (X : PowerSeries k) ^ N • r) : x = 0 := by
  refine (Module.Free.chooseBasis (PowerSeries k) E).ext_elem fun i => PowerSeries.ext fun n => ?_
  obtain ⟨r, rfl⟩ := h (n + 1)
  simp [PowerSeries.coeff_X_pow_mul']

variable [Module.Finite (PowerSeries k) E]

variable (k E) in
/-- The sum `∑ X^m u m`. -/
def adicSum : (ℕ → E) →ₗ[k] E where
  toFun u := ∑ i, (PowerSeries.mk fun n => ∑ p ∈ antidiagonal n,
    PowerSeries.coeff p.2 ((Module.Free.chooseBasis (PowerSeries k) E).repr (u p.1) i)) •
      Module.Free.chooseBasis (PowerSeries k) E i
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    ext n
    simp [Finset.sum_add_distrib]
  map_smul' r u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_assoc]
    congr 1
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.smul_apply, ← algebraMap_smul (PowerSeries k) r (u p.1), map_smul, Finsupp.smul_apply,
      smul_eq_mul, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul]

/-- The sum agrees with the partial sums modulo powers of `X`. -/
theorem adicSum_spec (u : ℕ → E) (N : ℕ) :
    ∃ r : E, adicSum k E u - ∑ m ∈ range N, (X : PowerSeries k) ^ m • u m =
      (X : PowerSeries k) ^ N • r := by
  set f := adicSum k E u - ∑ m ∈ range N, (X : PowerSeries k) ^ m • u m with hf
  have hc : ∀ i, ∀ n < N,
      PowerSeries.coeff n ((Module.Free.chooseBasis (PowerSeries k) E).repr f i) = 0 :=
    fun i n hn => by
    simp only [hf, adicSum, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_smul,
      Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Module.Basis.repr_self,
      smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj.symm])
      (by simp), Finsupp.single_eq_same, mul_one, PowerSeries.coeff_mk, sub_eq_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hn)]
    rw [Finset.sum_eq_zero (s := Finset.Ico n.succ N) fun m hm => by
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by simp at hm; omega)], add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by simp at hm; omega)]
  choose r hr using fun i => (PowerSeries.X_pow_dvd_iff (n := N)).2 (hc i)
  refine ⟨∑ i, r i • (Module.Free.chooseBasis (PowerSeries k) E) i, ?_⟩
  conv_lhs => rw [← (Module.Free.chooseBasis (PowerSeries k) E).sum_repr f]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hr i, mul_smul]

/-- The sum is determined by the partial sums. -/
theorem adicSum_unique (u : ℕ → E) {x : E}
    (h : ∀ N, ∃ r : E, x - ∑ m ∈ range N, (X : PowerSeries k) ^ m • u m =
      (X : PowerSeries k) ^ N • r) : x = adicSum k E u := by
  refine sub_eq_zero.1 (eq_zero_of_X_pow_smul (k := k) fun N => ?_)
  obtain ⟨r, hr⟩ := h N
  obtain ⟨r', hr'⟩ := adicSum_spec (k := k) u N
  exact ⟨r - r', by rw [smul_sub, ← hr, ← hr', sub_sub_sub_cancel_right]⟩

/-- Linear maps commute with sums. -/
theorem map_adicSum {E' : Type*} [AddCommGroup E'] [Module (PowerSeries k) E'] [Module k E']
    [IsScalarTower k (PowerSeries k) E'] [Module.Free (PowerSeries k) E']
    [Module.Finite (PowerSeries k) E'] (f : E →ₗ[PowerSeries k] E') (u : ℕ → E) :
    f (adicSum k E u) = adicSum k E' fun m => f (u m) :=
  adicSum_unique _ fun N => by
    obtain ⟨r, hr⟩ := adicSum_spec (k := k) u N
    exact ⟨f r, by rw [← map_smul, ← hr, map_sub, map_sum]; simp [map_smul]⟩

/-- The coordinates of a sum. -/
theorem repr_adicSum (u : ℕ → E) (i : Module.Free.ChooseBasisIndex (PowerSeries k) E) :
    (Module.Free.chooseBasis (PowerSeries k) E).repr (adicSum k E u) i =
      PowerSeries.mk fun n => ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.2 ((Module.Free.chooseBasis (PowerSeries k) E).repr (u p.1) i) := by
  simp only [adicSum, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Finsupp.single_eq_same,
    mul_one]

/-- An iterated sum is the sum over the total degree. -/
theorem adicSum_adicSum (w : ℕ → ℕ → E) :
    adicSum k E (fun a => adicSum k E (w a)) =
      adicSum k E fun n => ∑ p ∈ antidiagonal n, w p.1 p.2 := by
  refine (Module.Free.chooseBasis (PowerSeries k) E).ext_elem fun i => PowerSeries.ext fun n => ?_
  simp only [repr_adicSum, PowerSeries.coeff_mk, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨i, _⟩, ⟨l, m⟩⟩ ↦ ⟨(i + l, m), (i, l)⟩)
    (fun ⟨⟨_, j⟩, ⟨l, m⟩⟩ ↦ ⟨(l, m + j), (m, j)⟩) <;>
    aesop (add simp [add_assoc])

section Eval

variable {A : Type*} [Semiring A] [Algebra k A] {B : Type*} [Ring B] [Algebra (PowerSeries k) B]
  [Algebra k B] [IsScalarTower k (PowerSeries k) B] [Module.Free (PowerSeries k) B]
  [Module.Finite (PowerSeries k) B] (ρ : A →ₐ[k] B)

/-- The product of two sums in an algebra is the sum of the Cauchy product. -/
theorem adicSum_mul_adicSum (u v : ℕ → B) :
    adicSum k B u * adicSum k B v =
      adicSum k B fun n => ∑ p ∈ antidiagonal n, u p.1 * v p.2 := by
  set Q := adicSum k B v with hQ
  have h₁ : adicSum k B u * Q =
      adicSum k B fun a => u a * Q :=
    map_adicSum (k := k) (LinearMap.mulRight (PowerSeries k) Q) u
  have h₂ : ∀ a, u a * Q = adicSum k B fun b => u a * v b := fun a =>
    map_adicSum (k := k) (LinearMap.mulLeft (PowerSeries k) (u a)) v
  rw [h₁, funext h₂]
  exact adicSum_adicSum _

/-- The sum of a constant series is the constant. -/
theorem adicSum_single (x : B) :
    adicSum k B (fun m => if m = 0 then x else 0) = x :=
  (adicSum_unique _ fun N => by
    rcases N with _ | N
    · exact ⟨x, by simp⟩
    · exact ⟨0, by simp⟩).symm

/-- The value of a series, linearly in the series. -/
def adicEvalLinear : PowerSeries A →ₗ[k] B where
  toFun u := adicSum k B fun m => ρ (PowerSeries.coeff m u)
  map_add' u v := by
    rw [← LinearMap.map_add]
    exact congrArg _ (funext fun m => by simp)
  map_smul' r u := by
    rw [RingHom.id_apply, ← LinearMap.map_smul]
    exact congrArg _ (funext fun m => by simp)

/-- The linear extension keeps one. -/
theorem adicEvalLinear_one : adicEvalLinear ρ 1 = 1 := by
  have e : (fun m => ρ (PowerSeries.coeff m (1 : PowerSeries A))) =
      fun m => if m = 0 then (1 : B) else 0 := by
    funext m
    rw [PowerSeries.coeff_one, apply_ite ρ, map_one, map_zero]
  simp only [adicEvalLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [e, adicSum_single]

/-- The linear extension keeps products. -/
theorem adicEvalLinear_mul (u v : PowerSeries A) :
    adicEvalLinear ρ (u * v) = adicEvalLinear ρ u * adicEvalLinear ρ v := by
  have e : (fun m => ρ (PowerSeries.coeff m (u * v))) = fun n =>
      ∑ p ∈ antidiagonal n, ρ (PowerSeries.coeff p.1 u) * ρ (PowerSeries.coeff p.2 v) := by
    funext m
    simp only [PowerSeries.coeff_mul, map_sum, map_mul]
  simp only [adicEvalLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [e, adicSum_mul_adicSum]

/-- The extension `∑ X^m a m ↦ ∑ X^m ρ (a m)` of a homomorphism to series. -/
def adicEval : PowerSeries A →ₐ[k] B :=
  AlgHom.ofLinearMap (adicEvalLinear ρ) (adicEvalLinear_one ρ) (adicEvalLinear_mul ρ)

/-- The extension is the sum of the values of the coefficients. -/
theorem adicEval_apply (u : PowerSeries A) :
    adicEval ρ u = adicSum k _ fun m => ρ (PowerSeries.coeff m u) :=
  rfl

/-- A constant goes to its value. -/
@[simp]
theorem adicEval_C (a : A) : adicEval ρ (PowerSeries.C a) = ρ a := by
  have e : (fun m => ρ (PowerSeries.coeff m (PowerSeries.C a))) =
      fun m => if m = 0 then ρ a else 0 := by
    funext m
    rw [PowerSeries.coeff_C, apply_ite ρ, map_zero]
  rw [adicEval_apply, e, adicSum_single]

end Eval

section Intertwine

variable {A : Type*} [Semiring A] [Algebra k A]
  {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [Module.Free (PowerSeries k) M]
  [Module.Finite (PowerSeries k) M] [Algebra k (Module.End (PowerSeries k) M)]
  [IsScalarTower k (PowerSeries k) (Module.End (PowerSeries k) M)]
  {M' : Type*} [AddCommGroup M'] [Module (PowerSeries k) M'] [Module.Free (PowerSeries k) M']
  [Module.Finite (PowerSeries k) M'] [Algebra k (Module.End (PowerSeries k) M')]
  [IsScalarTower k (PowerSeries k) (Module.End (PowerSeries k) M')]
  (ρ : A →ₐ[k] Module.End (PowerSeries k) M) (ρ' : A →ₐ[k] Module.End (PowerSeries k) M')

/-- Linear maps intertwining two homomorphisms intertwine their extensions. -/
theorem adicEval_intertwine (f : M →ₗ[PowerSeries k] M') (h : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f)
    (u : PowerSeries A) : f ∘ₗ adicEval ρ u = adicEval ρ' u ∘ₗ f := by
  refine sub_eq_zero.1 (eq_zero_of_X_pow_smul (k := k) fun N => ?_)
  obtain ⟨r, hr⟩ := adicSum_spec (k := k) (fun m => ρ (PowerSeries.coeff m u)) N
  obtain ⟨r', hr'⟩ := adicSum_spec (k := k) (fun m => ρ' (PowerSeries.coeff m u)) N
  rw [sub_eq_iff_eq_add] at hr hr'
  refine ⟨f ∘ₗ r - r' ∘ₗ f, ?_⟩
  rw [adicEval_apply, adicEval_apply, hr, hr']
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_sub]
  rw [show f ∘ₗ (∑ m ∈ range N, (X : PowerSeries k) ^ m • ρ (PowerSeries.coeff m u)) =
      (∑ m ∈ range N, (X : PowerSeries k) ^ m • ρ' (PowerSeries.coeff m u)) ∘ₗ f from
    LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
        map_smul]
      exact Finset.sum_congr rfl fun m _ => congrArg _ (LinearMap.congr_fun (h _) x)]
  abel

end Intertwine

end Canon

end

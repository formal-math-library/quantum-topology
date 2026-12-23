import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Module

/-!
# Layers separated by an operator

A tower of distinguished triangles `N (j + 1) → P j → N j → (N (j + 1))⟦1⟧` gives long exact
sequences, in which the groups of `N j` in degree `a` map to those of `N (j + 1)` in degree
`a + 1`. The composites `P (j + 1) → N (j + 1) → P j` are the differentials of a complex. If an
operator acts on all the groups of the `N j`, and acts through a different scalar in each degree
on those that come from or go to the `P j`, then the cycles of this complex are the elements whose
images in the `N j` come from `N 0`, and the boundaries are those that vanish there.
-/

open Polynomial

namespace StatementNotions.WebsterWilliamson

universe u v

/-- Groups `N j a` and `P j a`, for `j` a natural number and `a` an integer, the degree, with long
exact sequences and an operator that acts on `P j a` by the scalar `μ a`. -/
structure LayeredTower (k : Type u) [Field k] where
  /-- The groups of the tower. -/
  N : ℕ → ℤ → ModuleCat.{v} k
  /-- The groups of the layers. -/
  P : ℕ → ℤ → ModuleCat.{v} k
  /-- The maps to the layers. -/
  incl : ∀ j a, N (j + 1) a →ₗ[k] P j a
  /-- The maps from the layers. -/
  proj : ∀ j a, P j a →ₗ[k] N j a
  /-- The boundary maps. -/
  bound : ∀ j a a', a + 1 = a' → N j a →ₗ[k] N (j + 1) a'
  exact_incl_proj : ∀ j a, Function.Exact (incl j a) (proj j a)
  exact_proj_bound : ∀ j a a' h, Function.Exact (proj j a) (bound j a a' h)
  exact_bound_incl : ∀ j a a' h, Function.Exact (bound j a a' h) (incl j a')
  /-- The tower ends. -/
  exists_eq_zero : ∃ m, ∀ j a (x : N j a), m ≤ j → x = 0
  /-- The operator. -/
  op : ∀ j a, Module.End k (N j a)
  /-- The scalar by which the operator acts on the layers in a degree. -/
  μ : ℤ → k
  μ_injective : Function.Injective μ
  incl_op : ∀ j a x, incl j a (op (j + 1) a x) = μ a • incl j a x
  op_proj : ∀ j a x, op j a (proj j a x) = μ a • proj j a x
  bound_op : ∀ j a a' h x, bound j a a' h (op j a x) = op (j + 1) a' (bound j a a' h x)

namespace LayeredTower

variable {k : Type u} [Field k] (T : LayeredTower.{u, v} k)

/-- The differential from the layer `j + 1` to the layer `j`. -/
def d (j : ℕ) (a : ℤ) : T.P (j + 1) a →ₗ[k] T.P j a :=
  T.incl j a ∘ₗ T.proj (j + 1) a

theorem bound_aeval (p : k[X]) (j : ℕ) (a a' : ℤ) (h : a + 1 = a') (x : T.N j a) :
    T.bound j a a' h (aeval (T.op j a) p x) =
      aeval (T.op (j + 1) a') p (T.bound j a a' h x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        T.bound_op, ih]

theorem incl_aeval (p : k[X]) (j : ℕ) (a : ℤ) (x : T.N (j + 1) a) :
    T.incl j a (aeval (T.op (j + 1) a) p x) = p.eval (T.μ a) • T.incl j a x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      eval_monomial, mul_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, T.incl_op, ih, pow_succ', mul_smul]

/-- A product of differences of the operator and the scalars of the degrees from `a` on is zero on
the groups of degree `a`. -/
theorem exists_aeval_eq_zero (j : ℕ) (a : ℤ) :
    ∃ m : ℕ, ∀ x, aeval (T.op j a) (∏ i ∈ Finset.range m, (X - C (T.μ (a + i)))) x = 0 := by
  obtain ⟨m, hm⟩ := T.exists_eq_zero
  refine ⟨m, ?_⟩
  suffices h : ∀ r j a, m ≤ j + r → ∀ x,
      aeval (T.op j a) (∏ i ∈ Finset.range r, (X - C (T.μ (a + i)))) x = 0 from
    h m j a (Nat.le_add_left _ _)
  clear j a
  intro r
  induction r with
  | zero => exact fun j a hj x => hm j a _ hj
  | succ r ih =>
    intro j a hj x
    have h1 := ih (j + 1) (a + 1) (by omega) (T.bound j a (a + 1) rfl x)
    rw [← T.bound_aeval] at h1
    obtain ⟨e, he⟩ := (T.exact_proj_bound j a (a + 1) rfl _).mp h1
    have h2 : ∏ i ∈ Finset.range r, (X - C (T.μ (a + 1 + i))) =
        ∏ i ∈ Finset.range r, (X - C (T.μ (a + (i + 1 : ℕ)))) :=
      Finset.prod_congr rfl fun i _ => by rw [Nat.cast_succ, add_assoc, add_comm (1 : ℤ)]
    rw [Finset.prod_range_succ', mul_comm, map_mul, Module.End.mul_apply, ← h2, ← he]
    simp [T.op_proj]

/-- The maps from the tower to a layer have the same image as the differential. -/
theorem exists_d_eq_incl (j : ℕ) (a : ℤ) (x : T.N (j + 1) a) : ∃ e, T.d j a e = T.incl j a x := by
  obtain ⟨m, hm⟩ := T.exists_aeval_eq_zero (j + 2) (a + 1)
  set p := ∏ i ∈ Finset.range m, (X - C (T.μ (a + 1 + i))) with hp
  have hc : p.eval (T.μ a) ≠ 0 := by
    rw [hp, eval_prod, Finset.prod_ne_zero_iff]
    intro i _ h
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
    have := T.μ_injective h
    omega
  obtain ⟨e, he⟩ := (T.exact_proj_bound (j + 1) a (a + 1) rfl (aeval (T.op (j + 1) a) p x)).mp
    (by rw [T.bound_aeval, hm])
  refine ⟨(p.eval (T.μ a))⁻¹ • e, ?_⟩
  rw [map_smul, d, LinearMap.comp_apply, he, T.incl_aeval, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- An eigenvector that a boundary map reaches is the image of an eigenvector if its eigenvalue
belongs to its degree or a later one. -/
theorem exists_bound_eq {j : ℕ} {a a' m : ℤ} (h : a + 1 = a') (hm : a' ≤ m) {y : T.N (j + 1) a'}
    (hy : T.op (j + 1) a' y = T.μ m • y) (hi : T.incl j a' y = 0) :
    ∃ w, T.op j a w = T.μ m • w ∧ T.bound j a a' h w = y := by
  obtain ⟨w, rfl⟩ := (T.exact_bound_incl j a a' h y).mp hi
  have hc : T.μ m - T.μ a ≠ 0 := fun h' => by
    have := T.μ_injective (sub_eq_zero.mp h')
    omega
  obtain ⟨e, he⟩ := (T.exact_proj_bound j a a' h (T.op j a w - T.μ m • w)).mp
    (by rw [map_sub, map_smul, T.bound_op, hy, sub_self])
  have h1 := T.op_proj j a e
  rw [he, map_sub, map_smul, sub_eq_iff_eq_add] at h1
  refine ⟨(T.μ m - T.μ a)⁻¹ • (T.op j a w - T.μ a • w), ?_, ?_⟩
  · rw [map_smul, smul_comm, map_sub, map_smul, h1]
    congr 1
    module
  · rw [map_smul, map_sub, map_smul, T.bound_op, hy, ← sub_smul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

variable (a : ℕ → ℤ) (ha : ∀ j, a j + 1 = a (j + 1))

/-- The iterated boundary maps from the groups of the first object of the tower. -/
def iter : ∀ j, T.N 0 (a 0) →ₗ[k] T.N j (a j)
  | 0 => LinearMap.id
  | j + 1 => T.bound j (a j) (a (j + 1)) (ha j) ∘ₗ iter j

theorem exists_iter_eq (j : ℕ) {m : ℤ} (hm : a j < m) {y : T.N j (a j)}
    (hy : T.op j (a j) y = T.μ m • y) :
    ∃ x, T.op 0 (a 0) x = T.μ m • x ∧ T.iter a ha j x = y := by
  induction j with
  | zero => exact ⟨y, hy, rfl⟩
  | succ j ih =>
    have hi : T.incl j (a (j + 1)) y = 0 := by
      have h1 := T.incl_op j (a (j + 1)) y
      rw [hy, map_smul, ← sub_eq_zero, ← sub_smul] at h1
      refine (smul_eq_zero.mp h1).resolve_left fun h2 => ?_
      exact hm.ne' (T.μ_injective (sub_eq_zero.mp h2))
    obtain ⟨w, hw, rfl⟩ := T.exists_bound_eq (ha j) hm.le hy hi
    obtain ⟨x, hx, rfl⟩ := ih ((ha j ▸ lt_add_one (a j)).trans hm) hw
    exact ⟨x, hx, rfl⟩

/-- The cycles of a layer. -/
def cycles : ∀ j, Submodule k (T.P j (a j))
  | 0 => ⊤
  | j + 1 => LinearMap.ker (T.d j (a (j + 1)))

/-- The image of a cycle in the tower comes from an eigenvector at its beginning. -/
theorem exists_eigenvector_of_mem_cycles {j : ℕ} {e : T.P j (a j)} (he : e ∈ T.cycles a j) :
    ∃ x, T.op 0 (a 0) x = T.μ (a j) • x ∧ T.iter a ha j x = T.proj j (a j) e := by
  cases j with
  | zero => exact ⟨_, T.op_proj 0 _ e, rfl⟩
  | succ j =>
    obtain ⟨w, hw, h⟩ := T.exists_bound_eq (ha j) le_rfl (T.op_proj (j + 1) _ e) he
    obtain ⟨x, hx, rfl⟩ := T.exists_iter_eq a ha j (ha j ▸ lt_add_one (a j)) hw
    exact ⟨x, hx, h⟩

/-- The cycles of a layer are the elements whose images in the tower come from its beginning. -/
theorem mem_cycles_iff (j : ℕ) (e : T.P j (a j)) :
    e ∈ T.cycles a j ↔ ∃ x, T.iter a ha j x = T.proj j (a j) e := by
  refine ⟨fun he => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨x, -, hx⟩ := T.exists_eigenvector_of_mem_cycles a ha he
    exact ⟨x, hx⟩
  · cases j with
    | zero => trivial
    | succ j =>
      rw [cycles, LinearMap.mem_ker, d, LinearMap.comp_apply, ← hx]
      exact (T.exact_bound_incl j _ _ (ha j)).apply_apply_eq_zero _

/-- The boundaries of a layer are the elements that vanish in the tower. -/
theorem mem_range_d_iff (j : ℕ) (a : ℤ) (e : T.P j a) :
    e ∈ LinearMap.range (T.d j a) ↔ T.proj j a e = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨e, rfl⟩
    exact (T.exact_incl_proj j a).apply_apply_eq_zero _
  · obtain ⟨x, rfl⟩ := (T.exact_incl_proj j a e).mp h
    exact T.exists_d_eq_incl j a x

end LayeredTower

end StatementNotions.WebsterWilliamson

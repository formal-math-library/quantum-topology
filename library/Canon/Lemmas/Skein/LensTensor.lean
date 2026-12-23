/-
The balanced tensor product of two solid torus skein modules over the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.LensSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lemmas on balanced tensor products of solid torus skein modules

The skein algebra of the torus acts on the skein module of the solid torus from the left.  An
integer matrix `N = (a' p'; b' q')` turns this into an action from the right, `u · γ = g_N γ • u`,
where `g_N` is the linear map `(m, n)_T ↦ (a' m + p' n, b' m + q' n)_T`.  The relations
`(u · γ) ⊗ v = u ⊗ (γ • v)`, for all `γ`, then span the same submodule as the relations of the
lens space glued by the inverse matrix.

Main results:

* `Skein.torusGluing_torusGluing`: the maps `g_M` and `g_N` of inverse matrices are inverse.
* `Skein.span_torusGluing_balanced`: the relations balanced for the right action of `N` are the
  relations of the lens space glued by `M = N⁻¹`.
* `Skein.longitude_tmul_ne_smul`: in the tensor product over the ground ring of two solid torus
  modules, `α ⊗ 1` is not a multiple of `1 ⊗ 1`.
* `Skein.eq_of_three_term`: a two-sided sequence is determined by a three-term recurrence and two
  consecutive values.
* `Skein.longitude_smul_weighted_class`: the recurrence `y_{m,n} = α · y_{m-1,n} - y_{m-2,n}` of
  the classes `y_{m,n} = A^(mn) (m, n)_T` in the solid torus.
-/

namespace Skein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The entries of a product of two integer matrices of size two which is the unit matrix. -/
theorem entries_of_mul_eq_one {a b p q a' b' p' q' : ℤ}
    (h : !![a', p'; b', q'] * !![a, p; b, q] = (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    a' * a + p' * b = 1 ∧ a' * p + p' * q = 0 ∧ b' * a + q' * b = 0 ∧ b' * p + q' * q = 1 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  exact ⟨h00, h01, h10, h11⟩

/-- If the integer matrix `(a' p'; b' q')` is a left inverse of `(a p; b q)`, the linear map of
the skein algebra of the torus induced by the second undoes the one induced by the first. -/
theorem torusGluing_torusGluing {a b p q a' b' p' q' : ℤ}
    (h : !![a', p'; b', q'] * !![a, p; b, q] = (1 : Matrix (Fin 2) (Fin 2) ℤ))
    (γ : symmetricSubalgebra A detForm) :
    torusGluing R A a b p q (torusGluing R A a' b' p' q' γ) = γ := by
  obtain ⟨k1, k2, k3, k4⟩ := entries_of_mul_eq_one (mul_eq_one_comm.mp h)
  have hcomp : torusGluing R A a b p q ∘ₗ torusGluing R A a' b' p' q' = LinearMap.id := by
    apply LinearMap.ext_on (span_threaded_pair R A)
    rintro k (rfl | ⟨z, rfl⟩)
    · simp only [LinearMap.comp_apply, torusGluing_one, LinearMap.id_apply]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [show z = (z.1, z.2) from rfl, torusGluing_threaded, torusGluing_threaded]
      congr 2
      · linear_combination z.1 * k1 + z.2 * k2
      · linear_combination z.1 * k3 + z.2 * k4
  exact congrArg (fun f => f γ) hcomp

/-- The relations `(g_N γ • u) ⊗ v = u ⊗ (γ • v)`, for all elements `γ` of the skein algebra of
the torus, where `g_N` is the linear map induced by the integer matrix `N = (a' p'; b' q')`, span
the submodule of the relations of the lens space glued by the matrix `(a p; b q)` inverse to
`N`. -/
theorem span_torusGluing_balanced {a b p q a' b' p' q' : ℤ}
    (h : !![a', p'; b', q'] * !![a, p; b, q] = (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    Submodule.span R {t | ∃ (γ : symmetricSubalgebra A detForm) (u v : SolidTorusSkein R A),
      t = (torusGluing R A a' b' p' q' γ • u) ⊗ₜ[R] v - u ⊗ₜ[R] (γ • v)}
      = lensRelations R A a b p q := by
  obtain ⟨h1, h2, h3, h4⟩ := entries_of_mul_eq_one h
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨γ, u, v, rfl⟩
    rw [SetLike.mem_coe, ← lensMk_eq_iff, lens_balanced, torusGluing_torusGluing R A h]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, n, x, y, rfl⟩
    refine Submodule.subset_span
      ⟨threaded A detForm (a * m + p * n, b * m + q * n), x, y, ?_⟩
    rw [torusGluing_threaded]
    have e1 : a' * (a * m + p * n) + p' * (b * m + q * n) = m := by
      linear_combination m * h1 + n * h2
    have e2 : b' * (a * m + p * n) + q' * (b * m + q * n) = n := by
      linear_combination m * h3 + n * h4
    rw [e1, e2]

/-- In the tensor product over a nontrivial ground ring of two skein modules of the solid torus,
`α ⊗ 1` is not a multiple of `1 ⊗ 1`. -/
theorem longitude_tmul_ne_smul [Nontrivial R] (c : R) :
    solidTorusClass R A (threaded A detForm (1, 0)) ⊗ₜ[R] solidTorusClass R A 1
      ≠ c • (solidTorusClass R A 1 ⊗ₜ[R] solidTorusClass R A 1) := by
  intro h
  have h0 := solidTorusBasis_apply R A 0
  have h1 := solidTorusBasis_apply R A 1
  rw [pow_zero] at h0
  rw [pow_one] at h1
  rw [← h0, ← h1] at h
  have h2 := congrArg (fun x =>
    ((solidTorusBasis R A).tensorProduct (solidTorusBasis R A)).repr x (1, 0)) h
  simp [Module.Basis.tensorProduct_repr_tmul_apply] at h2

/-- A two-sided sequence in an abelian group is determined by a three-term recurrence
`y m = T (y (m - 1)) - y (m - 2)` and its values at `0` and `1`. -/
theorem eq_of_three_term {N : Type*} [AddCommGroup N] (T : N → N) (y z : ℤ → N)
    (hy : ∀ m, y m = T (y (m - 1)) - y (m - 2)) (hz : ∀ m, z m = T (z (m - 1)) - z (m - 2))
    (h0 : y 0 = z 0) (h1 : y 1 = z 1) (m : ℤ) : y m = z m := by
  have key : ∀ m : ℤ, y m = z m ∧ y (m + 1) = z (m + 1) := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have e1 := hy ((i : ℤ) + 1 + 1)
      have e2 := hz ((i : ℤ) + 1 + 1)
      rw [show (i : ℤ) + 1 + 1 - 1 = i + 1 by ring, show (i : ℤ) + 1 + 1 - 2 = i by ring]
        at e1 e2
      rw [e1, e2, ih.1, ih.2]
    | pred i ih =>
      have e1 := hy (-(i : ℤ) + 1)
      have e2 := hz (-(i : ℤ) + 1)
      rw [show -(i : ℤ) + 1 - 1 = -i by ring, show -(i : ℤ) + 1 - 2 = -i - 1 by ring] at e1 e2
      have e1' : y (-(i : ℤ) - 1) = T (y (-i)) - y (-i + 1) := by rw [e1]; abel
      have e2' : z (-(i : ℤ) - 1) = T (z (-i)) - z (-i + 1) := by rw [e2]; abel
      refine ⟨by rw [e1', e2', ih.1, ih.2], ?_⟩
      rw [show -(i : ℤ) - 1 + 1 = -i by ring]
      exact ih.1
  exact (key m).1

/-- The classes `y_{m,n} = A^(mn) (m, n)_T` in the skein module of the solid torus satisfy the
recurrence `α · y_{m-1,n} = y_{m,n} + y_{m-2,n}`, where `α = (1, 0)_T`. -/
theorem longitude_smul_weighted_class (m n : ℤ) :
    threaded A detForm (1, 0) • (((A ^ ((m - 1) * n) : Rˣ) : R) •
        solidTorusClass R A (threaded A detForm (m - 1, n)))
      = ((A ^ (m * n) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (m, n))
        + ((A ^ ((m - 2) * n) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (m - 2, n)) := by
  rw [smul_comm, ← solidTorusClass_mul, threaded_pair_mul, map_add, map_smul, map_smul, smul_add,
    smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  have e1 : threaded A detForm (1 - (m - 1), 0 - n) = threaded A detForm (m - 2, n) := by
    rw [← threaded_pair_neg]
    congr 2 <;> ring
  have e2 : threaded A detForm (1 + (m - 1), 0 + n) = threaded A detForm (m, n) := by
    congr 2 <;> ring
  rw [e1, e2]
  congr 4 <;> ring

end Skein

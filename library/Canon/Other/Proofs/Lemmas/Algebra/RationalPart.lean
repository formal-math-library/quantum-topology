import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Algebra.Algebra.Rat

/-!
# Rational parts

Let `π` be a `ℚ`-linear projection of a `ℚ`-algebra `K` onto `ℚ` and `A₀` a rational subspace
spanning the `K`-module `A`. A rational part of `A` is a `ℚ`-linear map `θ` with
`θ (c • r) = π c • r` on `A₀`. It commutes with `K`-linear maps that respect the rational
subspaces, so a system of linear equations with rational data keeps its solutions under `θ`.
-/

namespace Canon

variable {K : Type*} [CommRing K] [Algebra ℚ K] (π : K →ₗ[ℚ] ℚ)
  {A : Type*} [AddCommGroup A] [Module K A] [Module ℚ A]
  {B : Type*} [AddCommGroup B] [Module K B] [Module ℚ B]

/-- A rational part along `π` of a module spanned by the rational subspace `A₀`. -/
structure IsRationalPart (A₀ : Submodule ℚ A) (θ : A →ₗ[ℚ] A) : Prop where
  span_eq_top : Submodule.span K (A₀ : Set A) = ⊤
  apply_smul : ∀ c : K, ∀ r ∈ A₀, θ (c • r) = π c • r

namespace IsRationalPart

variable {π} {A₀ : Submodule ℚ A} {θ : A →ₗ[ℚ] A} (h : IsRationalPart π A₀ θ)
include h

theorem apply_mem (x : A) : θ x ∈ A₀ := by
  have hx : x ∈ Submodule.span K (A₀ : Set A) := h.span_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul_mem c r hr => rw [h.apply_smul c r hr]; exact A₀.smul_mem _ hr

theorem apply_of_mem (hπ : π 1 = 1) {r : A} (hr : r ∈ A₀) : θ r = r := by
  simpa [hπ] using h.apply_smul 1 r hr

theorem map_apply {B₀ : Submodule ℚ B} {η : B →ₗ[ℚ] B} (h' : IsRationalPart π B₀ η)
    [IsScalarTower ℚ K A] [IsScalarTower ℚ K B] (f : A →ₗ[K] B) (hf : ∀ r ∈ A₀, f r ∈ B₀)
    (x : A) : η (f x) = f (θ x) := by
  have hx : x ∈ Submodule.span K (A₀ : Set A) := h.span_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul_mem c r hr =>
    rw [h.apply_smul c r hr, map_smul, h'.apply_smul c _ (hf r hr), LinearMap.map_smul_of_tower]

/-- A solution of a linear equation with rational data differs from its rational part by a
solution of the homogeneous equation. -/
theorem map_sub_eq_zero {B₀ : Submodule ℚ B} {η : B →ₗ[ℚ] B} (h' : IsRationalPart π B₀ η)
    [IsScalarTower ℚ K A] [IsScalarTower ℚ K B] (hπ : π 1 = 1) (f : A →ₗ[K] B)
    (hf : ∀ r ∈ A₀, f r ∈ B₀) {x : A} (hx : f x ∈ B₀) : f (θ x - x) = 0 := by
  rw [map_sub, ← h.map_apply h' f hf, h'.apply_of_mem hπ hx, sub_self]

end IsRationalPart

end Canon

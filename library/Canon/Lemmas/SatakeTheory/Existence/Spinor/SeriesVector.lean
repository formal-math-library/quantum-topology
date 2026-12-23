import Canon.Lemmas.SatakeTheory.Existence.Spinor.PolarisedBasis

/-!
# Vectors of a lattice that are dual to others

In a free module over Laurent series with the residue of a form, the multiples of the vectors of a
basis by high powers of the variable are orthogonal to any given vectors and dual to another one.

## Main results

* `SatakeTheory.exists_polar_eq_one_of_basis`
-/

open QuadraticMap

namespace SatakeTheory

universe u

/-- **Multiples of a basis vector of the lattice** by high powers of the variable are orthogonal to
given vectors and dual to another. -/
theorem exists_polar_eq_one_of_basis {R A K : Type u} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [Invertible (2 : R)] {T : A}
    {w : K} (hw : w * algebraMap A K T = 1) (hT : ∀ x : A, ∃ r y, x = algebraMap R A r + T * y)
    (hK : ∀ z : K, ∃ (m : ℕ) (a : A), z = w ^ m * algebraMap A K a) {res : K →ₗ[R] R}
    (hres : ∀ a : A, res (algebraMap A K a) = 0) {u : A} (hu : IsUnit u)
    (hres' : ∀ a b : ℕ, res (algebraMap A K (u * T ^ b) * w ^ (a + 1)) = if a = b then 1 else 0)
    {ρ : K →ₗ[R] A} (hρ : ∀ a, ρ (algebraMap A K a) = a) {V : Type u} [AddCommGroup V] [Module R V]
    [Module A V] [Module K V] [IsScalarTower R A V] [IsScalarTower A K V] [IsScalarTower R K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsSymm) {Q : QuadraticForm R V}
    (hQ : ∀ x, 2 * Q x = res (B x x)) {d : ℕ} (b : Module.Basis (Fin d) K V)
    {β : Matrix (Fin d) (Fin d) A} (hβ : IsUnit β.det)
    (hb : ∀ i j, B (b i) (b j) = algebraMap A K (β i j)) (i : Fin d) (F : Finset V) :
    ∃ m : ℕ, (∀ v ∈ F, polar Q (T ^ m • b i) v = 0) ∧ ∃ y, polar Q (T ^ m • b i) y = 1 := by
  obtain ⟨m, -, e, f, -, hF, hD⟩ :=
    exists_isDualSystem_of_basis hw hT hK hres hu hres' hB hQ b hβ hb F 0
  have hL := (isLagrangian_of_basis hw hT hK hres hu hres' hρ hB hQ b hβ hb).isotropic
  have hx : T ^ m • b i ∈ deepPart Q
      ((Submodule.span A (Set.range b)).restrictScalars R) f := by
    rw [hD, Submodule.restrictScalars_mem]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self T) m)
      (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨m, fun v hv => polar_eq_zero_of_mem_deepPart hL hx (hF v hv),
    (algebraMap A K u * w ^ (m + 1)) • ∑ l, algebraMap A K (β⁻¹ i l) • b l, ?_⟩
  have hBs (x y : V) : B x y = B y x := (hB.eq y x).symm
  have hpol (x y : V) : polar Q x y = res (B x y) := by
    refine (isUnit_of_invertible (2 : R)).mul_left_cancel ?_
    rw [polar, mul_sub, mul_sub, hQ, hQ, hQ, map_add B, LinearMap.add_apply, map_add (B x),
      map_add (B y), hBs y x, map_add, map_add, map_add]
    ring
  have h : B (b i) (∑ l, algebraMap A K (β⁻¹ i l) • b l) = algebraMap A K ((β⁻¹ * β) i i) := by
    rw [Matrix.mul_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hBs, hb, smul_eq_mul, map_mul]
  rw [Matrix.nonsing_inv_mul β hβ, Matrix.one_apply_eq, map_one] at h
  rw [hpol, ← algebraMap_smul K (T ^ m), map_smul B, LinearMap.smul_apply, map_smul (B (b i)), h,
    smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc, ← map_mul, mul_comm (T ^ m), hres', if_pos rfl]

end SatakeTheory

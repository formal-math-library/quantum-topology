import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Basic

/-!
# Roots of units in rings with étale sections

In a ring with étale sections, every unit has an `N`-th root if `N` is invertible.
-/

universe u v w

open Polynomial

namespace StatementNotions

/-- A flat algebra which has, for every maximal ideal, a map to a non-zero algebra killed by this
ideal is faithfully flat. -/
theorem Module.FaithfullyFlat.of_forall_exists_algHom {D : Type u} {E : Type v} [CommRing D]
    [CommRing E] [Algebra D E] [Module.Flat D E] (h : ∀ n : Ideal D, n.IsMaximal →
      ∃ (A : Type w) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra D A),
        n ≤ RingHom.ker (algebraMap D A) ∧ Nonempty (E →ₐ[D] A)) : Module.FaithfullyFlat D E := by
  refine ⟨fun n hn htop => ?_⟩
  obtain ⟨A, _, _, _, hA, ⟨g⟩⟩ := h n hn
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at htop
  have h1 : (1 : E) ∈ RingHom.ker g := by
    refine (Ideal.map_le_iff_le_comap.2 fun y hy => ?_ : n.map (algebraMap D E) ≤ _)
      (htop ▸ Submodule.mem_top)
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes]
    exact hA hy
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- In a ring with étale sections, every unit has an `N`-th root if `N` is invertible. -/
theorem HasEtaleSections.exists_pow_eq (D : Type u) [CommRing D] [HasEtaleSections D] {N : ℕ}
    (hN0 : N ≠ 0) (hN : IsUnit (N : D)) (a : Dˣ) : ∃ b : Dˣ, b ^ N = a := by
  obtain ⟨M, hM⟩ := hN.exists_right_inv
  let P : StandardEtalePair D := ⟨X ^ N - C (a : D), monic_X_pow_sub_C _ hN0, 1,
    C (M * ↑a⁻¹) * X, -C (↑a⁻¹ : D), 1, by
      have h₁ : (C (N : D) * C M : D[X]) = 1 := by rw [← C_mul, hM, C_1]
      have h₂ : (C (a : D) * C (↑a⁻¹ : D) : D[X]) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, C_mul, one_pow]
      have h₃ : (X ^ (N - 1) * X : D[X]) = X ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)]
      rw [← h₃]
      linear_combination (X ^ (N - 1) * X * C (↑a⁻¹ : D)) * h₁ + h₂⟩
  have := Module.FaithfullyFlat.of_forall_exists_algHom (D := D) (E := P.Ring) fun n hn => by
    let _ : Field (D ⧸ n) := Ideal.Quotient.field n
    have : NeZero N := ⟨hN0⟩
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap D (AlgebraicClosure (D ⧸ n)) a) (Nat.pos_of_ne_zero hN0)
    refine ⟨AlgebraicClosure (D ⧸ n), inferInstance, inferInstance, inferInstance,
      fun x hx => ?_, ⟨P.lift b ⟨?_, ?_⟩⟩⟩
    · rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply D (D ⧸ n), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    · simp [P, hb]
    · simp [P]
  obtain ⟨s⟩ := nonempty_algHom (C := D) P.Ring
  have h := (P.hasMap_X.map s).1
  have h' : s P.X ^ N = a := by simpa [P, sub_eq_zero] using h
  have hu : IsUnit (s P.X) := (isUnit_pow_iff hN0).1 (h' ▸ a.isUnit)
  exact ⟨hu.unit, Units.ext h'⟩

end StatementNotions

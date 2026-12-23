import Canon.LinearAlgebra.ExteriorPower.DetLine
import Canon.LinearAlgebra.ExteriorPower.DeterminantLine
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests for the determinant line as a type

It is the determinant line of a finite-dimensional space; it is free of rank one for a finite
free module over any nontrivial ring, with the wedge of a basis as a generator; it is the scalars
for the zero module and the module itself for a line; and for a space of infinite dimension it
is the default `⋀^0`.
-/

namespace Module.DetLineSanity

open Module

/-- Over a field, in finite dimension, this is the determinant line `Module.determinantLine`. -/
theorem nonempty_equiv_determinantLine (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Nonempty (detLine K V ≃ₗ[K] determinantLine K V) :=
  ⟨LinearEquiv.refl K _⟩

/-- The determinant line of a finite free module over a nontrivial ring has rank `1`. -/
theorem finrank_detLine (R M : Type*) [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] : finrank R (detLine R M) = 1 :=
  (exteriorPower.finrank_eq R (finrank R M)).trans (Nat.choose_self _)

/-- The determinant line of `ℤ³` has rank `1`, not `3`. -/
theorem finrank_detLine_int_three : finrank ℤ (detLine ℤ (Fin 3 → ℤ)) = 1 :=
  finrank_detLine ℤ (Fin 3 → ℤ)

/-- The determinant line of the plane `ℚ²` has rank `1`, not `2`. -/
theorem finrank_detLine_plane : finrank ℚ (detLine ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_detLine ℚ (Fin 2 → ℚ)

/-- The determinant line of the zero space is the ground field. -/
theorem detLine_of_subsingleton (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Subsingleton V] : Nonempty (detLine K V ≃ₗ[K] K) := by
  have h : finrank K V = 0 := finrank_zero_of_subsingleton
  exact ⟨(LinearEquiv.ofEq (⋀[K]^(finrank K V) V) _ (by rw [h])).trans
    (exteriorPower.zeroEquiv K V)⟩

/-- The determinant line of a line is that line. -/
theorem detLine_of_finrank_eq_one (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (h : finrank K V = 1) : Nonempty (detLine K V ≃ₗ[K] V) :=
  ⟨(LinearEquiv.ofEq (⋀[K]^(finrank K V) V) _ (by rw [h])).trans (exteriorPower.oneEquiv K V)⟩

/-- The wedge of a basis spans the determinant line. -/
theorem span_wedge_basis (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis (Fin (finrank R M)) R M) :
    ∀ x : detLine R M, ∃ c : R, c • (exteriorPower.ιMulti R _ b : detLine R M) = x := by
  intro x
  have hspan := exteriorPower.ιMulti_span_of_span R (finrank R M) M b.span_eq
  have hx : (x : ⋀[R]^(finrank R M) M) ∈ (⊤ : Submodule R (⋀[R]^(finrank R M) M)) := trivial
  rw [← hspan] at hx
  refine Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ hx)
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ∀ i, ∃ j, v i = b j := fun i => by
    obtain ⟨j, hj⟩ := hv ⟨i, rfl⟩
    exact ⟨j, hj.symm⟩
  choose σ hσ using hv'
  obtain rfl : v = b ∘ σ := funext hσ
  rw [SetLike.mem_coe]
  by_cases hinj : Function.Injective σ
  · let τ : Equiv.Perm (Fin (finrank R M)) := Equiv.ofBijective σ hinj.bijective_of_finite
    have h1 : (exteriorPower.ιMulti R (finrank R M)) (b ∘ σ) =
        Equiv.Perm.sign τ • exteriorPower.ιMulti R (finrank R M) b :=
      (exteriorPower.ιMulti R (finrank R M)).map_perm b τ
    rw [h1]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hinj
    rw [(exteriorPower.ιMulti R (finrank R M)).map_eq_zero_of_eq (b ∘ σ) (by simp [hij]) hne]
    exact zero_mem _

/-- The stated default: for a space of infinite dimension the degree is `0`, so the value is the
ground field. -/
theorem detLine_of_not_finite (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (h : ¬ FiniteDimensional K V) : Nonempty (detLine K V ≃ₗ[K] K) := by
  have h0 : finrank K V = 0 := finrank_of_not_finite h
  exact ⟨(LinearEquiv.ofEq (⋀[K]^(finrank K V) V) _ (by rw [h0])).trans
    (exteriorPower.zeroEquiv K V)⟩

end Module.DetLineSanity

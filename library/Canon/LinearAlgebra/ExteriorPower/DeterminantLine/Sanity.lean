import Canon.LinearAlgebra.ExteriorPower.DeterminantLine
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Determinant

/-!
# Tests for the determinant line

The determinant line is one-dimensional; for the zero space it is the ground field and for a line
it is that line; it is spanned by the wedge of any basis, which is not zero; the wedge of a family
is the wedge of a basis scaled by the determinant of the family; and an endomorphism `f` of `V`
acts on the line as multiplication by `det f`, so the line remembers more than its dimension.
-/

namespace Module.DeterminantLineSanity

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- The wedge of a basis spans the top exterior power. -/
lemma span_ιMulti_basis (b : Basis (Fin (finrank K V)) K V) :
    Submodule.span K {exteriorPower.ιMulti K (finrank K V) b} = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span K (finrank K V) V b.span_eq]
  rw [Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ∀ i, ∃ j, v i = b j := fun i => by
    obtain ⟨j, hj⟩ := hv ⟨i, rfl⟩
    exact ⟨j, hj.symm⟩
  choose σ hσ using hv'
  obtain rfl : v = b ∘ σ := funext hσ
  by_cases hinj : Function.Injective σ
  · let τ : Equiv.Perm (Fin (finrank K V)) := Equiv.ofBijective σ hinj.bijective_of_finite
    have h1 : (exteriorPower.ιMulti K (finrank K V)) (b ∘ σ) =
        Equiv.Perm.sign τ • exteriorPower.ιMulti K (finrank K V) b :=
      (exteriorPower.ιMulti K (finrank K V)).map_perm b τ
    rw [SetLike.mem_coe, h1]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hinj
    rw [SetLike.mem_coe, (exteriorPower.ιMulti K (finrank K V)).map_eq_zero_of_eq (b ∘ σ)
      (by simp [hij]) hne]
    exact zero_mem _

/-- The wedge of a basis is not zero in the top exterior power. -/
lemma ιMulti_basis_ne_zero (b : Basis (Fin (finrank K V)) K V) :
    exteriorPower.ιMulti K (finrank K V) b ≠ 0 := by
  intro h
  have h1 := span_ιMulti_basis b
  rw [h, Submodule.span_zero_singleton] at h1
  have h2 : finrank K (⋀[K]^(finrank K V) V) = 0 := by
    rw [← finrank_top K (⋀[K]^(finrank K V) V), ← h1, finrank_bot]
  rw [exteriorPower.finrank_eq, Nat.choose_self] at h2
  exact one_ne_zero h2

/-- In the top exterior power the wedge of a family is the wedge of a basis scaled by the
determinant of the family in that basis. -/
lemma ιMulti_eq_det_smul (b : Basis (Fin (finrank K V)) K V) (v : Fin (finrank K V) → V) :
    exteriorPower.ιMulti K (finrank K V) v = b.det v • exteriorPower.ιMulti K (finrank K V) b := by
  have hω0 := ιMulti_basis_ne_zero b
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (⋀[K]^(finrank K V) V),
      φ (exteriorPower.ιMulti K (finrank K V) b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hω0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hcon)
  obtain ⟨c, hc⟩ : ∃ c : K, c • exteriorPower.ιMulti K (finrank K V) b =
      exteriorPower.ιMulti K (finrank K V) v :=
    Submodule.mem_span_singleton.1 (by rw [span_ιMulti_basis]; trivial)
  have h1 := congrArg (fun g => g v)
    ((φ.compAlternatingMap (exteriorPower.ιMulti K (finrank K V))).eq_smul_basis_det b)
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h1
  rw [← hc, map_smul, smul_eq_mul] at h1
  rw [← hc, mul_right_cancel₀ hφ (h1.trans (mul_comm _ _))]

/-- The wedge `v₀ ∧ ⋯ ∧ v₍ₙ₋₁₎` of `n = dim V` vectors, as an element of the determinant line. -/
noncomputable def wedge (v : Fin (finrank K V) → V) : determinantLine K V :=
  exteriorPower.ιMulti K (finrank K V) v

/-- The map that an endomorphism of `V` induces on the determinant line. -/
noncomputable def detMap (f : V →ₗ[K] V) : determinantLine K V →ₗ[K] determinantLine K V :=
  exteriorPower.map (finrank K V) f

/-- The determinant line is a line: its dimension is `1`. -/
theorem finrank_determinantLine (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : finrank K (determinantLine K V) = 1 :=
  (exteriorPower.finrank_eq K (finrank K V)).trans (Nat.choose_self _)

/-- The determinant line of the plane `ℚ²` has dimension `1`, not `2`. -/
theorem finrank_determinantLine_plane : finrank ℚ (determinantLine ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_determinantLine ℚ (Fin 2 → ℚ)

/-- The determinant line of the zero space is the ground field. -/
theorem determinantLine_of_subsingleton (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Subsingleton V] : Nonempty (determinantLine K V ≃ₗ[K] K) := by
  have h : finrank K V = 0 := finrank_zero_of_subsingleton
  exact ⟨(LinearEquiv.ofEq (⋀[K]^(finrank K V) V) _ (by rw [h])).trans
    (exteriorPower.zeroEquiv K V)⟩

/-- The determinant line of the zero space `PUnit` over `ℚ` is `ℚ`. -/
theorem determinantLine_punit : Nonempty (determinantLine ℚ PUnit ≃ₗ[ℚ] ℚ) :=
  determinantLine_of_subsingleton ℚ PUnit

/-- The determinant line of a line is that line. -/
theorem determinantLine_of_finrank_eq_one (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : finrank K V = 1) : Nonempty (determinantLine K V ≃ₗ[K] V) :=
  ⟨(LinearEquiv.ofEq (⋀[K]^(finrank K V) V) _ (by rw [h])).trans (exteriorPower.oneEquiv K V)⟩

/-- The wedge of a basis of `V` spans the determinant line. -/
theorem span_wedge_basis (b : Basis (Fin (finrank K V)) K V) :
    Submodule.span K {wedge b} = (⊤ : Submodule K (determinantLine K V)) :=
  span_ιMulti_basis b

/-- The wedge of a basis of `V` is not zero. -/
theorem wedge_basis_ne_zero (b : Basis (Fin (finrank K V)) K V) : wedge b ≠ 0 :=
  ιMulti_basis_ne_zero b

/-- The wedge of a family is the wedge of a basis scaled by the determinant of the family. -/
theorem wedge_eq_det_smul (b : Basis (Fin (finrank K V)) K V) (v : Fin (finrank K V) → V) :
    wedge v = b.det v • wedge b :=
  ιMulti_eq_det_smul b v

/-- Exchanging two vectors changes the sign of the wedge. -/
theorem wedge_swap (v : Fin (finrank K V) → V) (i j : Fin (finrank K V)) (hij : i ≠ j) :
    wedge (v ∘ Equiv.swap i j) = -wedge v :=
  (exteriorPower.ιMulti K (finrank K V)).map_swap v hij

/-- An endomorphism `f` of `V` acts on the determinant line as multiplication by `det f`. -/
theorem detMap_apply (f : V →ₗ[K] V) (x : determinantLine K V) :
    detMap f x = LinearMap.det f • x := by
  let b : Basis (Fin (finrank K V)) K V := finBasis K V
  have hx : x ∈ Submodule.span K {wedge b} := by
    rw [span_wedge_basis]; trivial
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul, smul_comm]
  congr 1
  refine (exteriorPower.map_apply_ιMulti f b).trans ?_
  refine (ιMulti_eq_det_smul b (f ∘ b)).trans ?_
  rw [Basis.det_comp, Basis.det_self, mul_one]
  rfl

/-- Doubling `V` multiplies the determinant line of the plane `ℚ²` by `4 = 2²`. -/
theorem detMap_two_smul_plane (x : determinantLine ℚ (Fin 2 → ℚ)) :
    detMap ((2 : ℚ) • LinearMap.id) x = (4 : ℚ) • x := by
  rw [detMap_apply, LinearMap.det_smul, LinearMap.det_id, finrank_fin_fun]
  norm_num

end Module.DeterminantLineSanity

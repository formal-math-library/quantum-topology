import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The characters of a Levi subgroup with two equal blocks

The fundamental weights of type `A` and odd rank `2 m + 1` are a first half, a last half and the
middle one. Let a lattice with such a basis map to the pairs of characters of two groups of type `A`
and rank `m`, and to those of a torus, such that the simple coroots of the two groups are the first
and the last coordinates. Then all pairs of characters lift to the lattice, and pairs of equal ones
lift to characters that are trivial on the torus.

## Main results

* `MainEquivalence.exists_middle_coweight`: the middle fundamental coweight.
* `MainEquivalence.exists_mem_range_of_coord`: pairs of characters.
* `MainEquivalence.mem_range_of_map_eq_zero`: pairs of equal characters.
-/

open Module

namespace MainEquivalence

section Weights

/-- A sequence that starts with zero and has no second differences is linear. -/
theorem eq_smul_of_forall_two_smul {Z : Type*} [AddCommGroup Z] {u : ℕ → Z} {m : ℕ} (h₀ : u 0 = 0)
    (h : ∀ i < m, (2 : ℤ) • u (i + 1) = u i + u (i + 2)) :
    ∀ i ≤ m + 1, u i = (i : ℤ) • u 1
  | 0, _ => by simp [h₀]
  | 1, _ => by simp
  | i + 2, hi => by
    rw [← sub_eq_iff_eq_add'.2 (h i (by omega)), eq_smul_of_forall_two_smul h₀ h (i + 1) (by omega),
      eq_smul_of_forall_two_smul h₀ h i (by omega), smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring

/-- Let a sequence start and end with zero, and have its only second difference in the middle. Then
the sum of a term and of its translate by half the length is the middle term. -/
theorem add_eq_of_forall_two_smul {Z : Type*} [AddCommGroup Z] [Module.Free ℤ Z] {u : ℕ → Z}
    {m : ℕ} (h₀ : u 0 = 0) (h₁ : u (2 * m + 2) = 0)
    (h : ∀ i ≤ 2 * m, i ≠ m → (2 : ℤ) • u (i + 1) = u i + u (i + 2)) {i : ℕ} (hi : i < m) :
    u (i + 1) + u (m + 1 + (i + 1)) = u (m + 1) := by
  have h₂ := eq_smul_of_forall_two_smul h₀ fun i (hi : i < m) => h i (by omega) (by omega)
  have h₃ := eq_smul_of_forall_two_smul (u := fun i => u (2 * m + 2 - i)) h₁
    fun i (hi : i < m) => by
      have := h (2 * m - i) (by omega) (by omega)
      rw [show 2 * m + 2 - (i + 1) = 2 * m - i + 1 by omega, this, add_comm]
      exact congrArg₂ (fun a b => u a + u b) (by omega) (by omega)
  have h₄ : u 1 = u (2 * m + 2 - 1) := smul_right_injective Z (r := ((m + 1 : ℕ) : ℤ)) (by omega)
    ((h₂ (m + 1) le_rfl).symm.trans ((congrArg u (by omega)).trans (h₃ (m + 1) le_rfl)))
  have h₅ := h₃ (m - i) (by omega)
  rw [← h₄] at h₅
  rw [h₂ (i + 1) (by omega), h₂ (m + 1) le_rfl,
    show m + 1 + (i + 1) = 2 * m + 2 - (m - i) by omega, h₅, ← add_smul]
  congr 1
  push_cast [hi.le]
  ring

variable {X : Type*} [AddCommGroup X]

/-- The simple roots of type `A` in the fundamental weights: a root is twice its weight without the
weights of its neighbours. -/
theorem exists_two_smul_eq {N : ℕ} {α : Fin N → X} {ω : Basis (Fin N) ℤ X}
    (hω : ∀ i j, ω.coord j (α i) = CartanMatrix.A N i j) :
    ∃ B : ℕ → X, B 0 = 0 ∧ B (N + 1) = 0 ∧ (∀ j (hj : j < N), B (j + 1) = ω ⟨j, hj⟩) ∧
      ∀ j (hj : j < N), (2 : ℤ) • B (j + 1) = B j + α ⟨j, hj⟩ + B (j + 2) := by
  let B (j : ℕ) : X := if h : 0 < j ∧ j < N + 1 then ω ⟨j - 1, by omega⟩ else 0
  have hB (j) (l : Fin N) : ω.coord l (B j) = if j = l + 1 then 1 else 0 := by
    have := l.2
    by_cases h : 0 < j ∧ j < N + 1
    · simp only [B, dif_pos h, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
        Fin.ext_iff]
      exact if_congr (by omega) rfl rfl
    · simp only [B, dif_neg h, map_zero]
      exact (if_neg (by omega)).symm
  refine ⟨B, by simp [B], by simp [B], fun j hj => dif_pos ⟨by omega, by omega⟩, fun j hj =>
    ω.ext_elem fun l => ?_⟩
  change ω.coord l _ = ω.coord l _
  rw [map_smul, map_add, map_add, hω, hB, hB, hB]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> simp <;> omega

variable {m : ℕ} {α : Fin (2 * m + 1) → X} {ω : Basis (Fin (2 * m + 1)) ℤ X}
  (hω : ∀ i j, ω.coord j (α i) = CartanMatrix.A (2 * m + 1) i j)

include hω

/-- Twice the middle fundamental coweight is a sum of coroots. -/
theorem exists_middle_coweight : ∃ l : X →+ ℤ, ∀ i, l (α i) = if (i : ℕ) = m then 2 else 0 := by
  obtain ⟨B, h₀, h₁, hB, h⟩ := exists_two_smul_eq hω
  let l : X →ₗ[ℤ] ℤ := ω.constr ℤ fun j => min ((j : ℤ) + 1) (2 * m + 1 - j)
  have hl (j : ℕ) (hj : j < 2 * m + 3) : l (B j) = min (j : ℤ) (2 * m + 2 - j) := by
    obtain _ | j := j
    · rw [h₀, map_zero]
      simp
      omega
    obtain rfl | hj : j = 2 * m + 1 ∨ j < 2 * m + 1 := by omega
    · rw [h₁, map_zero]
      simp
      omega
    · rw [hB j (by omega)]
      refine (ω.constr_basis ℤ _ _).trans ?_
      push_cast
      congr 1
      ring
  refine ⟨l.toAddMonoidHom, fun ⟨i, hi⟩ => ?_⟩
  have h' := congrArg l (h i hi)
  rw [map_smul, map_add, map_add, hl _ (by omega), hl _ (by omega), hl _ (by omega)] at h'
  change l (α ⟨i, hi⟩) = _
  simp only [smul_eq_mul] at h' ⊢
  push_cast at h'
  split_ifs <;> omega

/-- A homomorphism that is zero on the simple roots of type `A` other than the middle one takes the
same value at the middle fundamental weight and at the sum of two weights from the two halves. -/
theorem map_add_map_eq_of_basis {Z : Type*} [AddCommGroup Z] [Module.Free ℤ Z] (g : X →+ Z)
    (hg : ∀ i : Fin (2 * m + 1), (i : ℕ) ≠ m → g (α i) = 0) (i : Fin m) :
    g (ω ⟨i, by omega⟩) + g (ω ⟨m + 1 + i, by omega⟩) = g (ω ⟨m, by omega⟩) := by
  obtain ⟨B, h₀, h₁, hB, h⟩ := exists_two_smul_eq hω
  have := add_eq_of_forall_two_smul (u := fun j => g (B j)) ((congrArg g h₀).trans (map_zero g))
    ((congrArg g h₁).trans (map_zero g)) (fun j hj hj' => by
      rw [← map_zsmul, h j (by omega), map_add, map_add, hg ⟨j, by omega⟩ hj', add_zero]) i.2
  rwa [hB i (by omega), ← add_assoc, hB (m + 1 + i) (by omega), hB m (by omega)] at this

end Weights

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {m : ℕ}
  {ω : Basis (Fin m) ℤ X} {ω' : Basis (Fin (2 * m + 1)) ℤ Y} {f : Y →+ (X × X) × Z}
  (h₁ : ∀ (i : Fin m) y, ω'.coord ⟨i, by omega⟩ y = ω.coord i (f y).1.1)
  (h₂ : ∀ (i : Fin m) y, ω'.coord ⟨m + 1 + i, by omega⟩ y = ω.coord i (f y).1.2)

include h₁ h₂

/-- The first fundamental weights restrict to those of the first group. -/
theorem fst_map_first (i : Fin m) : (f (ω' ⟨i, by omega⟩)).1 = (ω i, 0) := by
  refine Prod.ext (ω.ext_elem fun j => (h₁ j _).symm.trans ?_)
    (ω.ext_elem fun j => (h₂ j _).symm.trans ?_)
  · simp [Finsupp.single_apply, Fin.ext_iff]
  · simp [Finsupp.single_apply, Fin.ext_iff]
    omega

/-- The last fundamental weights restrict to those of the second group. -/
theorem fst_map_last (i : Fin m) : (f (ω' ⟨m + 1 + i, by omega⟩)).1 = (0, ω i) := by
  refine Prod.ext (ω.ext_elem fun j => (h₁ j _).symm.trans ?_)
    (ω.ext_elem fun j => (h₂ j _).symm.trans ?_)
  · simp [Finsupp.single_apply, Fin.ext_iff]
    omega
  · simp [Finsupp.single_apply, Fin.ext_iff]

/-- The middle fundamental weight restricts to zero. -/
theorem fst_map_middle : (f (ω' ⟨m, by omega⟩)).1 = 0 := by
  refine Prod.ext (ω.ext_elem fun j => (h₁ j _).symm.trans ?_)
    (ω.ext_elem fun j => (h₂ j _).symm.trans ?_)
  · simp [Finsupp.single_apply, Fin.ext_iff]
    omega
  · simp [Finsupp.single_apply, Fin.ext_iff]
    omega

/-- All pairs of characters of the two groups lift to the lattice. -/
theorem exists_mem_range_of_coord (x : X × X) : ∃ c, (x, c) ∈ f.range := by
  let g := ((AddMonoidHom.fst (X × X) Z).comp f).toIntLinearMap
  have h : LinearMap.range g = ⊤ := by
    rw [eq_top_iff, ← (ω.prod ω).span_eq, Submodule.span_le]
    rintro _ ⟨i | i, rfl⟩
    · exact ⟨_, (fst_map_first h₁ h₂ i).trans (by simp)⟩
    · exact ⟨_, (fst_map_last h₁ h₂ i).trans (by simp)⟩
  obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 h x
  exact ⟨(f y).2, y, rfl⟩

/-- Pairs of equal characters of the two groups lift to characters that are trivial on the torus, if
the simple roots other than the middle one are trivial on it. -/
theorem mem_range_of_map_eq_zero [Module.Free ℤ Z] {α : Fin (2 * m + 1) → Y}
    (hω : ∀ i j, ω'.coord j (α i) = CartanMatrix.A (2 * m + 1) i j)
    (hf : ∀ i : Fin (2 * m + 1), (i : ℕ) ≠ m → (f (α i)).2 = 0) (x : X) :
    ((x, x), 0) ∈ f.range := by
  let g : X →ₗ[ℤ] (X × X) × Z := (LinearMap.id.prod LinearMap.id).prod 0
  have h : ⊤ ≤ (LinearMap.range f.toIntLinearMap).comap g := by
    rw [← ω.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨ω' ⟨i, by omega⟩ + ω' ⟨m + 1 + i, by omega⟩ - ω' ⟨m, by omega⟩, ?_⟩
    change f _ = ((ω i, ω i), 0)
    rw [map_sub, map_add]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sub, Prod.fst_add, fst_map_first h₁ h₂, fst_map_last h₁ h₂, fst_map_middle h₁ h₂]
      simp
    · exact sub_eq_zero.2 (map_add_map_eq_of_basis hω ((AddMonoidHom.snd (X × X) Z).comp f) hf i)
  exact h (Submodule.mem_top (x := x))

end MainEquivalence

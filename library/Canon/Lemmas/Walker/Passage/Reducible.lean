/-
The derivative of a stratified isotopy at an abelian representation.
-/
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.Walker.Passage.VelocityMap

/-!
# Smooth maps that fix the reducible representations

A stratified isotopy fixes every reducible representation.  So its derivative at a representation
by diagonal matrices fixes the velocities of curves of reducible representations, and by linearity
also their sums: the crossed homomorphisms whose off-diagonal part is principal.

## Main results

* `ComparisonTheorems.Walker.exists_eq_coboundaryMap_add`: the form of these crossed homomorphisms.
* `ComparisonTheorems.Walker.hasVelocity_of_reducible`: these velocities are fixed.
-/

open Matrix SU2Rep
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-! ### Diagonal matrices -/

/-- A representation by diagonal matrices is reducible, and so are its conjugates. -/
theorem not_isIrreducible_conj_of_diag (h₀ : ∀ γ, (ρ₀ γ).1 0 1 = 0)
    (g : specialUnitaryGroup (Fin 2) ℂ) : ¬SU2Rep.IsIrreducible (SU2Rep.conj g ρ₀) := fun h => by
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 h
  have h1 := congrArg (MulAut.conj g) (mul_comm_of_apply_zero_one_eq_zero (h₀ γ) (h₀ δ))
  rw [map_mul, map_mul] at h1
  exact hne h1

/-- A representation by diagonal matrices is reducible. -/
theorem not_isIrreducible_of_diag (h₀ : ∀ γ, (ρ₀ γ).1 0 1 = 0) : ¬SU2Rep.IsIrreducible ρ₀ := by
  have h1 : SU2Rep.conj 1 ρ₀ = ρ₀ := by
    ext1 γ
    simp [SU2Rep.conj]
  exact h1 ▸ not_isIrreducible_conj_of_diag h₀ 1

/-- A diagonal matrix of `su(2)` is a real multiple of `diag (i, -i)`. -/
theorem eq_smul_diagI {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (h : X 0 1 = 0) :
    X = (X 0 0).im • diagI.1 := by
  rw [← su2Mat_su2Coord hX]
  have h1 : (X 0 1).re = 0 ∧ (X 0 1).im = 0 := by simp [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat, su2Coord, coe_diagI, h1]

/-- Conjugation by a diagonal matrix of `SU(2)` multiplies the upper right entry by the square of
the upper left entry of this matrix, and keeps the upper left entry. -/
theorem conj_apply_of_diag {A : specialUnitaryGroup (Fin 2) ℂ} (hA : A.1 0 1 = 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.1 * X * (A⁻¹).1) 0 1 = A.1 0 0 ^ 2 * X 0 1 ∧ (A.1 * X * (A⁻¹).1) 0 0 = X 0 0 := by
  obtain ⟨h1, h2, h3⟩ := su2_normal_form A
  rw [hA, star_zero, neg_zero] at h2
  have h4 : A.1 0 0 * (starRingEnd ℂ) (A.1 0 0) = 1 := by
    rw [hA] at h3
    have := Complex.mul_conj (A.1 0 0)
    simp only [map_zero, add_zero] at h3
    rw [h3] at this
    simpa using this
  rw [coe_inv]
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, hA, h1, h2]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, hA]
    linear_combination X 0 0 * h4

/-! ### Velocities of reducible representations -/

/-- The conjugates of a representation by a curve through `1` with velocity `-C` have the principal
crossed homomorphism of `C` as velocity. -/
theorem hasVelocity_conj (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ su2) :
    HasVelocity (fun t => SU2Rep.conj (su2Curve (su2Coord (-C)) t) ρ₀) (coboundaryMap ρ₀ C) := by
  have hC' : -C ∈ su2 := su2.neg_mem hC
  have h1 : ∀ i j, HasDerivAt (fun t => (su2Curve (su2Coord (-C)) t).1 i j) ((-C) i j) 0 := by
    intro i j
    have := hasDerivAt_su2Curve (su2Coord (-C)) i j
    rwa [su2Mat_su2Coord hC'] at this
  have h2 : HasVelocity (fun t => SU2Rep.conj (su2Curve (su2Coord (-C)) t) ρ₀) _ :=
    hasVelocity_of_hasDerivAt fun γ i j => hasDerivAt_mul_apply (hasDerivAt_mul_apply h1
      (h := fun _ => ρ₀ γ) (E := 0) fun i j => by simpa using hasDerivAt_const (0 : ℝ) _)
      (hasDerivAt_inv_apply h1) i j
  refine cast (congrArg _ (funext fun γ => ?_)) h2
  have h3 : star (-C) = C := hC'.1.trans (neg_neg C)
  have h4 : SU2Rep.conj 1 ρ₀ γ = ρ₀ γ := by simp [SU2Rep.conj]
  have h5 : coboundaryMap ρ₀ C γ = (ρ₀ γ).1 * C * (ρ₀ γ)⁻¹.1 - C := rfl
  have h6 := coe_mul_coe_inv (ρ₀ γ)
  simp only [su2Curve_zero, h3, h4, h5, inv_one, one_mul, OneMemClass.coe_one, mul_one, mul_zero,
    add_zero, add_mul, neg_mul]
  rw [mul_assoc C, h6, mul_one]
  abel

/-- Along the products of the matrices of a representation by diagonal matrices with
`diag (exp (i t w), exp (-i t w))` the velocity is `w` times `diag (i, -i)`. -/
theorem exists_hasVelocity_diag (h₀ : ∀ γ, (ρ₀ γ).1 0 1 = 0) (w : Additive Γ →+ ℝ) :
    ∃ ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ, ρ 0 = ρ₀ ∧ (∀ t γ, (ρ t γ).1 0 1 = 0) ∧
      HasVelocity ρ fun γ => w (Additive.ofMul γ) • diagI.1 := by
  have hT : ∀ t, (torus t).1 0 1 = 0 := fun t => (torus_apply t).2.1
  refine ⟨fun t => ⟨⟨fun γ => ρ₀ γ * torus (t * w (Additive.ofMul γ)), by simp [torus_zero]⟩,
    fun γ δ => ?_⟩, ?_, fun t γ => ?_, ?_⟩
  · change ρ₀ (γ * δ) * torus (t * w (Additive.ofMul γ + Additive.ofMul δ)) =
      ρ₀ γ * torus (t * w (Additive.ofMul γ)) * (ρ₀ δ * torus (t * w (Additive.ofMul δ)))
    rw [map_mul, map_add, mul_add, torus_add, mul_assoc, mul_assoc, ← mul_assoc (ρ₀ δ),
      mul_comm_of_apply_zero_one_eq_zero (h₀ δ) (hT _), mul_assoc]
  · ext1 γ
    change ρ₀ γ * torus (0 * w (Additive.ofMul γ)) = ρ₀ γ
    rw [zero_mul, torus_zero, mul_one]
  · change ((ρ₀ γ).1 * (torus (t * w (Additive.ofMul γ))).1) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hT, h₀]
  · refine cast (congrArg _ (funext fun γ => ?_))
      (hasVelocity_of_hasDerivAt fun γ i j =>
        hasDerivAt_mul_torus (ρ₀ γ).1 (w (Additive.ofMul γ)) i j)
    change (ρ₀ γ).1 * (w (Additive.ofMul γ) • diagI.1) *
      (ρ₀ γ * torus (0 * w (Additive.ofMul γ)))⁻¹.1 = w (Additive.ofMul γ) • diagI.1
    have h2 : (ρ₀ γ).1 * diagI.1 = diagI.1 * (ρ₀ γ).1 :=
      congrArg Subtype.val (mul_comm_of_apply_zero_one_eq_zero (h₀ γ) diagI_apply.2.1)
    rw [zero_mul, torus_zero, mul_one, mul_smul_comm, smul_mul_assoc, h2, mul_assoc,
      coe_mul_coe_inv, mul_one]

/-- At a representation by diagonal matrices a crossed homomorphism whose off-diagonal part is
principal is the sum of a principal one and of a homomorphism into the diagonal matrices. -/
theorem exists_eq_coboundaryMap_add (h₀ : ∀ γ, (ρ₀ γ).1 0 1 = 0)
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ cocycles ρ₀) {c : ℂ}
    (hc : ∀ γ, X γ 0 1 = c * ((ρ₀ γ).1 0 0 ^ 2 - 1)) :
    ∃ w : Additive Γ →+ ℝ, X = coboundaryMap ρ₀ (su2Mat 0 c.re c.im) +
      fun γ => w (Additive.ofMul γ) • diagI.1 := by
  set C : Matrix (Fin 2) (Fin 2) ℂ := su2Mat 0 c.re c.im with hC
  have hC01 : C 0 1 = c := by simp [C, su2Mat, Complex.re_add_im]
  have hW : X - coboundaryMap ρ₀ C ∈ cocycles ρ₀ :=
    Submodule.sub_mem _ hX (coboundaries_le_cocycles _ ⟨C, su2Mat_mem _ _ _, rfl⟩)
  have hW01 : ∀ γ, (X - coboundaryMap ρ₀ C) γ 0 1 = 0 := fun γ => by
    change X γ 0 1 - (((ρ₀ γ).1 * C * (ρ₀ γ)⁻¹.1) 0 1 - C 0 1) = 0
    rw [hc, (conj_apply_of_diag (h₀ γ) C).1, hC01]
    ring
  refine ⟨AddMonoidHom.mk' (fun γ => ((X - coboundaryMap ρ₀ C) γ.toMul 0 0).im) fun γ δ => ?_, ?_⟩
  · have h1 : (X - coboundaryMap ρ₀ C) (γ.toMul * δ.toMul) 0 0 =
        (X - coboundaryMap ρ₀ C) γ.toMul 0 0 +
          ((ρ₀ γ.toMul).1 * (X - coboundaryMap ρ₀ C) δ.toMul * (ρ₀ γ.toMul)⁻¹.1) 0 0 := by
      rw [hW.2 γ.toMul δ.toMul]
      rfl
    rw [(conj_apply_of_diag (h₀ _) _).2] at h1
    exact (congrArg Complex.im h1).trans (Complex.add_im _ _)
  · rw [← sub_eq_iff_eq_add']
    funext γ
    exact eq_smul_diagI (hW.1 γ) (hW01 γ)

/-- The derivative of a smooth map that fixes the reducible representations, at a representation by
diagonal matrices, fixes the crossed homomorphisms whose off-diagonal part is principal. -/
theorem hasVelocity_of_reducible
    {φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : IsSmoothFamily φ) {s : ℝ}
    (hs : ∀ ρ, ¬SU2Rep.IsIrreducible ρ → φ s ρ = ρ)
    {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ} {X : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasVelocity ρ X) (h₀ : ∀ γ, (ρ 0 γ).1 0 1 = 0) {c : ℂ}
    (hc : ∀ γ, X γ 0 1 = c * ((ρ 0 γ).1 0 0 ^ 2 - 1)) :
    HasVelocity (fun t => φ s (ρ t)) X := by
  obtain ⟨L, hL⟩ := hφ.exists_velocityMap s (ρ 0)
  obtain ⟨w, hw⟩ := exists_eq_coboundaryMap_add h₀ h.mem_cocycles hc
  have hfix : ∀ (κ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ) Y, κ 0 = ρ 0 →
      (∀ t, ¬SU2Rep.IsIrreducible (κ t)) → HasVelocity κ Y → L Y = Y := by
    intro κ Y h0 hκ hY
    have h1 := hL κ Y h0 hY
    simp only [hs _ (hκ _)] at h1
    exact h1.unique hY
  have h1 := hfix _ _ (by ext1 γ; simp [su2Curve_zero, SU2Rep.conj])
    (fun t => not_isIrreducible_conj_of_diag h₀ _) (hasVelocity_conj (ρ 0) (su2Mat_mem 0 c.re c.im))
  obtain ⟨κ, hκ0, hκ, hκw⟩ := exists_hasVelocity_diag h₀ w
  have h2 := hfix κ _ hκ0 (fun t => not_isIrreducible_of_diag (hκ t)) hκw
  have h3 : L X = X := by rw [hw, map_add, h1, h2]
  exact h3 ▸ hL ρ X rfl h

end ComparisonTheorems.Walker

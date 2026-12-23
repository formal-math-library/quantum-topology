/-
Matrices of determinant one that agree up to sign and a small error.
-/
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Frame
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nearness up to sign in `SL(2, ℂ)`

The Frobenius norm on the matrices of determinant one, the inclusion of `SL(2, ℝ)`, and the
relation “equal up to sign and an error of size at most `η`”, with its behaviour under products
and inverses.  These are used to compare representations of surface groups with Fuchsian ones.
-/

open Matrix
open scoped MatrixGroups Matrix.Norms.Frobenius

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- The inclusion of the real matrices of determinant one into the complex ones. -/
def complexify : SL(2, ℝ) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map Complex.ofRealHom

@[simp]
theorem complexify_apply (m : SL(2, ℝ)) (i j : Fin 2) : complexify m i j = (m i j : ℂ) := rfl

@[simp]
theorem complexify_neg (m : SL(2, ℝ)) : complexify (-m) = -complexify m := by
  ext i j; simp

/-- The Frobenius norm of a matrix of determinant one. -/
def size {𝕜 : Type*} [RCLike 𝕜] (g : SL(2, 𝕜)) : ℝ := ‖(g : Matrix (Fin 2) (Fin 2) 𝕜)‖

section size

variable {𝕜 : Type*} [RCLike 𝕜] (g h : SL(2, 𝕜))

theorem norm_sq_eq (M : Matrix (Fin 2) (Fin 2) 𝕜) :
    ‖M‖ ^ 2 = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Fin.sum_univ_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]
  ring

theorem norm_apply_le (M : Matrix (Fin 2) (Fin 2) 𝕜) (i j : Fin 2) : ‖M i j‖ ≤ ‖M‖ := by
  have h := norm_sq_eq M
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h]
  fin_cases i <;> fin_cases j <;> simp <;>
    nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]

/-- The square of the size is the sum of the squares of the entries. -/
theorem size_sq : size g ^ 2 = ‖g 0 0‖ ^ 2 + ‖g 0 1‖ ^ 2 + ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 :=
  norm_sq_eq _

theorem size_nonneg : 0 ≤ size g := norm_nonneg _

@[simp]
theorem size_neg : size (-g) = size g := by simp [size]

theorem size_mul_le : size (g * h) ≤ size g * size h := by
  simpa [size] using norm_mul_le (g : Matrix (Fin 2) (Fin 2) 𝕜) (h : Matrix (Fin 2) (Fin 2) 𝕜)

@[simp]
theorem size_inv : size g⁻¹ = size g := by
  refine (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).1 ?_
  rw [size_sq, size_sq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp; ring

theorem two_le_size_sq : 2 ≤ size g ^ 2 := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  have h1 : (1 : ℝ) ≤ ‖g 0 0‖ * ‖g 1 1‖ + ‖g 0 1‖ * ‖g 1 0‖ := by
    calc (1 : ℝ) = ‖g 0 0 * g 1 1 - g 0 1 * g 1 0‖ := by rw [hd, norm_one]
      _ ≤ ‖g 0 0 * g 1 1‖ + ‖g 0 1 * g 1 0‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul, norm_mul]
  rw [size_sq]
  nlinarith [sq_nonneg (‖g 0 0‖ - ‖g 1 1‖), sq_nonneg (‖g 0 1‖ - ‖g 1 0‖)]

theorem one_le_size : 1 ≤ size g := by
  nlinarith [two_le_size_sq g, size_nonneg g]

theorem size_one_sq : size (1 : SL(2, 𝕜)) ^ 2 = 2 := by
  rw [size_sq]; simp; norm_num

theorem size_one_le : size (1 : SL(2, 𝕜)) ≤ 3 / 2 := by
  nlinarith [size_one_sq (𝕜 := 𝕜), size_nonneg (1 : SL(2, 𝕜))]

end size

@[simp]
theorem size_complexify (m : SL(2, ℝ)) : size (complexify m) = size m := by
  refine (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).1 ?_
  simp [size_sq]

/-- Two matrices of determinant one are equal up to sign and an error of at most `η`. -/
def SignNear (g h : SL(2, ℂ)) (η : ℝ) : Prop :=
  ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - h‖ ≤ η ∨ ‖(g : Matrix (Fin 2) (Fin 2) ℂ) + h‖ ≤ η

namespace SignNear

variable {g h k g' h' : SL(2, ℂ)} {η η' : ℝ}

theorem refl (g : SL(2, ℂ)) {η : ℝ} (hη : 0 ≤ η) : SignNear g g η := Or.inl (by simp [hη])

theorem nonneg (H : SignNear g h η) : 0 ≤ η :=
  H.elim (le_trans (norm_nonneg _)) (le_trans (norm_nonneg _))

theorem mono (H : SignNear g h η) (hη : η ≤ η') : SignNear g h η' :=
  H.imp (fun e => e.trans hη) fun e => e.trans hη

theorem symm (H : SignNear g h η) : SignNear h g η :=
  H.imp (fun e => by rwa [norm_sub_rev]) fun e => by rwa [add_comm]

theorem neg_right (H : SignNear g h η) : SignNear g (-h) η := by
  rcases H with e | e
  · exact Or.inr (by simpa [← sub_eq_add_neg] using e)
  · exact Or.inl (by simpa using e)

theorem neg_left (H : SignNear g h η) : SignNear (-g) h η := H.symm.neg_right.symm

theorem exists_norm_sub_le (H : SignNear g h η) :
    ∃ h₁ : SL(2, ℂ), (h₁ = h ∨ h₁ = -h) ∧ ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - h₁‖ ≤ η :=
  H.elim (fun e => ⟨h, Or.inl rfl, e⟩) fun e => ⟨-h, Or.inr rfl, by simpa using e⟩

theorem of_norm_sub_le (h₁ : SL(2, ℂ)) (hh : h₁ = h ∨ h₁ = -h)
    (e : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - h₁‖ ≤ η) : SignNear g h η := by
  rcases hh with rfl | rfl
  · exact Or.inl e
  · exact neg_neg h ▸ SignNear.neg_right (h := -h) (Or.inl e)

theorem trans (H : SignNear g h η) (H' : SignNear h k η') : SignNear g k (η + η') := by
  obtain ⟨h₁, hh, e⟩ := H.exists_norm_sub_le
  have H'' : SignNear h₁ k η' := by
    rcases hh with rfl | rfl
    · exact H'
    · exact H'.neg_left
  obtain ⟨k₁, hk, e'⟩ := H''.exists_norm_sub_le
  exact of_norm_sub_le k₁ hk ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e e'))

theorem size_le (H : SignNear g h η) : size g ≤ size h + η := by
  obtain ⟨h₁, hh, e⟩ := H.exists_norm_sub_le
  have : size h₁ = size h := by rcases hh with rfl | rfl <;> simp
  have := norm_le_norm_add_norm_sub' (g : Matrix (Fin 2) (Fin 2) ℂ) (h₁ : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [size] at *
  linarith

theorem norm_apply_sub_le (H : SignNear g h η) :
    (∀ i j, ‖g i j - h i j‖ ≤ η) ∨ ∀ i j, ‖g i j + h i j‖ ≤ η :=
  H.imp (fun e i j => (norm_apply_le _ i j).trans e) fun e i j => (norm_apply_le _ i j).trans e

theorem mul_left (H : SignNear g h η) (k : SL(2, ℂ)) : SignNear (k * g) (k * h) (size k * η) := by
  refine H.imp (fun e => ?_) fun e => ?_
  · simp only [Matrix.SpecialLinearGroup.coe_mul, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  · simp only [Matrix.SpecialLinearGroup.coe_mul, ← mul_add]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))

theorem mul_right (H : SignNear g h η) (k : SL(2, ℂ)) : SignNear (g * k) (h * k) (η * size k) := by
  refine H.imp (fun e => ?_) fun e => ?_
  · simp only [Matrix.SpecialLinearGroup.coe_mul, ← sub_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  · simp only [Matrix.SpecialLinearGroup.coe_mul, ← add_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

theorem mul (H : SignNear g h η) (H' : SignNear g' h' η') :
    SignNear (g * g') (h * h') (η * (size h' + η') + size h * η') :=
  ((H.mul_right g').trans (H'.mul_left h)).mono <| by
    gcongr
    · exact H.nonneg
    · exact H'.size_le

theorem inv (H : SignNear g h η) : SignNear g⁻¹ h⁻¹ η := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ‖M.adjugate‖ = ‖M‖ := fun M => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, norm_sq_eq, Matrix.adjugate_fin_two]
    simp; ring
  refine H.imp (fun e => ?_) fun e => ?_
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
    refine le_of_eq_of_le ?_ e
    rw [← key ((g : Matrix (Fin 2) (Fin 2) ℂ) - h)]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
    refine le_of_eq_of_le ?_ e
    rw [← key ((g : Matrix (Fin 2) (Fin 2) ℂ) + h)]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring

end SignNear

/-- The real diagonal matrix of the translation by the length `s` along the vertical line. -/
def realTranslation (s : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (s / 2), 0; 0, Real.exp (-(s / 2))], by
    simp [Matrix.det_fin_two, ← Real.exp_add]⟩

theorem complexify_realTranslation (s : ℝ) :
    complexify (realTranslation s) = Hyperbolic.GoodPants.axisShift s := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [complexify_apply]
  fin_cases i <;> fin_cases j <;>
    simp [realTranslation, Hyperbolic.GoodPants.coe_axisShift]

theorem realTranslation_add (s t : ℝ) :
    realTranslation (s + t) = realTranslation s * realTranslation t := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [realTranslation, ← Real.exp_add] <;> ring_nf

theorem realTranslation_zero : realTranslation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realTranslation]

theorem realTranslation_neg (s : ℝ) : realTranslation (-s) = (realTranslation s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← realTranslation_add, neg_add_cancel, realTranslation_zero])

/-- The rotation by the angle `2 θ` about the base point, in the real hyperbolic plane. -/
def rotation (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    simp [Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]⟩

theorem rotation_add (θ φ : ℝ) : rotation (θ + φ) = rotation θ * rotation φ := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Real.cos_add, Real.sin_add] <;> ring

theorem rotation_zero : rotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

theorem size_rotation_sq (θ : ℝ) : size (rotation θ) ^ 2 = 2 := by
  rw [size_sq]; simp [rotation]; nlinarith [Real.cos_sq_add_sin_sq θ]

end SurfaceSubgroups.NearlyFuchsian

end

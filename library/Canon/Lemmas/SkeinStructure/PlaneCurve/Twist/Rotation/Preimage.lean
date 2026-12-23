/-
Preimages of subspaces under a choice of coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets

/-!
# Preimages under a choice of coordinates

The projector of the preimage of a subspace under a choice of coordinates is that of the subspace
with an identity on the other coordinates, so taking preimages is regular both ways and keeps
constructibility and the Euler characteristic.

## Main definitions

* `SkeinStructure.PlaneCurve.selectMatrix`: the matrix of a choice of coordinates.

## Main results

* `SkeinStructure.PlaneCurve.subspaceCoord_comap_funLeft`: the projector of a preimage.
* `SkeinStructure.PlaneCurve.isConstructible_image_comap_funLeft`,
  `SkeinStructure.PlaneCurve.subspaceChi_image_comap_funLeft`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : κ → ι}

/-- The matrix choosing the coordinates `ρ`. -/
def selectMatrix (ρ : κ → ι) : Matrix κ ι ℂ :=
  Matrix.of fun a i => if ρ a = i then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
/-- The matrix reads off the chosen coordinates. -/
theorem selectMatrix_mulVec (v : ι → ℂ) : selectMatrix ρ *ᵥ v = v ∘ ρ := by
  funext a
  simp [selectMatrix, Matrix.mulVec, dotProduct]

omit [Fintype κ] in
/-- An injective choice of coordinates has orthonormal rows. -/
theorem selectMatrix_mul_transpose (hρ : Function.Injective ρ) :
    selectMatrix ρ * (selectMatrix ρ)ᵀ = 1 := by
  ext a b
  simp [selectMatrix, Matrix.mul_apply, Matrix.one_apply, hρ.eq_iff, eq_comm]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- The matrix is real. -/
theorem conjTranspose_selectMatrix : (selectMatrix ρ)ᴴ = (selectMatrix ρ)ᵀ := by
  ext i a
  simp [selectMatrix, Matrix.conjTranspose_apply, apply_ite]

/-- The projector of a preimage under a choice of coordinates. -/
theorem subspaceCoord_comap_funLeft (hρ : Function.Injective ρ) (W : Submodule ℂ (κ → ℂ)) :
    subspaceCoord (W.comap (LinearMap.funLeft ℂ ℂ ρ)) = matrixCoord
      (1 - (selectMatrix ρ)ᵀ * (1 - toMatrix (subspaceCoord W)) * selectMatrix ρ) := by
  set R := selectMatrix ρ
  set p := toMatrix (subspaceCoord W)
  have hR : R * Rᵀ = 1 := selectMatrix_mul_transpose hρ
  have hD : (1 - p) * (1 - p) = 1 - p := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      toMatrix_subspaceCoord_mul_self W, sub_self, sub_zero]
  have hidem : Rᵀ * (1 - p) * R * (Rᵀ * (1 - p) * R) = Rᵀ * (1 - p) * R := by
    generalize 1 - p = D at hD ⊢
    rw [show Rᵀ * D * R * (Rᵀ * D * R) = Rᵀ * (D * (R * Rᵀ) * D) * R by
      simp only [Matrix.mul_assoc], hR, Matrix.mul_one, hD]
  refine subspaceCoord_eq_matrixCoord _ ?_ ?_ fun v => ?_
  · generalize Rᵀ * (1 - p) * R = E at hidem ⊢
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem]
    abel
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      conjTranspose_toMatrix_subspaceCoord, ← conjTranspose_selectMatrix,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [Submodule.mem_comap, ← toMatrix_subspaceCoord_mulVec_eq_self_iff,
      show LinearMap.funLeft ℂ ℂ ρ v = R *ᵥ v from (selectMatrix_mulVec v).symm, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_self, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (R * Rᵀ) *ᵥ ((1 - p) *ᵥ (R *ᵥ v)) = 0 := by
        rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      rw [hR, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h'
      exact h'.symm
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self, Matrix.mulVec_zero]

/-- Back from the projector of a preimage. -/
theorem subspaceCoord_of_comap_funLeft (hρ : Function.Injective ρ) (W : Submodule ℂ (κ → ℂ)) :
    matrixCoord (selectMatrix ρ * toMatrix (subspaceCoord (W.comap (LinearMap.funLeft ℂ ℂ ρ))) *
      (selectMatrix ρ)ᵀ) = subspaceCoord W := by
  have hR := selectMatrix_mul_transpose hρ
  rw [subspaceCoord_comap_funLeft hρ, toMatrix_matrixCoord, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul,
    Matrix.mul_assoc, hR, Matrix.mul_one, sub_sub_cancel]
  exact matrixCoord_toMatrix _

/-- Preimages under a choice of coordinates keep constructibility. -/
theorem isConstructible_image_comap_funLeft (hρ : Function.Injective ρ)
    {S : Set (Submodule ℂ (κ → ℂ))} (hS : IsConstructible (subspaceCoord '' S)) :
    IsConstructible (subspaceCoord '' ((fun W => W.comap (LinearMap.funLeft ℂ ℂ ρ)) '' S)) := by
  let A : Matrix κ ι (MvPolynomial (ι × ι × Bool) ℂ) := (selectMatrix ρ).map MvPolynomial.C
  let B := A * genericMatrix ι ι * Aᵀ
  have hg : IsRegularOn (fun x : ι × ι × Bool → ℝ =>
      matrixCoord (selectMatrix ρ * toMatrix x * (selectMatrix ρ)ᵀ)) univ :=
    isRegularOn_matrixCoord fun i k => by
      simp only [Matrix.mul_apply]
      exact IsRationalOn.sum _ fun a _ => (IsRationalOn.sum _ fun b _ =>
        (IsRationalOn.const _ _).mul (isRationalOn_toMatrix id _ b a)).mul (IsRationalOn.const _ _)
  have hC : ∀ (x : ι × ι × Bool → ℝ), A.map (MvPolynomial.eval fun i => (x i : ℂ)) =
      selectMatrix ρ := fun x => Matrix.ext fun i k => by simp [A]
  have hCt : ∀ (x : ι × ι × Bool → ℝ), Aᵀ.map (MvPolynomial.eval fun i => (x i : ℂ)) =
      (selectMatrix ρ)ᵀ := fun x => Matrix.ext fun i k => by simp [A]
  convert (hg.isConstructible_preimage isConstructible_univ hS).inter
    (isAlgebraic_setOf_map_eq (genericMatrix ι ι)
      (1 - Aᵀ * (1 - B) * A)).isConstructible using 1
  ext x
  have hB : (1 - Aᵀ * (1 - B) * A).map (MvPolynomial.eval fun i => (x i : ℂ)) =
      1 - (selectMatrix ρ)ᵀ * (1 - selectMatrix ρ * toMatrix x * (selectMatrix ρ)ᵀ) *
        selectMatrix ρ := by
    simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul, B, map_genericMatrix, hC,
      hCt, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [image_image, mem_image, mem_inter_iff, mem_univ, true_and, mem_preimage,
    mem_ofPred_eq, map_genericMatrix, hB]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨⟨W, hW, (subspaceCoord_of_comap_funLeft hρ W).symm⟩, ?_⟩
    have e := congrArg toMatrix (subspaceCoord_of_comap_funLeft hρ W)
    rw [toMatrix_matrixCoord] at e
    rw [e, subspaceCoord_comap_funLeft hρ, toMatrix_matrixCoord]
  · rintro ⟨⟨W, hW, hx⟩, he⟩
    refine ⟨W, hW, ?_⟩
    rw [subspaceCoord_comap_funLeft hρ, hx, toMatrix_matrixCoord, ← he, matrixCoord_toMatrix]

/-- Preimages under a choice of coordinates keep the Euler characteristic. -/
theorem subspaceChi_image_comap_funLeft (hρ : Function.Injective ρ)
    {S : Set (Submodule ℂ (κ → ℂ))} (hS : IsConstructible (subspaceCoord '' S)) :
    subspaceChi ((fun W => W.comap (LinearMap.funLeft ℂ ℂ ρ)) '' S) = subspaceChi S := by
  refine (chi_subspaceCoord_eq_of_bijOn
    (fun W => subspaceCoord (W.comap (LinearMap.funLeft ℂ ℂ ρ))) hS
    (isConstructible_image_comap_funLeft hρ hS) ⟨fun W hW => ⟨_, ⟨W, hW, rfl⟩, rfl⟩, ?_, ?_⟩
    ⟨fun x => matrixCoord (1 - (selectMatrix ρ)ᵀ * (1 - toMatrix x) * selectMatrix ρ),
      isRegularOn_matrixCoord fun i k => ?_, fun W _ => (subspaceCoord_comap_funLeft hρ W).symm⟩
    ⟨fun x => matrixCoord (selectMatrix ρ * toMatrix x * (selectMatrix ρ)ᵀ),
      isRegularOn_matrixCoord fun i k => ?_, fun W _ => subspaceCoord_of_comap_funLeft hρ W⟩).symm
  · intro W _ W' _ h
    refine subspaceCoord_injective ?_
    rw [← subspaceCoord_of_comap_funLeft hρ W, ← subspaceCoord_of_comap_funLeft hρ W']
    exact congrArg (fun x => matrixCoord (selectMatrix ρ * toMatrix x * (selectMatrix ρ)ᵀ)) h
  · rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, rfl⟩
  · simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact (IsRationalOn.const _ _).sub (IsRationalOn.sum _ fun a _ => (IsRationalOn.sum _
      fun b _ => (IsRationalOn.const _ _).mul ((IsRationalOn.const _ _).sub
        (isRationalOn_toMatrix id _ b a))).mul (IsRationalOn.const _ _))
  · simp only [Matrix.mul_apply]
    exact IsRationalOn.sum _ fun a _ => (IsRationalOn.sum _ fun b _ =>
      (IsRationalOn.const _ _).mul (isRationalOn_toMatrix id _ b a)).mul (IsRationalOn.const _ _)

end SkeinStructure.PlaneCurve

end

/-
The Ray-Singer product and the Gram products under changes of bases.
-/
import Canon.Lemmas.Torsion.AdaptedBasis

/-!
# Changes of bases

* `Matrix.raySingerSq`: the square of the Ray-Singer torsion of a complex of matrices.
* `Matrix.raySingerSq_mul`: it under a change of the basis of the cohomology.
* `Matrix.raySingerSq_mul_gramProd`: its value from an adapted basis with any representatives of
  the cohomology.
* `Matrix.gramProd_eq_of_adapted`: for an acyclic complex the alternating product of the Gram
  determinants does not depend on the adapted basis.
* `Matrix.gramProd_map`: it under a change of the bases of the complex.
-/

noncomputable section

namespace Matrix

variable {ι κ β β' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype β]
  [DecidableEq β] [Fintype β'] [DecidableEq β'] {deg : ι → ℕ} {deg' : κ → ℕ}

variable (deg deg') in
/-- The square of the Ray-Singer torsion of the complex `D` with harmonic cochains `Z`, over the
degrees below `N`. -/
def raySingerSq (D : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) (N : ℕ) : ℝ :=
  ∏ q ∈ Finset.range N,
    degDet (fun i => deg i = q) (D * Dᵀ + Dᵀ * D + Z * Zᵀ) ^ ((-1 : ℤ) ^ (q + 1) * q) *
      degDet (fun j => deg' j = q) (Zᵀ * Z) ^ ((-1 : ℤ) ^ (q + 1) - (-1 : ℤ) ^ (q + 1) * q)

/-- The alternating product of the determinants of a graded matrix by degree. -/
def gramProd (e : κ → ℕ) (A : Matrix κ κ ℝ) (N : ℕ) : ℝ :=
  ∏ q ∈ Finset.range N, degDet (fun x => e x = q) A ^ ((-1 : ℤ) ^ q)

/-- A matrix of degree zero is graded. -/
theorem RaisesDeg.isGraded {R : Type*} [CommRing R] {A : Matrix ι ι R}
    (hA : RaisesDeg deg deg 0 A) : IsGraded deg A := fun n => hA.indProj_mul (· = n)

/-- A part of the transpose has the same determinant. -/
theorem degDet_transpose {R : Type*} [CommRing R] (P : ι → Prop) [DecidablePred P]
    (M : Matrix ι ι R) : degDet P Mᵀ = degDet P M := by
  rw [degDet_eq_det_toBlock, degDet_eq_det_toBlock,
    show Mᵀ.toBlock P P = (M.toBlock P P)ᵀ from rfl, det_transpose]

variable {D : Matrix ι ι ℝ} {Z : Matrix ι κ ℝ}

/-- The conditions on harmonic cochains are stable under a change of their basis. -/
theorem harmonic_mul {U V : Matrix κ κ ℝ} (hD : RaisesDeg deg deg 1 D)
    (hZ : RaisesDeg deg deg' 0 Z) (hU : RaisesDeg deg' deg' 0 U) (hUV : U * V = 1)
    (hDD : D * D = 0) (hDZ : D * Z = 0) (hZD : Zᵀ * D = 0)
    (hdet : (D * Dᵀ + Dᵀ * D + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0) (q : ℕ) :
    (D * Dᵀ + Dᵀ * D + Z * U * (Z * U)ᵀ).det ≠ 0 ∧ ((Z * U)ᵀ * (Z * U)).det ≠ 0 ∧
      degDet (fun i => deg i = q) (D * Dᵀ + Dᵀ * D + Z * U * (Z * U)ᵀ) =
        degDet (fun i => deg i = q) (D * Dᵀ + Dᵀ * D + Z * Zᵀ) *
          degDet (fun j => deg' j = q) (Uᵀ * U) ∧
      degDet (fun j => deg' j = q) ((Z * U)ᵀ * (Z * U)) =
        degDet (fun j => deg' j = q) (Zᵀ * Z) * degDet (fun j => deg' j = q) (Uᵀ * U) := by
  obtain ⟨-, -, hGZ, -⟩ := harmonicGreen_spec hDD hDZ hZD hdet hγ
  set M := D * Dᵀ + Dᵀ * D + Z * Zᵀ with hM
  set γ := Zᵀ * Z with hγdef
  have hgu : IsUnit γ.det := isUnit_iff_ne_zero.2 hγ
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  have gM : IsGraded deg M :=
    (hD.isGraded_mul_transpose.add hD.isGraded_transpose_mul).add hZ.isGraded_mul_transpose
  have gγ : IsGraded deg' γ := hZ.isGraded_transpose_mul
  have gU : IsGraded deg' U := hU.isGraded
  have gUt : IsGraded deg' Uᵀ := hU.transpose_zero.isGraded
  have hUne : U.det ≠ 0 := fun h => by simpa [det_mul, h] using congrArg det hUV
  have hMZ : M * (Z * γ⁻¹) = Z := by
    rw [← hGZ, ← Matrix.mul_assoc, show M * harmonicGreen D Z = 1 from mul_nonsing_inv M hMu,
      Matrix.one_mul]
  have h₁ : D * Dᵀ + Dᵀ * D + Z * U * (Z * U)ᵀ =
      M * (1 + Z * γ⁻¹ * (U * Uᵀ - 1) * Zᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMZ, hM,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
    abel
  have h₂ : Zᵀ * (Z * γ⁻¹ * (U * Uᵀ - 1)) = U * Uᵀ - 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hγdef, mul_nonsing_inv _ hgu, Matrix.one_mul]
  have h₃ : ∀ n, degDet (fun j => deg' j = n) (U * Uᵀ) =
      degDet (fun j => deg' j = n) (Uᵀ * U) := fun n => by
    rw [degDet_mul (gU n), degDet_mul (gUt n), mul_comm]
  have h₄ : (Z * U)ᵀ * (Z * U) = Uᵀ * γ * U := by
    rw [transpose_mul]
    simp only [hγdef, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₁, det_mul, det_one_add_mul_comm, h₂, add_sub_cancel, det_mul, det_transpose]
    exact mul_ne_zero hdet (mul_ne_zero hUne hUne)
  · rw [h₄, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hUne hγ) hUne
  · rw [h₁, degDet_mul (gM q), degDet_one_add_mul_comm (P' := fun j => deg' j = q)
      (Z * γ⁻¹ * (U * Uᵀ - 1)) Zᵀ (hZ.indProj_mul_transpose (· = q)).symm, h₂, add_sub_cancel, h₃]
  · rw [h₄, degDet_mul ((gUt.mul gγ) q), degDet_mul (gUt q), degDet_mul (gUt q), degDet_transpose]
    ring

/-- **The change of the basis of the cohomology.** -/
theorem raySingerSq_mul {U V : Matrix κ κ ℝ} (hD : RaisesDeg deg deg 1 D)
    (hZ : RaisesDeg deg deg' 0 Z) (hU : RaisesDeg deg' deg' 0 U) (hUV : U * V = 1)
    (hDD : D * D = 0) (hDZ : D * Z = 0) (hZD : Zᵀ * D = 0)
    (hdet : (D * Dᵀ + Dᵀ * D + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0) (N : ℕ) :
    raySingerSq deg deg' D (Z * U) N * gramProd deg' (Uᵀ * U) N =
      raySingerSq deg deg' D Z N := by
  rw [raySingerSq, raySingerSq, gramProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  obtain ⟨-, -, h₁, h₂⟩ := harmonic_mul hD hZ hU hUV hDD hDZ hZD hdet hγ q
  have gUU : IsGraded deg' (Uᵀ * U) := hU.transpose_zero.isGraded.mul hU.isGraded
  have hne : degDet (fun j => deg' j = q) (Uᵀ * U) ≠ 0 := by
    refine degDet_ne_zero (B := V * Vᵀ) (gUU q) ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUV, Matrix.one_mul, ← transpose_mul,
      mul_eq_one_comm.1 hUV, transpose_one]
  rw [h₁, h₂, mul_zpow, mul_zpow]
  set u := degDet (fun j => deg' j = q) (Uᵀ * U)
  have e : u ^ ((-1 : ℤ) ^ (q + 1) * q) * u ^ ((-1 : ℤ) ^ (q + 1) - (-1 : ℤ) ^ (q + 1) * q) *
      u ^ ((-1 : ℤ) ^ q) = 1 := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]
    ring_nf
    simp
  linear_combination
    (degDet (fun i => deg i = q) (D * Dᵀ + Dᵀ * D + Z * Zᵀ) ^ ((-1 : ℤ) ^ (q + 1) * q) *
      degDet (fun j => deg' j = q) (Zᵀ * Z) ^
        ((-1 : ℤ) ^ (q + 1) - (-1 : ℤ) ^ (q + 1) * q)) * e

variable {W : Matrix ι β ℝ} {Z₀ : Matrix ι κ ℝ} {Q : Matrix ((β ⊕ β) ⊕ κ) ι ℝ} {degW : β → ℕ}

/-- **The Ray-Singer torsion from an adapted basis.**  With `U = (Zᵀ Z)⁻¹ Zᵀ Z₀`, the classes
of the representatives `Z₀` in the harmonic basis, the square of the torsion in the basis `Z`
times the Gram product of the adapted basis is the Gram product of `U`. -/
theorem raySingerSq_mul_gramProd (hD : RaisesDeg deg deg 1 D) (hW : RaisesDeg deg degW 0 W)
    (hZ : RaisesDeg deg deg' 0 Z) (hZ₀ : RaisesDeg deg deg' 0 Z₀) (hDD : D * D = 0)
    (hDZ : D * Z = 0) (hZD : Zᵀ * D = 0) (hDZ₀ : D * Z₀ = 0)
    (hdet : (D * Dᵀ + Dᵀ * D + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0)
    (hQ : Q * adaptedMatrix D W Z₀ = 1) (hQ' : adaptedMatrix D W Z₀ * Q = 1) {N : ℕ}
    (hN : ∀ i, deg i < N) (hN' : ∀ j, deg' j < N) (hNW : ∀ b, degW b + 1 < N) :
    raySingerSq deg deg' D Z N *
        gramProd (adaptedDegree degW deg') ((adaptedMatrix D W Z₀)ᵀ * adaptedMatrix D W Z₀) N =
      gramProd deg' (((Zᵀ * Z)⁻¹ * Zᵀ * Z₀)ᵀ * ((Zᵀ * Z)⁻¹ * Zᵀ * Z₀)) N := by
  set γ := Zᵀ * Z with hγdef
  set U := γ⁻¹ * Zᵀ * Z₀ with hUdef
  have H := isGradedContraction_harmonic hD hZ hDD hDZ hZD hdet hγ
  have K := isGradedContraction_of_adapted hD hW hZ₀ hDD hDZ₀ hQ hQ'
  have hU : RaisesDeg deg' deg' 0 U := by simpa using H.deg_proj.mul hZ₀
  have hUV : U * (Q.toRows₂ * Z) = 1 := by
    have h := congrArg (fun X => γ⁻¹ * Zᵀ * X * Z) K.homotopy
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, H.proj_incl, Matrix.mul_add,
      Matrix.add_mul, ← Matrix.mul_assoc _ D, H.proj_diff, Matrix.zero_mul, Matrix.zero_mul,
      zero_add, Matrix.mul_assoc _ _ Z, Matrix.mul_assoc _ D Z, hDZ, Matrix.mul_zero,
      Matrix.mul_zero, eq_comm, sub_eq_zero] at h
    rw [h, hUdef]
    simp only [Matrix.mul_assoc]
  obtain ⟨hdet', hγ', -, -⟩ := harmonic_mul hD hZ hU hUV hDD hDZ hZD hdet hγ 0
  have hclass : ((Z * U)ᵀ * (Z * U))⁻¹ * (Z * U)ᵀ * Z₀ = 1 := by
    have e : (Z * U)ᵀ * (Z * U) = (Z * U)ᵀ * Z₀ := by
      rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Zᵀ, ← hγdef,
        hUdef, Matrix.mul_assoc γ⁻¹, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hγ)]
    rw [Matrix.mul_assoc, ← e, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hγ')]
  have h := prod_det_laplacian_mul_prod_gram (Z := Z * U) hD hW (by simpa using hZ.mul hU) hZ₀ hDD
    (by rw [← Matrix.mul_assoc, hDZ, Matrix.zero_mul])
    (by rw [transpose_mul, Matrix.mul_assoc, hZD, Matrix.mul_zero]) hDZ₀ hdet' hγ' hQ hQ' hclass
    hN hN' hNW
  rw [← raySingerSq_mul hD hZ hU hUV hDD hDZ hZD hdet hγ N, mul_right_comm]
  exact (congrArg (· * gramProd deg' (Uᵀ * U) N) h).trans (one_mul _)

/-- **Independence of the adapted basis.**  Two adapted bases with cohomology representatives
with the same classes have the same Gram product. -/
theorem gramProd_eq_of_adapted {W' : Matrix ι β' ℝ} {Z' : Matrix ι κ ℝ}
    {Q' : Matrix ((β' ⊕ β') ⊕ κ) ι ℝ} {degW' : β' → ℕ} (hD : RaisesDeg deg deg 1 D)
    (hW : RaisesDeg deg degW 0 W) (hW' : RaisesDeg deg degW' 0 W') (hZ : RaisesDeg deg deg' 0 Z)
    (hZ' : RaisesDeg deg deg' 0 Z') (hDD : D * D = 0) (hDZ : D * Z = 0) (hDZ' : D * Z' = 0)
    (hQ : Q * adaptedMatrix D W Z = 1) (hQi : adaptedMatrix D W Z * Q = 1)
    (hQ' : Q' * adaptedMatrix D W' Z' = 1) (hQi' : adaptedMatrix D W' Z' * Q' = 1)
    (hclass : Q.toRows₂ * Z' = 1) {N : ℕ} (hN : ∀ x, adaptedDegree degW deg' x < N)
    (hN' : ∀ x, adaptedDegree degW' deg' x < N) :
    gramProd (adaptedDegree degW deg') ((adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z) N =
      gramProd (adaptedDegree degW' deg') ((adaptedMatrix D W' Z')ᵀ * adaptedMatrix D W' Z') N := by
  rw [gramProd, gramProd, ← det_torsionMatrix_eq_prod_gram hD hW hZ hDD hDZ hQ hQi hN,
    ← det_torsionMatrix_eq_prod_gram hD hW' hZ' hDD hDZ' hQ' hQi' hN']
  exact IsGradedContraction.det_torsionMatrix_eq
    (isGradedContraction_of_adapted hD hW' hZ' hDD hDZ' hQ' hQi')
    (isGradedContraction_of_adapted hD hW hZ hDD hDZ hQ hQi) hclass

/-- **The change of the bases of the complex.**  An automorphism `U` carries an adapted
basis to one of the conjugate complex, and multiplies the Gram product by that of `U`. -/
theorem gramProd_map {U V : Matrix ι ι ℝ} (hD : RaisesDeg deg deg 1 D)
    (hW : RaisesDeg deg degW 0 W) (hZ : RaisesDeg deg deg' 0 Z)
    (hUV : U * V = 1) (hQ : Q * adaptedMatrix D W Z = 1) (hQ' : adaptedMatrix D W Z * Q = 1)
    (N : ℕ) :
    adaptedMatrix (U * D * V) (U * W) (U * Z) = U * adaptedMatrix D W Z ∧
      gramProd (adaptedDegree degW deg')
          ((adaptedMatrix (U * D * V) (U * W) (U * Z))ᵀ *
            adaptedMatrix (U * D * V) (U * W) (U * Z)) N =
        gramProd (adaptedDegree degW deg') ((adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z) N *
          gramProd deg (Uᵀ * U) N := by
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  have e : adaptedMatrix (U * D * V) (U * W) (U * Z) = U * adaptedMatrix D W Z := by
    rw [adaptedMatrix, adaptedMatrix, mul_fromCols, mul_fromCols, Matrix.mul_assoc (U * D) V,
      ← Matrix.mul_assoc V U, hVU, Matrix.one_mul, Matrix.mul_assoc U D W]
  refine ⟨e, ?_⟩
  rw [e, gramProd, gramProd, gramProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← mul_zpow]
  congr 1
  set P := adaptedMatrix D W Z
  have hP := raisesDeg_adaptedMatrix hD hW hZ
  have gPP : IsGraded (adaptedDegree degW deg') (Pᵀ * P) := hP.isGraded_transpose_mul
  have hsplit : (U * P)ᵀ * (U * P) = Pᵀ * P * (1 + Q * (Uᵀ * U - 1) * P) := by
    rw [Matrix.mul_add, Matrix.mul_one, transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_one, hQ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Q, hQ', Matrix.one_mul]
    abel
  rw [hsplit, degDet_mul (gPP q)]
  congr 1
  have h₀ : indProj ℝ (fun x => adaptedDegree degW deg' x + 0 = q) =
      indProj ℝ (fun x => adaptedDegree degW deg' x = q) := indProj_congr fun x => Iff.rfl
  rw [degDet_one_add_mul_comm (P' := fun i => deg i = q) (Q * (Uᵀ * U - 1)) P
    (by rw [hP.indProj_mul (· = q), h₀]), ← Matrix.mul_assoc P Q, hQ', Matrix.one_mul,
    add_sub_cancel]

end Matrix

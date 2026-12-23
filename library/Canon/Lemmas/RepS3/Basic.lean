import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace CategoryTheory

/-- `Rep(S₃)`: finite-dimensional complex representations of the symmetric group `S₃`. -/
abbrev RepS3 : Type 1 := FDRep ℂ (Equiv.Perm (Fin 3))

namespace RepS3

open MonoidalCategory Module

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The rigid structure of `Rep(S₃)`: left duals from right duals through the braiding. Not a
global instance, so that it cannot clash with another rigid structure on `FDRep`. -/
noncomputable abbrev rigidCategory : RigidCategory RepS3 :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The representation of `S₃` on `ℂⁿ` given by a homomorphism to integer matrices. -/
noncomputable def ofIntMats {n : Type} [Fintype n] [DecidableEq n] (M : S3 →* Matrix n n ℤ) :
    RepS3 :=
  FDRep.of (Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp M))

/-- The sign character as a `1 × 1` integer matrix. -/
def sgnMatFun (σ : S3) : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => (Equiv.Perm.sign σ : ℤ)

/-- The standard representation in the basis `e₀ - e₂, e₁ - e₂` of `x₀ + x₁ + x₂ = 0`:
the `j`-th coordinate of `σ (eᵢ - e₂) = e_{σ i} - e_{σ 2}` is `[σ i = j] - [σ 2 = j]`. -/
def stdMatFun (σ : S3) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun j i =>
  (if σ i.castSucc = j.castSucc then 1 else 0) - (if σ 2 = j.castSucc then 1 else 0)

/-- `sgn(1) = 1`. -/
theorem sgnMatFun_one : sgnMatFun 1 = 1 := by decide

/-- `sgn` is multiplicative. -/
theorem sgnMatFun_mul : ∀ σ τ : S3, sgnMatFun (σ * τ) = sgnMatFun σ * sgnMatFun τ := by decide

/-- The standard matrices send `1` to `1`. -/
theorem stdMatFun_one : stdMatFun 1 = 1 := by decide

/-- The standard matrices are multiplicative. -/
theorem stdMatFun_mul : ∀ σ τ : S3, stdMatFun (σ * τ) = stdMatFun σ * stdMatFun τ := by decide

/-- The sign character as a homomorphism to `1 × 1` integer matrices. -/
def sgnMat : S3 →* Matrix (Fin 1) (Fin 1) ℤ := ⟨⟨sgnMatFun, sgnMatFun_one⟩, sgnMatFun_mul⟩

/-- The standard representation as a homomorphism to `2 × 2` integer matrices. -/
def stdMat : S3 →* Matrix (Fin 2) (Fin 2) ℤ := ⟨⟨stdMatFun, stdMatFun_one⟩, stdMatFun_mul⟩

/-- The sign representation `sgn`. -/
noncomputable def sgn : RepS3 := ofIntMats sgnMat

/-- The two-dimensional standard representation `std`. -/
noncomputable def std : RepS3 := ofIntMats stdMat

/-- The three simple objects `𝟙, sgn, std`, indexed by `Fin 3`. -/
noncomputable def simples : Fin 3 → RepS3 := ![𝟙_ RepS3, sgn, std]

/-- Their Frobenius–Perron dimensions `1, 1, 2` (also their dimensions as vector spaces). -/
def fpdims : Fin 3 → ℕ := ![1, 1, 2]

/-- `d₀ = 1`. -/
@[simp] theorem fpdims_zero : fpdims 0 = 1 := rfl

/-- `d₁ = 1`. -/
@[simp] theorem fpdims_one : fpdims 1 = 1 := rfl

/-- `d₂ = 2`. -/
@[simp] theorem fpdims_two : fpdims 2 = 2 := rfl

/-- The fusion rules `N_{ij}^l = [Xᵢ ⊗ Xⱼ : Xₗ]`: `𝟙` is the unit, `sgn ⊗ sgn = 𝟙`,
`sgn ⊗ std = std ⊗ sgn = std`, `std ⊗ std = 𝟙 ⊕ sgn ⊕ std`. -/
def fusion : Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
    ![![0, 0, 1], ![0, 0, 1], ![1, 1, 1]]]

/-- The integer character table `χᵢ(σ)`; `χ_std(σ)` is the number of fixed points minus one. -/
def charTable : Fin 3 → S3 → ℤ :=
  ![fun _ => 1, fun σ => (Equiv.Perm.sign σ : ℤ),
    fun σ => ((Finset.univ.filter fun a => σ a = a).card : ℤ) - 1]

/-- The fusion rules are the character inner products `(1/6) Σ_σ χᵢ χⱼ χₗ` (characters real). -/
theorem fusion_eq_char (i j l : Fin 3) :
    6 * (fusion i j l : ℤ) = ∑ σ : S3, charTable i σ * charTable j σ * charTable l σ := by
  revert i j l; decide

/-- The column identity `Σⱼ N_{ij}^l dⱼ = dᵢ d_l`. -/
theorem fusion_fpdims (i l : Fin 3) :
    ∑ j, fusion i j l * fpdims j = fpdims i * fpdims l := by
  revert i l; decide

/-- The underlying dimension of a tensor product is the product. -/
theorem finrank_tensor (X Y : RepS3) :
    finrank ℂ (X ⊗ Y : RepS3) = finrank ℂ X * finrank ℂ Y :=
  Module.finrank_tensorProduct (S := ℂ) (R := ℂ) (M := X) (M' := Y)

/-- The underlying dimension of `ofIntMats M` is `n`. -/
theorem finrank_ofIntMats {n : Type} [Fintype n] [DecidableEq n] (M : S3 →* Matrix n n ℤ) :
    finrank ℂ (ofIntMats M) = Fintype.card n :=
  Module.finrank_fintype_fun_eq_card ℂ

/-- The underlying dimensions of `𝟙, sgn, std` are `1, 1, 2`. -/
theorem finrank_simples (i : Fin 3) : finrank ℂ (simples i) = fpdims i := by
  fin_cases i
  · exact Module.finrank_self ℂ
  · exact finrank_ofIntMats sgnMat
  · exact finrank_ofIntMats stdMat

/-- The character of `ofIntMats M` is the trace of the integer matrix. -/
theorem character_ofIntMats {n : Type} [Fintype n] [DecidableEq n] (M : S3 →* Matrix n n ℤ)
    (σ : S3) : (ofIntMats M).character σ = ((M σ).trace : ℂ) := by
  change LinearMap.trace ℂ _ (Matrix.toLin' ((M σ).map (Int.castRingHom ℂ))) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', Matrix.trace, Matrix.trace]
  simp

/-- The character of `sgn` is the sign. -/
theorem sgnMat_trace : ∀ σ : S3, (sgnMat σ).trace = charTable 1 σ := by decide

/-- The character of `std` is the number of fixed points minus one. -/
theorem stdMat_trace : ∀ σ : S3, (stdMat σ).trace = charTable 2 σ := by decide

/-- The characters of `𝟙, sgn, std` are the rows of `charTable`. -/
theorem character_simples (i : Fin 3) (σ : S3) :
    (simples i).character σ = (charTable i σ : ℂ) := by
  fin_cases i
  · change LinearMap.trace ℂ ℂ LinearMap.id = _
    simp [charTable]
  · exact (character_ofIntMats sgnMat σ).trans (by rw [sgnMat_trace]; rfl)
  · exact (character_ofIntMats stdMat σ).trans (by rw [stdMat_trace]; rfl)

end RepS3

end CategoryTheory

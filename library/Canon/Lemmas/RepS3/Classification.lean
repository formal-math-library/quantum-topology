import Canon.Lemmas.RepS3.Fusion
import Mathlib.CategoryTheory.Preadditive.Schur

namespace CategoryTheory.RepS3

open MonoidalCategory Module

/-- The transposition `(0 1)`. -/
def transp : S3 := Equiv.swap 0 1

/-- The 3-cycle `(0 1 2)`. -/
def cycle3 : S3 := finRotate 3

/-- The representative `1`, `transp` or `cycle3` of the conjugacy class of `σ`. -/
def classRep (σ : S3) : S3 := if σ = 1 then 1 else if Equiv.Perm.sign σ = -1 then transp else cycle3

/-- `σ` is conjugate to its representative. -/
theorem exists_conj_classRep : ∀ σ : S3, ∃ h : S3, h * classRep σ * h⁻¹ = σ := by decide

/-- The representative is one of `1, transp, cycle3`. -/
theorem classRep_cases : ∀ σ : S3, classRep σ = 1 ∨ classRep σ = transp ∨ classRep σ = cycle3 := by
  decide

/-- `transp ≠ 1`. -/
theorem transp_ne_one : transp ≠ 1 := by decide
/-- `cycle3 ≠ 1`. -/
theorem cycle3_ne_one : cycle3 ≠ 1 := by decide
/-- `cycle3 ≠ transp`. -/
theorem cycle3_ne_transp : cycle3 ≠ transp := by decide

/-- A character is a combination of the indicator functions of the three classes. -/
theorem character_eq (X : RepS3) (σ : S3) : X.character σ =
    (if classRep σ = 1 then X.character 1 else 0) +
      (if classRep σ = transp then X.character transp else 0) +
      (if classRep σ = cycle3 then X.character cycle3 else 0) := by
  obtain ⟨h, hh⟩ := exists_conj_classRep σ
  have e : X.character σ = X.character (classRep σ) := by
    conv_lhs => rw [← hh]
    exact FDRep.char_conj X (classRep σ) h
  rcases classRep_cases σ with h1 | h1 | h1 <;> rw [e, h1]
  · rw [if_pos rfl, if_neg transp_ne_one.symm, if_neg cycle3_ne_one.symm, add_zero, add_zero]
  · rw [if_neg transp_ne_one, if_pos rfl, if_neg cycle3_ne_transp.symm, zero_add, add_zero]
  · rw [if_neg cycle3_ne_one, if_neg cycle3_ne_transp, if_pos rfl, zero_add, zero_add]

/-- The sum of `χᵢ` over the class of `τ`. -/
def classSum (i : Fin 3) (τ : S3) : ℤ := ∑ σ : S3, if classRep σ = τ then charTable i σ else 0

/-- The class sums: `χ_𝟙 : 1, 3, 2`, `χ_sgn : 1, -3, 2`, `χ_std : 2, 0, -2`. -/
theorem classSum_values :
    classSum 0 1 = 1 ∧ classSum 0 transp = 3 ∧ classSum 0 cycle3 = 2 ∧ classSum 1 1 = 1 ∧
      classSum 1 transp = -3 ∧ classSum 1 cycle3 = 2 ∧ classSum 2 1 = 2 ∧ classSum 2 transp = 0 ∧
        classSum 2 cycle3 = -2 := by
  decide

/-- One class at a time. -/
theorem sum_ite_mul (i : Fin 3) (τ : S3) (x : ℂ) :
    ∑ σ : S3, (if classRep σ = τ then x else 0) * (charTable i σ : ℂ) = x * classSum i τ := by
  rw [classSum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

/-- `Σ_σ χ_X(σ) χᵢ(σ)` through the class sums. -/
theorem sum_character_mul (X : RepS3) (i : Fin 3) :
    ∑ σ : S3, X.character σ * (charTable i σ : ℂ) =
      X.character 1 * classSum i 1 + X.character transp * classSum i transp +
        X.character cycle3 * classSum i cycle3 := by
  rw [Finset.sum_congr rfl fun σ _ => congrArg (· * (charTable i σ : ℂ)) (character_eq X σ)]
  simp only [add_mul, Finset.sum_add_distrib, sum_ite_mul]

/-- A representation with no nonzero map from `𝟙, sgn, std` is zero-dimensional. -/
theorem finrank_eq_zero_of_orth (X : RepS3)
    (h : ∀ i, finrank ℂ (simples i ⟶ X) = 0) : finrank ℂ X = 0 := by
  have e : ∀ i, X.character 1 * classSum i 1 + X.character transp * classSum i transp +
      X.character cycle3 * classSum i cycle3 = 0 := fun i => by
    have := finrank_hom_eq X i
    rw [h i, sum_character_mul] at this
    simpa using this.symm
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  obtain ⟨h01, h0t, h0c, h11, h1t, h1c, h21, h2t, h2c⟩ := classSum_values
  rw [h01, h0t, h0c] at e0
  rw [h11, h1t, h1c] at e1
  rw [h21, h2t, h2c] at e2
  have ha : X.character 1 = 0 := by
    push_cast at e0 e1 e2
    linear_combination (1 / 6 : ℂ) * e0 + (1 / 6 : ℂ) * e1 + (1 / 3 : ℂ) * e2
  rw [FDRep.char_one] at ha
  exact_mod_cast ha

/-- Classification: every simple object of `Rep(S₃)` is isomorphic to `𝟙`, `sgn` or `std`. -/
theorem exists_iso_simples (X : RepS3) (hX : Simple X) : ∃ i, Nonempty (X ≅ simples i) := by
  by_contra hne
  push Not at hne
  have h : ∀ i, finrank ℂ (simples i ⟶ X) = 0 := fun i => by
    by_contra h0
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h0)
    have := simple_simples i
    have := isIso_of_hom_simple hf
    exact (hne i).false (asIso f).symm
  have h0 := finrank_eq_zero_of_orth X h
  have : Subsingleton X := Module.finrank_zero_iff.1 h0
  exact id_nonzero X (by ext x; exact Subsingleton.elim _ _)

end CategoryTheory.RepS3

import Canon.NumberTheory.ClassFieldTheory.TotallyEvenCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Complex.Module

open NumberField.ComplexEmbedding

namespace NumberField

/-- `ℂ` is an algebraic closure of `ℝ`. -/
theorem isAlgClosure_real_complex : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, inferInstance⟩

/-- An `ℝ`-algebra isomorphism from Mathlib's algebraic closure of `ℝ` to `ℂ`. -/
noncomputable def algebraicClosureRealEquiv : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ :=
  haveI := isAlgClosure_real_complex
  IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ

/-- The algebraic closure of `ℝ` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_algebraicClosure_real : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
  LinearEquiv.finiteDimensional algebraicClosureRealEquiv.symm.toLinearEquiv

/-- The Krull topology on `Gal(ℝ̄/ℝ)` is discrete. -/
instance discreteTopology_absoluteGaloisGroup_real :
    DiscreteTopology (Field.absoluteGaloisGroup ℝ) :=
  krullTopology_discreteTopology_of_finiteDimensional ℝ (AlgebraicClosure ℝ)

/-- The embedding `ι : ℝ̄ → ℂ` given by `algebraicClosureRealEquiv`. -/
noncomputable def algebraicClosureRealEmbedding : AlgebraicClosure ℝ →+* ℂ :=
  (algebraicClosureRealEquiv : AlgebraicClosure ℝ →+* ℂ)

/-- Complex conjugation `c ∈ Gal(ℝ̄/ℝ)`, transported from `ℂ` along `ℝ̄ ≅ ℂ`. -/
noncomputable def complexConjugationReal : Field.absoluteGaloisGroup ℝ :=
  (algebraicClosureRealEquiv.trans Complex.conjAe).trans algebraicClosureRealEquiv.symm

/-- `c` is the complex conjugation under `ι`: `ι ∘ c = conj ∘ ι`. -/
theorem isConj_complexConjugationReal :
    IsConj algebraicClosureRealEmbedding
      (complexConjugationReal : AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ) := by
  refine RingHom.ext fun x => ?_
  simp [algebraicClosureRealEmbedding, complexConjugationReal]

/-- Every element of `Gal(ℝ̄/ℝ)` is `1` or `c`. -/
theorem eq_one_or_eq_complexConjugationReal (τ : Field.absoluteGaloisGroup ℝ) :
    τ = 1 ∨ τ = complexConjugationReal := by
  change AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ at τ
  set e := algebraicClosureRealEquiv
  rcases Complex.real_algHom_eq_id_or_conj
      (((e.symm.trans τ).trans e : ℂ ≃ₐ[ℝ] ℂ) : ℂ →ₐ[ℝ] ℂ) with h | h
  · left
    refine AlgEquiv.ext fun x => e.injective ?_
    have h1 := DFunLike.congr_fun h (e x)
    change e (τ (e.symm (e x))) = e x at h1
    rw [e.symm_apply_apply] at h1
    exact h1
  · right
    refine AlgEquiv.ext fun x => e.injective ?_
    have h1 := DFunLike.congr_fun h (e x)
    change e (τ (e.symm (e x))) = starRingEnd ℂ (e x) at h1
    rw [e.symm_apply_apply] at h1
    change e (τ x) = e (e.symm (starRingEnd ℂ (e x)))
    rw [e.apply_symm_apply, h1]

/-- `c ≠ 1`. -/
theorem complexConjugationReal_ne_one : complexConjugationReal ≠ 1 := by
  refine (isConj_ne_one_iff isConj_complexConjugationReal).mpr fun hr => ?_
  have h1 := RingHom.congr_fun (isReal_iff.mp hr) (algebraicClosureRealEquiv.symm Complex.I)
  have h2 : starRingEnd ℂ Complex.I = Complex.I := by
    simpa [algebraicClosureRealEmbedding] using h1
  rw [Complex.conj_I] at h2
  exact Complex.I_ne_zero (by linear_combination -h2 / 2)

/-- `c * c = 1`. -/
theorem complexConjugationReal_mul_self :
    complexConjugationReal * complexConjugationReal = 1 :=
  AlgEquiv.ext fun x => isConj_apply_apply isConj_complexConjugationReal x

/-- The sign character of `Gal(ℝ̄/ℝ)`, with values in `ℂˣ`: `1 ↦ 1`, `c ↦ -1`. -/
noncomputable def signCharacterReal : Field.absoluteGaloisGroup ℝ →ₜ* ℂˣ := by
  classical
  exact
  { toFun := fun τ => if τ = complexConjugationReal then -1 else 1
    map_one' := if_neg complexConjugationReal_ne_one.symm
    map_mul' := fun τ₁ τ₂ => by
      rcases eq_one_or_eq_complexConjugationReal τ₁ with rfl | rfl <;>
      rcases eq_one_or_eq_complexConjugationReal τ₂ with rfl | rfl <;>
      simp [complexConjugationReal_ne_one.symm, complexConjugationReal_mul_self]
    continuous_toFun := continuous_of_discreteTopology }

/-- The sign character sends `c` to `-1`. -/
theorem signCharacterReal_complexConjugationReal :
    signCharacterReal complexConjugationReal = -1 :=
  if_pos rfl

/-- `-1 ≠ 1` in `ℂˣ`. -/
theorem units_complex_neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  norm_num at h'

/-- The trivial character is totally even, over every field (fails if ⸢even⸣ is read as
`χ(c_v) ≠ 1`, i.e. with the parity flipped to ⸢totally odd⸣). -/
theorem isTotallyEvenCharacter_one {F : Type*} [Field F] {A : Type*} [CommGroup A]
    [TopologicalSpace A] :
    IsTotallyEvenCharacter (1 : Field.absoluteGaloisGroup F →ₜ* A) :=
  ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by rw [pow_one]; exact MonoidHom.ext fun _ => rfl⟩,
    fun _ _ _ => rfl⟩

/-- The sign character of `Gal(ℝ̄/ℝ) = Gal(ℂ/ℝ)`, the character of `ℂ/ℝ` (`χ(c) = -1`),
is NOT totally even (fails if the condition at `c_v` is only `χ(c_v) = ±1`, which every character
of order `2` meets, or if it is read as ⸢totally odd⸣). -/
theorem not_isTotallyEvenCharacter_signCharacterReal :
    ¬IsTotallyEvenCharacter signCharacterReal := by
  intro h
  have h1 := h.2 algebraicClosureRealEmbedding complexConjugationReal
    isConj_complexConjugationReal
  rw [signCharacterReal_complexConjugationReal] at h1
  exact units_complex_neg_one_ne_one h1

/-- Over `ℝ`, a continuous character (with values in any topological commutative group) is
totally even iff it is trivial: the only complex conjugation generates `Gal(ℂ/ℝ)` (fails under
the readings `χ(c_v) = ±1` and ⸢totally odd⸣). -/
theorem isTotallyEvenCharacter_real_iff {A : Type*} [CommGroup A] [TopologicalSpace A]
    (χ : Field.absoluteGaloisGroup ℝ →ₜ* A) : IsTotallyEvenCharacter χ ↔ χ = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isTotallyEvenCharacter_one⟩
  have hc := h.2 algebraicClosureRealEmbedding complexConjugationReal
    isConj_complexConjugationReal
  ext τ
  rcases eq_one_or_eq_complexConjugationReal τ with rfl | rfl
  · exact map_one χ
  · exact hc

end NumberField


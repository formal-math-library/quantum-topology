/-
Linear maps between families of elements of `su(2)` that commute with a quarter turn.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Linear maps that commute with the diagonal torus

A family of matrices of `su(2)` with coordinates `v (i, 0)`, `v (i, 1)`, `v (i, 2)` has the diagonal
part `v (i, 0)` and the upper right entries `v (i, 1) + v (i, 2) * I`.  Conjugation by a diagonal
matrix keeps the first and turns the second.  A linear map that commutes with the quarter turn maps
diagonal parts to diagonal parts and is complex linear on the upper right entries.

## Main definitions

* `ComparisonTheorems.Walker.diagPart`, `ComparisonTheorems.Walker.offPart`: the two parts.
* `ComparisonTheorems.Walker.quarterTurn`

## Main result

* `ComparisonTheorems.Walker.exists_parts_of_quarterTurn`
-/

open Complex

noncomputable section

namespace ComparisonTheorems.Walker

variable {ι κ : Type*}

/-- The diagonal parts of a family of matrices of `su(2)`. -/
def diagPart (ι : Type*) : (ι × Fin 3 → ℝ) →ₗ[ℝ] ι → ℝ where
  toFun v i := v (i, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The upper right entries of a family of matrices of `su(2)`. -/
def offPart (ι : Type*) : (ι × Fin 3 → ℝ) →ₗ[ℝ] ι → ℂ where
  toFun v i := v (i, 1) + v (i, 2) * I
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, ofReal_add]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul]
    ring

/-- The family of matrices of `su(2)` with given diagonal parts and upper right entries. -/
def ofParts (θ : ι → ℝ) (z : ι → ℂ) (p : ι × Fin 3) : ℝ :=
  ![θ p.1, (z p.1).re, (z p.1).im] p.2

/-- The diagonal parts of the family with given parts. -/
@[simp] theorem diagPart_ofParts (θ : ι → ℝ) (z : ι → ℂ) : diagPart ι (ofParts θ z) = θ := rfl

/-- The upper right entries of the family with given parts. -/
@[simp] theorem offPart_ofParts (θ : ι → ℝ) (z : ι → ℂ) : offPart ι (ofParts θ z) = z := by
  funext i
  exact re_add_im (z i)

/-- A family is determined by its parts. -/
theorem ofParts_diagPart_offPart (v : ι × Fin 3 → ℝ) :
    ofParts (diagPart ι v) (offPart ι v) = v := by
  funext ⟨i, c⟩
  fin_cases c <;> simp [ofParts, diagPart, offPart]

/-- Families with equal parts are equal. -/
theorem ext_parts {v w : ι × Fin 3 → ℝ} (h : diagPart ι v = diagPart ι w)
    (h' : offPart ι v = offPart ι w) : v = w := by
  rw [← ofParts_diagPart_offPart v, h, h', ofParts_diagPart_offPart]

/-- The quarter turn: it keeps the diagonal parts and multiplies the upper right entries by `I`. -/
def quarterTurn (v : ι × Fin 3 → ℝ) : ι × Fin 3 → ℝ :=
  ofParts (diagPart ι v) (I • offPart ι v)

/-- **Linear maps that commute with the quarter turn** are given by a real linear map of the
diagonal parts and a complex linear map of the upper right entries. -/
theorem exists_parts_of_quarterTurn (T : (ι × Fin 3 → ℝ) →ₗ[ℝ] κ × Fin 3 → ℝ)
    (hT : ∀ v, T (quarterTurn v) = quarterTurn (T v)) :
    ∃ (R : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (C : (ι → ℂ) →ₗ[ℂ] κ → ℂ),
      ∀ v, diagPart κ (T v) = R (diagPart ι v) ∧ offPart κ (T v) = C (offPart ι v) := by
  -- the parts do not mix
  have h0 : ∀ θ : ι → ℝ, offPart κ (T (ofParts θ 0)) = 0 := fun θ => by
    have h1 : quarterTurn (ofParts θ 0) = ofParts θ 0 := by simp [quarterTurn]
    have h2 := hT (ofParts θ 0)
    rw [h1] at h2
    have h3 := congrArg (offPart κ) h2
    rw [quarterTurn, offPart_ofParts] at h3
    funext k
    have h4 := congrFun h3 k
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    have h5 : (1 - I) * offPart κ (T (ofParts θ 0)) k = 0 := by linear_combination h4
    refine (mul_eq_zero.1 h5).resolve_left fun h => ?_
    have := congrArg Complex.re h
    simp at this
  have h1 : ∀ z : ι → ℂ, T (ofParts 0 (I • z)) = quarterTurn (T (ofParts 0 z)) := fun z => by
    rw [← hT]
    simp [quarterTurn]
  have h2 : ∀ z : ι → ℂ, diagPart κ (T (ofParts 0 z)) = 0 := fun z => by
    have h3 := congrArg (diagPart κ) (h1 (I • z))
    have h4 : (ofParts 0 (I • I • z) : ι × Fin 3 → ℝ) = -ofParts 0 z := by
      refine ext_parts ?_ ?_
      · simp
      · rw [map_neg, offPart_ofParts, offPart_ofParts, smul_smul, I_mul_I, neg_smul, one_smul]
    rw [h4, h1 z, map_neg, map_neg, quarterTurn, quarterTurn, diagPart_ofParts,
      diagPart_ofParts] at h3
    funext k
    have h5 := congrFun h3 k
    simp only [Pi.neg_apply] at h5
    simp only [Pi.zero_apply]
    linarith
  have hadd : ∀ (θ θ' : ι → ℝ) (z z' : ι → ℂ),
      (ofParts (θ + θ') (z + z') : ι × Fin 3 → ℝ) = ofParts θ z + ofParts θ' z' := fun θ θ' z z' =>
    ext_parts (by simp) (by simp)
  have hsmul : ∀ (c : ℝ) (θ : ι → ℝ) (z : ι → ℂ),
      (ofParts (c • θ) (c • z) : ι × Fin 3 → ℝ) = c • ofParts θ z := fun c θ z =>
    ext_parts (by simp) (by simp)
  have hsplit : ∀ v, v = ofParts (diagPart ι v) 0 + ofParts 0 (offPart ι v) := fun v => by
    rw [← hadd, add_zero, zero_add, ofParts_diagPart_offPart]
  let R : (ι → ℝ) →ₗ[ℝ] κ → ℝ :=
    { toFun := fun θ => diagPart κ (T (ofParts θ 0))
      map_add' := fun θ θ' => by rw [← map_add, ← map_add, ← hadd, add_zero]
      map_smul' := fun c θ => by rw [RingHom.id_apply, ← map_smul, ← map_smul, ← hsmul, smul_zero] }
  let C : (ι → ℂ) →ₗ[ℂ] κ → ℂ :=
    { toFun := fun z => offPart κ (T (ofParts 0 z))
      map_add' := fun z z' => by rw [← map_add, ← map_add, ← hadd, add_zero]
      map_smul' := fun c z => by
        have e : c • z = c.re • z + c.im • I • z := by
          funext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
          conv_lhs => rw [← re_add_im c]
          ring
        have e1 : (ofParts 0 (c • z) : ι × Fin 3 → ℝ) =
            c.re • ofParts 0 z + c.im • ofParts 0 (I • z) := by
          rw [e, ← hsmul, ← hsmul, ← hadd]
          simp
        rw [e1, map_add, map_smul, map_smul, h1, map_add, map_smul, map_smul, quarterTurn,
          offPart_ofParts]
        funext k
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul, RingHom.id_apply]
        conv_rhs => rw [← re_add_im c]
        ring }
  refine ⟨R, C, fun v => ⟨?_, ?_⟩⟩
  · conv_lhs => rw [hsplit v, map_add, map_add, h2, add_zero]
    rfl
  · conv_lhs => rw [hsplit v, map_add, map_add, h0, zero_add]
    rfl

end ComparisonTheorems.Walker

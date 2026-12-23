import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.ParameterBound
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# A parametrisation of the solutions of a handle word

For the word `x y x⁻¹ y⁻¹ s` the matrices of `s` are given by three entries each, `y` by two numbers
`w`, `t` through `(s⁻¹ - 1) y = !![w, t; *, -w]`, and `x` by its upper left entry `p` and a root `q`
of a monic quadratic, its lower left entry. All formulas are natural in the field.
-/

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

universe u v w

variable {L : Type v} [Field L] {τ : Type u}

/-- The matrix of determinant one with three given entries, the identity if the first is zero. -/
noncomputable def slOfParams (a b c : L) : SL(2, L) :=
  open scoped Classical in
  if h : a = 0 then 1 else ⟨!![a, b; c, (1 + b * c) / a], by
    rw [Matrix.det_fin_two_of, mul_div_cancel₀ _ h]; ring⟩

theorem coe_slOfParams {a : L} (h : a ≠ 0) (b c : L) :
    (slOfParams a b c : Matrix (Fin 2) (Fin 2) L) = !![a, b; c, (1 + b * c) / a] := by
  simp [slOfParams, h]

/-- The tuple with three given entries in each matrix. -/
noncomputable def paramTuple (a : τ × Fin 3 → L) (i : τ) : SL(2, L) :=
  slOfParams (a (i, 0)) (a (i, 1)) (a (i, 2))

variable (s : FreeGroup τ) (a : τ × Fin 3 → L) (w t p : L)

/-- The inverse of the value of `s` at a parametrised tuple. -/
noncomputable def restInv : Matrix (Fin 2) (Fin 2) L :=
  (((FreeGroup.lift (paramTuple a) s)⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L)

/-- The determinant of `s⁻¹ - 1`. -/
noncomputable def restDet : L :=
  (restInv s a - 1).det

/-- The trace free matrix with entries `w`, `t` and the determinant of `s⁻¹ - 1`. -/
noncomputable def conjugatorShift : Matrix (Fin 2) (Fin 2) L :=
  !![w, t; -(restDet s a + w ^ 2) / t, -w]

/-- The matrix `y` with `(s⁻¹ - 1) y` the given trace free matrix. -/
noncomputable def middle : Matrix (Fin 2) (Fin 2) L :=
  (restDet s a)⁻¹ • ((restInv s a - 1).adjugate * conjugatorShift s a w t)

/-- The conjugate `x y x⁻¹ = s⁻¹ y` of the matrix `y`. -/
noncomputable def middleConj : Matrix (Fin 2) (Fin 2) L :=
  restInv s a * middle s a w t

/-- The linear coefficient of the equation on the lower left entry of `x`. -/
noncomputable def quadricLinear : L :=
  (middleConj s a w t 1 1 - middleConj s a w t 0 0) * p / middleConj s a w t 0 1

/-- The constant coefficient of the equation on the lower left entry of `x`. -/
noncomputable def quadricConst : L :=
  (middleConj s a w t 1 0 * p ^ 2 - middle s a w t 1 0) / middleConj s a w t 0 1

variable (v : (τ × Fin 3) ⊕ Fin 3 → L)

/-- The monic equation on the lower left entry of `x`. -/
noncomputable def quadric : L[X] :=
  X ^ 2 - C (quadricLinear s (v ∘ Sum.inl) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2))) * X
    - C (quadricConst s (v ∘ Sum.inl) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)))

/-- The matrix `x`, as polynomials in its lower left entry. -/
noncomputable def leftMatrix : Matrix (Fin 2) (Fin 2) L[X] :=
  !![C p, C ((middle s a w t 1 0)⁻¹) *
      (C (middleConj s a w t 0 0 * p - p * middle s a w t 0 0) + C (middleConj s a w t 0 1) * X);
    X, C ((middle s a w t 1 0)⁻¹) *
      (C (middleConj s a w t 1 0 * p) + C (middleConj s a w t 1 1 - middle s a w t 0 0) * X)]

/-- The entries of a parametrised solution of the handle word. -/
noncomputable def genericEntry : (Fin 2 ⊕ τ) × Fin 2 × Fin 2 → L[X]
  | (Sum.inr i, j, k) => C ((paramTuple (v ∘ Sum.inl) i : Matrix (Fin 2) (Fin 2) L) j k)
  | (Sum.inl 0, j, k) =>
    leftMatrix s (v ∘ Sum.inl) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) j k
  | (Sum.inl 1, j, k) => C (middle s (v ∘ Sum.inl) (v (Sum.inr 0)) (v (Sum.inr 1)) j k)

section Naturality

variable {M : Type w} [Field M] (f : L →+* M)

theorem map_slOfParams (a b c : L) :
    SpecialLinearGroup.map f (slOfParams a b c) = slOfParams (f a) (f b) (f c) := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [slOfParams]
  · apply Subtype.ext
    rw [coe_slOfParams ((map_ne_zero f).2 h)]
    ext i j
    change f ((slOfParams a b c : Matrix (Fin 2) (Fin 2) L) i j) = _
    rw [coe_slOfParams h]
    fin_cases i <;> fin_cases j <;> simp

theorem map_paramTuple (i : τ) :
    SpecialLinearGroup.map f (paramTuple a i) = paramTuple (f ∘ a) i :=
  map_slOfParams f _ _ _

theorem map_lift_paramTuple :
    SpecialLinearGroup.map f (FreeGroup.lift (paramTuple a) s) =
      FreeGroup.lift (paramTuple (f ∘ a)) s := by
  rw [← MonoidHom.comp_apply]
  refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => ?_) s
  simp [map_paramTuple]

theorem map_restInv : (restInv s a).map f = restInv s (f ∘ a) := by
  rw [restInv, restInv, ← map_lift_paramTuple]
  exact congrArg Subtype.val (map_inv (SpecialLinearGroup.map f) _)

theorem map_restDet : f (restDet s a) = restDet s (f ∘ a) := by
  rw [restDet, restDet, RingHom.map_det, map_sub, map_one, RingHom.mapMatrix_apply, map_restInv]

theorem map_middle : (middle s a w t).map f = middle s (f ∘ a) (f w) (f t) := by
  ext i j
  have h : f.mapMatrix (restInv s a - 1) = restInv s (f ∘ a) - 1 := by
    rw [map_sub, map_one, RingHom.mapMatrix_apply, map_restInv]
  have hu : (conjugatorShift s a w t).map f = conjugatorShift s (f ∘ a) (f w) (f t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjugatorShift, map_restDet]
  simp only [middle, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    map_restDet]
  rw [← h, ← RingHom.map_adjugate, ← hu, RingHom.mapMatrix_apply, ← Matrix.map_mul]
  rfl

theorem map_middleConj : (middleConj s a w t).map f = middleConj s (f ∘ a) (f w) (f t) := by
  rw [middleConj, middleConj, Matrix.map_mul, map_restInv, map_middle]

/-- The quadric of mapped parameters is the mapped quadric. -/
theorem map_quadric : (quadric s v).map f = quadric s (f ∘ v) := by
  simp only [quadric, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
    quadricLinear, quadricConst, Function.comp_apply, Function.comp_assoc, map_div₀, map_mul,
    map_sub, map_pow]
  simp only [← map_middle, ← map_middleConj, Matrix.map_apply]

/-- The entries of mapped parameters are the mapped entries. -/
theorem map_genericEntry (x : (Fin 2 ⊕ τ) × Fin 2 × Fin 2) :
    (genericEntry s v x).map f = genericEntry s (f ∘ v) x := by
  have e : (⇑f ∘ v) ∘ Sum.inl = ⇑f ∘ v ∘ Sum.inl := rfl
  rcases x with ⟨i | i, j, k⟩
  · fin_cases i
    · simp only [genericEntry, leftMatrix, Function.comp_apply, e, ← map_middle,
        ← map_middleConj, Matrix.map_apply]
      fin_cases j <;> fin_cases k <;> simp [map_inv₀]
    · simp only [genericEntry, map_C, Function.comp_apply, e, ← map_middle,
        Matrix.map_apply]
  · simp only [genericEntry, map_C, e, ← map_paramTuple]
    rfl

end Naturality

end Canon.CharacterVariety.Relator

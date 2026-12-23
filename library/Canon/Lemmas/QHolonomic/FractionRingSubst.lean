import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Substitutions in a field of rational functions

A substitution `v` of polynomials for the indeterminates of `MvPolynomial σ F` that some
substitution `w` of rational functions undoes is injective, and therefore extends to an
endomorphism of the field of rational functions `FractionRing (MvPolynomial σ F)`.  The shifts
`Q i ↦ q * Q i` of the localized `q`-Weyl algebra are of this kind.
-/

namespace MvPolynomial

variable {σ : Type*} {F : Type*} [Field F]

/-- A substitution `v` of polynomials for the indeterminates is injective on polynomials as soon
as a substitution `w` of rational functions sends each `v x` back to the indeterminate `x`. -/
theorem aeval_injective_of_aeval_comp (v : σ → MvPolynomial σ F)
    (w : σ → FractionRing (MvPolynomial σ F))
    (h : ∀ x, aeval w (v x) =
      algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (X x)) :
    Function.Injective (aeval v : MvPolynomial σ F → MvPolynomial σ F) := by
  have key : (aeval w).comp (aeval v) =
      IsScalarTower.toAlgHom F (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [h]
  intro p p' hpp
  apply IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  have h1 := congrArg (fun f => f p) key
  have h2 := congrArg (fun f => f p') key
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h1 h2
  rw [← h1, ← h2, hpp]

/-- The endomorphism of the field of rational functions that substitutes the polynomial `v x`
for each indeterminate `x`, for a substitution `v` that a substitution `w` of rational functions
undoes. -/
noncomputable def fractionRingSubst (v : σ → MvPolynomial σ F)
    (w : σ → FractionRing (MvPolynomial σ F))
    (h : ∀ x, aeval w (v x) =
      algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (X x)) :
    FractionRing (MvPolynomial σ F) →+* FractionRing (MvPolynomial σ F) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))).comp
      (aeval v : MvPolynomial σ F →ₐ[F] MvPolynomial σ F).toRingHom)
    ((IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))).comp
      (aeval_injective_of_aeval_comp v w h))

/-- On a polynomial, the endomorphism `fractionRingSubst v w h` is the substitution `v`. -/
theorem fractionRingSubst_algebraMap (v : σ → MvPolynomial σ F)
    (w : σ → FractionRing (MvPolynomial σ F))
    (h : ∀ x, aeval w (v x) =
      algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (X x))
    (p : MvPolynomial σ F) :
    fractionRingSubst v w h
        (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p) =
      algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (aeval v p) :=
  IsFractionRing.lift_algebraMap _ _

/-- An indeterminate is not zero in the field of rational functions. -/
theorem algebraMap_fractionRing_X_ne_zero (x : σ) :
    algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (X x) ≠ 0 := fun h =>
  X_ne_zero (R := F) x
    (IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
      (h.trans (map_zero _).symm))

/-- An indeterminate is not `1` in the field of rational functions. -/
theorem algebraMap_fractionRing_X_ne_one (x : σ) :
    algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (X x) ≠ 1 := fun h => by
  have h1 : (X x : MvPolynomial σ F) = 1 :=
    IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
      (h.trans (map_one _).symm)
  have h2 := congrArg (eval fun _ => (0 : F)) h1
  simp at h2

variable {ι : Type*}

/-- The substitution that multiplies each indeterminate `some j` by the power `m j` of the
indeterminate `none`, and fixes the indeterminate `none`. -/
noncomputable def scaleVar (m : ι → ℕ) : Option ι → MvPolynomial (Option ι) F
  | none => X none
  | some j => X none ^ m j * X (some j)

/-- The substitution of rational functions that divides each indeterminate `some j` by the power
`m j` of the indeterminate `none`. -/
noncomputable def unscaleVar (m : ι → ℕ) : Option ι → FractionRing (MvPolynomial (Option ι) F)
  | none => algebraMap (MvPolynomial (Option ι) F) _ (X none)
  | some j => (algebraMap (MvPolynomial (Option ι) F) _ (X none) ^ m j)⁻¹ *
      algebraMap (MvPolynomial (Option ι) F) _ (X (some j))

/-- The substitution `unscaleVar m` undoes the substitution `scaleVar m`. -/
theorem aeval_unscaleVar_scaleVar (m : ι → ℕ) (x : Option ι) :
    aeval (unscaleVar (F := F) m) (scaleVar (F := F) m x) =
      algebraMap (MvPolynomial (Option ι) F) (FractionRing (MvPolynomial (Option ι) F)) (X x) := by
  rcases x with _ | j
  · simp [scaleVar, unscaleVar]
  · have h := pow_ne_zero (m j) (algebraMap_fractionRing_X_ne_zero (F := F) (none : Option ι))
    simp only [scaleVar, unscaleVar, map_mul, map_pow, aeval_X]
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The endomorphism of the field of rational functions in the indeterminates `none` and
`some j` that multiplies each `some j` by the power `m j` of `none` and fixes `none`. -/
noncomputable def fractionRingScale (m : ι → ℕ) :
    FractionRing (MvPolynomial (Option ι) F) →+* FractionRing (MvPolynomial (Option ι) F) :=
  fractionRingSubst (scaleVar m) (unscaleVar m) (aeval_unscaleVar_scaleVar m)

/-- The endomorphism `fractionRingScale m` fixes the indeterminate `none`. -/
theorem fractionRingScale_none (m : ι → ℕ) :
    fractionRingScale (F := F) m (algebraMap (MvPolynomial (Option ι) F) _ (X none)) =
      algebraMap (MvPolynomial (Option ι) F) _ (X none) := by
  rw [fractionRingScale, fractionRingSubst_algebraMap, aeval_X]
  rfl

/-- The endomorphism `fractionRingScale m` multiplies the indeterminate `some j` by the power
`m j` of the indeterminate `none`. -/
theorem fractionRingScale_some (m : ι → ℕ) (j : ι) :
    fractionRingScale (F := F) m (algebraMap (MvPolynomial (Option ι) F) _ (X (some j))) =
      algebraMap (MvPolynomial (Option ι) F) _ (X none) ^ m j *
        algebraMap (MvPolynomial (Option ι) F) _ (X (some j)) := by
  rw [fractionRingScale, fractionRingSubst_algebraMap, aeval_X]
  simp [scaleVar]

/-- The endomorphism `fractionRingScale m` fixes the constants. -/
theorem fractionRingScale_C (m : ι → ℕ) (c : F) :
    fractionRingScale (F := F) m (algebraMap (MvPolynomial (Option ι) F) _ (C c)) =
      algebraMap (MvPolynomial (Option ι) F) _ (C c) := by
  rw [fractionRingScale, fractionRingSubst_algebraMap, aeval_C]
  rfl

/-- The endomorphisms `fractionRingScale m` compose by adding the exponents; in particular they
commute with each other. -/
theorem fractionRingScale_fractionRingScale (m m' : ι → ℕ)
    (a : FractionRing (MvPolynomial (Option ι) F)) :
    fractionRingScale m (fractionRingScale m' a) = fractionRingScale (m + m') a := by
  have h : (fractionRingScale (F := F) m).comp (fractionRingScale m') =
      fractionRingScale (m + m') := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Option ι) F))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, fractionRingScale_C]
    · intro x
      rcases x with _ | j
      · simp only [RingHom.comp_apply, fractionRingScale_none]
      · simp only [RingHom.comp_apply, fractionRingScale_some, map_mul, map_pow,
          fractionRingScale_none, Pi.add_apply, pow_add]
        ring
  exact congrArg (fun f => f a) h

end MvPolynomial

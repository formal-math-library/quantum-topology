import Canon.Lemmas.TensorCat.DimensionSignature
import Canon.Lemmas.TensorCat.WittDimension
import Canon.Lemmas.TensorCat.WittGroup.Basic

/-!
# The signature of the global dimension is a Witt invariant

For a field automorphism `σ` of `ℂ` the signature of a fusion category `C` over `ℂ` is the sign
of the real number `σ √(dim C)`, that is the quotient `σ √(dim C) / √(σ (dim C))`.  It only
depends on the class of `dim C` modulo squares of totally positive numbers, so it is the same
for Witt equivalent braided fusion categories, it is multiplicative on Deligne products, and it
is `1` on the Drinfeld centres (Ng, Rowell, Wang and Zhang).

* `TensorCat.ringEquiv_sqrt_div_sqrt_eq_sign`: the quotient is the sign;
* `TensorCat.isAlgebraic_sqrt_re_of_isTotallyPositiveB`: the square root is algebraic;
* `TensorCat.sign_ringEquiv_sqrt_globalDim_eq_of_isWittEquivalent`,
  `TensorCat.sign_ringEquiv_sqrt_globalDim_of_isDeligneProduct`,
  `TensorCat.sign_ringEquiv_sqrt_globalDim_center`: the three properties;
* `TensorCat.exists_wittGroup_monoidHom_signature`: the homomorphism on the Witt group.
-/

universe v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A totally positive number is algebraic over `ℚ`. -/
theorem isAlgebraic_of_isTotallyPositiveB {k : Type*} [Field k] [CharZero k] {x : k}
    (hx : IsTotallyPositiveB x) : IsAlgebraic ℚ x := by
  by_contra h
  obtain ⟨r, hr, he⟩ := hx 0 (by rw [minpoly.eq_zero fun h' => h h'.isAlgebraic, map_zero])
  exact hr.ne' (Complex.ofReal_eq_zero.mp he.symm)

/-- The positive square root of a totally positive complex number is algebraic over `ℚ`. -/
theorem isAlgebraic_sqrt_re_of_isTotallyPositiveB {x : ℂ} (hx : IsTotallyPositiveB x) :
    IsAlgebraic ℚ (Real.sqrt x.re : ℂ) := by
  obtain ⟨hre, heq⟩ := re_pos_and_eq_of_isTotallyPositiveB hx
  refine IsAlgebraic.of_pow two_pos ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt hre.le, ← heq]
  exact isAlgebraic_of_isTotallyPositiveB hx

/-- For a totally positive `x` the quotient `σ √x / √(σ x)` is the sign of `σ √x`. -/
theorem ringEquiv_sqrt_div_sqrt_eq_sign {x : ℂ} (hx : IsTotallyPositiveB x) (σ : ℂ ≃+* ℂ) :
    σ (Real.sqrt x.re : ℂ) / (Real.sqrt (σ x).re : ℂ) =
      ((SignType.sign (σ (Real.sqrt x.re : ℂ)).re : SignType) : ℂ) := by
  obtain ⟨hre, heq⟩ := re_pos_and_eq_of_isTotallyPositiveB hx
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_ringEquiv_sqrt_eq hx σ
  have h2 : σ x = ((s ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← hs, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt hre.le, ← heq]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  rw [h2, hs, Complex.ofReal_re, Complex.ofReal_re, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hs0 with hlt | hlt
  · rw [sign_neg hlt, abs_of_neg hlt, Complex.ofReal_neg, div_neg, div_self hsc]
    simp
  · rw [sign_pos hlt, abs_of_pos hlt, div_self hsc]
    simp

section Fusion

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [RightRigidCategory D]

/-- Fusion categories with the same class of global dimensions have the same signature. -/
theorem sign_ringEquiv_sqrt_globalDim_eq_of_globalDimClass_eq [IsFusion ℂ C] [IsFusion ℂ D]
    (h : globalDimClass ℂ C = globalDimClass ℂ D) (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt (globalDim ℂ C).re : ℂ)).re =
      SignType.sign (σ (Real.sqrt (globalDim ℂ D).re : ℂ)).re := by
  obtain ⟨a, b, ha, hb, e⟩ := globalDimClass_eq_iff.1 h
  exact sign_ringEquiv_sqrt_eq_of_mul_sq_eq (isTotallyPositive_globalDim ℂ C)
    (isTotallyPositive_globalDim ℂ D) ha hb e σ

/-- **The signature is Witt invariant.** -/
theorem sign_ringEquiv_sqrt_globalDim_eq_of_isWittEquivalent [BraidedCategory C]
    [BraidedCategory D] [IsFusion ℂ C] [IsFusion ℂ D] (h : IsWittEquivalent ℂ C D)
    (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt (globalDim ℂ C).re : ℂ)).re =
      SignType.sign (σ (Real.sqrt (globalDim ℂ D).re : ℂ)).re :=
  sign_ringEquiv_sqrt_globalDim_eq_of_globalDimClass_eq
    (globalDimClass_eq_of_isWittEquivalent h) σ

/-- **The signature is multiplicative on Deligne products.** -/
theorem sign_ringEquiv_sqrt_globalDim_of_isDeligneProduct [IsFusion ℂ C] [IsFusion ℂ D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
    [RightRigidCategory E] [IsFusion ℂ E] {T : C × D ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct ℂ T) (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt (globalDim ℂ E).re : ℂ)).re =
      SignType.sign (σ (Real.sqrt (globalDim ℂ C).re : ℂ)).re *
        SignType.sign (σ (Real.sqrt (globalDim ℂ D).re : ℂ)).re := by
  rw [globalDim_eq_mul_of_isDeligneProduct hT]
  exact sign_ringEquiv_sqrt_mul (isTotallyPositive_globalDim ℂ C)
    (isTotallyPositive_globalDim ℂ D) σ

/-- **The signature is `1` on the Drinfeld centres.** -/
theorem sign_ringEquiv_sqrt_globalDim_center [BraidedCategory C] [IsFusion ℂ C]
    {A : Type u₂} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear ℂ A] [IsFusion ℂ A]
    (h : IsBraidedEquivalent ℂ C (DrinfeldCenter A)) (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt (globalDim ℂ C).re : ℂ)).re = 1 := by
  obtain ⟨F, hB, hF, hE⟩ := h
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory ℂ (DrinfeldCenter A)
  have := hF.1
  have := hF.2.1
  rw [← globalDim_eq_of_equivalence ℂ F, globalDim_drinfeldCenter_eq_sq ℂ A]
  exact sign_ringEquiv_sqrt_sq (isTotallyPositive_globalDim ℂ A) σ

end Fusion

section WittGroup

open NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory

/-- **The signature homomorphism.**  For a field automorphism `σ` of `ℂ` the quotient
`σ √(dim C) / √(σ (dim C))` defines a homomorphism from the Witt group to `{1, -1}`. -/
theorem exists_wittGroup_monoidHom_signature (σ : ℂ ≃+* ℂ) :
    ∃ φ : WittGroup.{0, v} ℂ →* ℤˣ,
      ∀ (C : NondegenerateBraidedFusionCat.{0, v} ℂ) [RightRigidCategory C.Obj],
        ((φ (WittGroup.mk C) : ℤ) : ℂ) =
          σ (Real.sqrt (globalDim ℂ C.Obj).re : ℂ) /
            (Real.sqrt (σ (globalDim ℂ C.Obj)).re : ℂ) := by
  classical
  let d : NondegenerateBraidedFusionCat.{0, v} ℂ → ℂ := fun C =>
    haveI := C.2.2.2.2.2.2.1
    ((globalDimUnit ℂ C.Obj : ℂˣ) : ℂ)
  let f : NondegenerateBraidedFusionCat.{0, v} ℂ → ℤˣ := fun C =>
    if 0 < (σ (Real.sqrt (d C).re : ℂ)).re then 1 else -1
  have hd : ∀ (C : NondegenerateBraidedFusionCat.{0, v} ℂ) [RightRigidCategory C.Obj],
      d C = globalDim ℂ C.Obj := fun C _ =>
    haveI := C.2.2.2.2.2.2.1
    val_globalDimUnit ℂ C.Obj
  have hf : ∀ (C : NondegenerateBraidedFusionCat.{0, v} ℂ) [RightRigidCategory C.Obj],
      ((f C : ℤ) : ℂ) = ((SignType.sign (σ (Real.sqrt (globalDim ℂ C.Obj).re : ℂ)).re :
        SignType) : ℂ) := by
    intro C _
    have := C.2.2.2.2.2.2.1
    obtain ⟨s, hs0, hs⟩ :=
      exists_ne_zero_ringEquiv_sqrt_eq (isTotallyPositive_globalDim ℂ C.Obj) σ
    simp only [f, hd C, hs, Complex.ofReal_re]
    rcases lt_or_gt_of_ne hs0 with hlt | hlt
    · simp [sign_neg hlt, not_lt.2 hlt.le]
    · simp [sign_pos hlt, hlt]
  have hinj : ∀ a b : ℤˣ, ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) → a = b := fun a b h =>
    Units.ext (Int.cast_inj.1 h)
  have hW : ∀ C D : NondegenerateBraidedFusionCat.{0, v} ℂ,
      IsWittEquivalent ℂ C.Obj D.Obj → f C = f D := fun C D h => by
    have := C.2.2.2.2.2.2.1
    have := D.2.2.2.2.2.2.1
    let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory ℂ C.Obj
    let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
    refine hinj _ _ ?_
    rw [hf C, hf D, sign_ringEquiv_sqrt_globalDim_eq_of_isWittEquivalent h σ]
  have hP : ∀ C D P : NondegenerateBraidedFusionCat.{0, v} ℂ,
      IsProduct C D P → f P = f C * f D := fun C D P h => by
    have := C.2.2.2.2.2.2.1
    have := D.2.2.2.2.2.2.1
    have := P.2.2.2.2.2.2.1
    obtain ⟨T, _, hT, -⟩ := h
    let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory ℂ C.Obj
    let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
    let _ : RigidCategory P.Obj := IsMultitensor.rigidCategory ℂ P.Obj
    refine hinj _ _ ?_
    rw [Units.val_mul, Int.cast_mul, hf C, hf D, hf P,
      sign_ringEquiv_sqrt_globalDim_of_isDeligneProduct hT σ, SignType.coe_mul]
  refine ⟨WittGroup.lift f hW hP, fun C _ => ?_⟩
  have := C.2.2.2.2.2.2.1
  rw [show WittGroup.lift f hW hP (WittGroup.mk C) = f C from rfl, hf C,
    ringEquiv_sqrt_div_sqrt_eq_sign (isTotallyPositive_globalDim ℂ C.Obj) σ]

end WittGroup

end TensorCat

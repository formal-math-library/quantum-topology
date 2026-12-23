import Canon.Lemmas.TensorCat.CStar.ModuleTrace
import Canon.Lemmas.TensorCat.FusionTower.ModuleLimit
import Canon.Lemmas.TensorCat.FusionTower.Trace

/-!
# The trace of the limit algebra of the tower on a module category

Let a C*-fusion category `C` act on a unitary module category `M` with a C*-positive dagger, let
`T` be an object of `C` with Frobenius–Perron dimension `δ` and tower `W_n`, and let `X` be a
non-zero object of `M`. On the endomorphisms of `W_n ⊙ X` take the trace of the module category
with the Frobenius–Perron weights seen from `X`, divided by `δⁿ` and by the weight of `X`. These
functionals are compatible with the amplifications, because the trace of `𝟙_T ⊙ s` is `δ` times
the trace of `s`, and so they define a functional on the limit algebra. It is a faithful positive
trace, and on the endomorphisms of the unit object in the limit category of the tower it is
their trace.

## Main definitions

* `TensorCat.moduleLevelTrace T X n`: the functional of level `n`.
* `TensorCat.moduleLimitTrace T X`: the trace of the limit algebra.

## Main results

* `TensorCat.moduleLimitTrace_mul_comm`, `TensorCat.moduleLimitTrace_star`: the trace is tracial
  and compatible with the star.
* `TensorCat.moduleLimitTrace_star_mul_self_nonneg`,
  `TensorCat.eq_zero_of_moduleLimitTrace_star_mul_self`: it is positive and faithful.
* `TensorCat.moduleLimitTrace_moduleIncl`: on the endomorphisms of the unit object in the limit
  category of the tower it is the trace of the limit category.
* `TensorCat.moduleIncl_injective`: the inclusion of these endomorphisms in the limit algebra is
  injective.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction ComplexConjugate

open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsUnitaryModuleCategory C M]

/-- The trace of level `n` on the endomorphisms of `W_n ⊙ X`: the trace of the module category
with the Frobenius–Perron weights seen from `X`, divided by the `n`-th power of the
Frobenius–Perron dimension of `T` and by the weight of `X`. -/
noncomputable def moduleLevelTrace (T : C) (X : M) (n : ℕ) : End (towerObj T n ⊙ₗ X) →ₗ[ℂ] ℂ :=
  (((FPdim T : ℂ)⁻¹) ^ n * (moduleWeight C X X : ℂ)⁻¹) • moduleTrace C X (towerObj T n ⊙ₗ X)

omit [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [DaggerCategory M]
  [IsUnitaryModuleCategory C M] in
/-- The functional of level `n` is the trace of the module category seen from `X`, divided by `δⁿ`
and by the weight of `X`. -/
theorem moduleLevelTrace_apply (T : C) (X : M) (n : ℕ) (s : End (towerObj T n ⊙ₗ X)) :
    moduleLevelTrace T X n s =
      ((FPdim T : ℂ)⁻¹) ^ n * (moduleWeight C X X : ℂ)⁻¹ *
        moduleTrace C X (towerObj T n ⊙ₗ X) s :=
  rfl

/-- The traces of the levels are compatible with amplification. -/
theorem moduleLevelTrace_moduleAmp (hM : IsCStarPositive M) {T : C} (hT : FPdim T ≠ 0) (X : M)
    (n : ℕ) (s : End (towerObj T n ⊙ₗ X)) :
    moduleLevelTrace T X (n + 1) (moduleAmp T X n s) = moduleLevelTrace T X n s := by
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  have hT' : (FPdim T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  have h1 : moduleTrace C X (towerObj T (n + 1) ⊙ₗ X) (moduleAmp T X n s) =
      moduleTrace C X (T ⊙ₗ towerObj T n ⊙ₗ X) (T ⊴ₗ s) := by
    rw [moduleAmp_apply]
    refine (moduleTrace_comp_comm C hM X (αₗ T (towerObj T n) X).hom
      (T ⊴ₗ s ≫ (αₗ T (towerObj T n) X).inv)).trans ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [moduleLevelTrace_apply, moduleLevelTrace_apply, h1, moduleTrace_actionHomRight C hM,
    pow_succ]
  field_simp

/-- The functionals of the levels are compatible with the iterated amplifications. -/
theorem moduleLevelTrace_moduleAmpLE (hM : IsCStarPositive M) {T : C} (hT : FPdim T ≠ 0) (X : M)
    {m n : ℕ} (h : m ≤ n) (s : End (towerObj T m ⊙ₗ X)) :
    moduleLevelTrace T X n (moduleAmpLE T X h s) = moduleLevelTrace T X m s := by
  induction h with
  | refl => rw [moduleAmpLE_refl]
  | step h ih => rw [moduleAmpLE_succ T X h, moduleLevelTrace_moduleAmp hM hT, ih]

open Classical in
/-- The trace of the limit algebra of the tower of `T` on `X`: on the endomorphisms of level `n`
it is the trace of the module category with the Frobenius–Perron weights seen from `X`, divided
by the `n`-th power of the Frobenius–Perron dimension of `T` and by the weight of `X`. When the
Frobenius–Perron dimension of `T` is zero or the dagger of the module category is not C*-positive
the trace is defined to be zero. -/
noncomputable def moduleLimitTrace (T : C) (X : M) : TowerModuleAlg T X →ₗ[ℂ] ℂ :=
  if h : FPdim T ≠ 0 ∧ IsCStarPositive M then
    DirectLimit.Module.lift ℂ ℕ (fun n => End (towerObj T n ⊙ₗ X))
      (fun _ _ hmn => moduleAmpLE T X hmn) (moduleLevelTrace T X)
      (fun _ _ hmn s => moduleLevelTrace_moduleAmpLE h.2 h.1 X hmn s)
  else 0

/-- The weight of a non-zero object seen from itself is not zero. -/
private theorem ofReal_moduleWeight_self_ne_zero {X : M} (hX : ¬ Limits.IsZero X) :
    (moduleWeight C X X : ℂ) ≠ 0 := by
  have h : (λₗ[C] X).hom ≠ 0 := fun h0 =>
    hX ((Limits.IsZero.iff_id_eq_zero X).2 (by
      rw [← Iso.inv_hom_id (λₗ[C] X), h0, Limits.comp_zero]))
  exact Complex.ofReal_ne_zero.2 (moduleWeight_pos C X h).ne'

variable (hM : IsCStarPositive M) {T : C}

include hM

/-- The trace of the class of an endomorphism of level `n`. -/
theorem moduleLimitTrace_moduleLevelHom (hT : FPdim T ≠ 0) (X : M) (n : ℕ)
    (s : End (towerObj T n ⊙ₗ X)) :
    moduleLimitTrace T X (moduleLevelHom T X n s) =
      ((FPdim T : ℂ)⁻¹) ^ n * (moduleWeight C X X : ℂ)⁻¹ *
        moduleTrace C X (towerObj T n ⊙ₗ X) s := by
  rw [moduleLimitTrace, dif_pos ⟨hT, hM⟩]
  rfl

/-- The trace is tracial. -/
theorem moduleLimitTrace_mul_comm (hT : FPdim T ≠ 0) {X : M} (x y : TowerModuleAlg T X) :
    moduleLimitTrace T X (x * y) = moduleLimitTrace T X (y * x) := by
  obtain ⟨n, s, t, rfl, rfl⟩ := exists_moduleLevelHom₂ T X x y
  rw [← map_mul, ← map_mul, moduleLimitTrace_moduleLevelHom hM hT,
    moduleLimitTrace_moduleLevelHom hM hT]
  exact congrArg (_ * ·) (moduleTrace_comp_comm C hM X t s)

/-- The trace of the adjoint is the conjugate of the trace. -/
theorem moduleLimitTrace_star (hT : FPdim T ≠ 0) {X : M} (x : TowerModuleAlg T X) :
    moduleLimitTrace T X (star x) = conj (moduleLimitTrace T X x) := by
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  obtain ⟨n, s, rfl⟩ := exists_moduleLevelHom T X x
  rw [← map_star, moduleLimitTrace_moduleLevelHom hM hT, moduleLimitTrace_moduleLevelHom hM hT,
    map_mul, map_mul, map_pow, map_inv₀, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
  exact congrArg (_ * ·) (moduleTrace_star C hM X _ s)

/-- The trace of `x⋆ x` is a non-negative real number. -/
theorem moduleLimitTrace_star_mul_self_nonneg (hT : 0 < FPdim T) {X : M}
    (x : TowerModuleAlg T X) : 0 ≤ moduleLimitTrace T X (star x * x) := by
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  obtain ⟨n, s, rfl⟩ := exists_moduleLevelHom T X x
  rw [← map_star, ← map_mul, moduleLimitTrace_moduleLevelHom hM hT.ne']
  have h : ((FPdim T : ℂ)⁻¹) ^ n * (moduleWeight C X X : ℂ)⁻¹ =
      (((FPdim T)⁻¹ ^ n * (moduleWeight C X X)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h]
  exact mul_nonneg (Complex.zero_le_real.2 (mul_nonneg (pow_nonneg (inv_nonneg.2 hT.le) n)
    (inv_nonneg.2 (moduleWeight_nonneg C X X)))) (moduleTrace_comp_dagger_nonneg C hM X s)

/-- The trace of `x⋆ x` is a non-negative real number. -/
theorem moduleLimitTrace_star_mul_self_re_im (hT : 0 < FPdim T) {X : M}
    (x : TowerModuleAlg T X) :
    0 ≤ (moduleLimitTrace T X (star x * x)).re ∧ (moduleLimitTrace T X (star x * x)).im = 0 := by
  have h := Complex.nonneg_iff.1 (moduleLimitTrace_star_mul_self_nonneg hM hT x)
  exact ⟨h.1, h.2.symm⟩

/-- The trace is faithful. -/
theorem eq_zero_of_moduleLimitTrace_star_mul_self (hT : 0 < FPdim T) {X : M}
    (hX : ¬ Limits.IsZero X) (x : TowerModuleAlg T X)
    (h : moduleLimitTrace T X (star x * x) = 0) : x = 0 := by
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  obtain ⟨n, s, rfl⟩ := exists_moduleLevelHom T X x
  rw [← map_star, ← map_mul, moduleLimitTrace_moduleLevelHom hM hT.ne'] at h
  have h1 : ((FPdim T : ℂ)⁻¹) ^ n * (moduleWeight C X X : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (inv_ne_zero (Complex.ofReal_ne_zero.2 hT.ne')))
      (inv_ne_zero (ofReal_moduleWeight_self_ne_zero (C := C) hX))
  have h2 : moduleTrace C X (towerObj T n ⊙ₗ X) (s ≫ dagger s) = 0 :=
    (mul_eq_zero.1 h).resolve_left h1
  rw [(moduleTrace_comp_dagger_eq_zero_iff C hM X s).1 h2, map_zero]

section Incl

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- On the endomorphisms of the unit object in the limit category of the tower, the trace of the
limit algebra is the trace of the limit category. -/
theorem moduleLimitTrace_moduleIncl (hT : FPdim T ≠ 0) {X : M} (hX : ¬ Limits.IsZero X)
    (x : towerAlg T) :
    moduleLimitTrace T X (moduleIncl T X x) = TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit T) x := by
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  obtain ⟨n, y, rfl⟩ := TowerLimit.exists_levelHom (𝟙_ C) x
  rw [moduleIncl_levelHom, moduleLimitTrace_moduleLevelHom hM hT, TowerLimit.levelHom_apply,
    TowerLimit.tr_homMk hT, moduleInclLevel_apply, moduleTrace_actionHomLeft C hM,
    fpTrace_conj (ρ_ (towerObj T n)) y]
  have hw := ofReal_moduleWeight_self_ne_zero (C := C) hX
  field_simp

/-- The inclusion of the endomorphisms of the unit object in the limit category of the tower into
the limit algebra is injective. -/
theorem moduleIncl_injective (hT : 0 < FPdim T) {X : M} (hX : ¬ Limits.IsZero X) :
    Function.Injective (moduleIncl T X) := by
  refine (injective_iff_map_eq_zero (moduleIncl T X)).2 fun x hx => ?_
  have h := moduleLimitTrace_moduleIncl hM hT.ne' hX (star x * x)
  rw [map_mul, hx, mul_zero, map_zero] at h
  exact TowerLimit.eq_zero_of_tr_comp_dagger hT
    (show (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨𝟙_ C⟩ from x) h.symm

end Incl

end TensorCat

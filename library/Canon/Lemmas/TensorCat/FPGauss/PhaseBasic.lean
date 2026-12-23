import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.ModularExtension.Sixteen.WittCharge
import Canon.Lemmas.TensorCat.VecG.CentralCharge
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare

/-!
# The phase of the Frobenius–Perron Gauss sum: the basic properties

For a braided fusion category `C` over `ℂ` the phase `g / ‖g‖` of the Frobenius–Perron Gauss
sum `g`, stated without the categorical Witt group, so that it can serve to test that group.

* `TensorCat.gaussPhase`: the phase, which does not depend on the duals chosen.
* It is an invariant of braided equivalence and of Witt equivalence, multiplicative on Deligne
  products, `1` on the Drinfeld centres of fusion categories, and not zero when the Müger centre
  is trivial.
* `TensorCat.VecG.gaussPhase_semion_sq`: the phase of the semion category has square `-i`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u u₁ u₂ u₃

namespace TensorCat

/-- The phase of the Frobenius–Perron Gauss sum of a braided fusion category over `ℂ`, computed
with some choice of right duals. -/
noncomputable def gaussPhase (C : Type u) [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] : ℂ :=
  letI := (IsMultitensor.rigidCategory ℂ C).toRightRigidCategory
  fpGaussSum C / (‖fpGaussSum C‖ : ℝ)

variable {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]
  {D : Type u₂} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion ℂ D]

variable (C) in
/-- The phase can be computed with any right duals. -/
theorem gaussPhase_eq [R : RightRigidCategory C] :
    gaussPhase C = fpGaussSum C / (‖fpGaussSum C‖ : ℝ) := by
  unfold gaussPhase
  rw [@fpGaussSum_eq_of_equivalence C _ _ _ _ _ R C _ _ _ _ _
    (IsMultitensor.rigidCategory ℂ C).toRightRigidCategory _ _ (𝟭 C) _ _ _ _]

/-- Braided equivalent fusion categories have the same phase. -/
theorem IsBraidedEquivalent.gaussPhase_eq (h : IsBraidedEquivalent ℂ C D) :
    gaussPhase C = gaussPhase D := by
  obtain ⟨F, _, hF, _⟩ := h
  have := hF.additive
  have := hF.linear
  let _ := (IsMultitensor.rigidCategory ℂ C).toRightRigidCategory
  let _ := (IsMultitensor.rigidCategory ℂ D).toRightRigidCategory
  rw [TensorCat.gaussPhase_eq C, TensorCat.gaussPhase_eq D, fpGaussSum_eq_of_equivalence F]

/-- The phase of a Deligne product is the product of the phases. -/
theorem IsDeligneProduct.gaussPhase_eq_mul {E : Type u₃} [Category.{0} E] [Preadditive E]
    [Linear ℂ E] [MonoidalCategory E] [BraidedCategory E] [IsFusion ℂ E] {T : C × D ⥤ E}
    [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) :
    gaussPhase E = gaussPhase C * gaussPhase D := by
  let _ := IsMultitensor.rigidCategory ℂ C
  let _ := IsMultitensor.rigidCategory ℂ D
  let _ := IsMultitensor.rigidCategory ℂ E
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  rw [gaussPhase_eq C, gaussPhase_eq D, gaussPhase_eq E,
    fpGaussSum_eq_mul_of_isDeligneProduct hT hb, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

/-- The phase of the Drinfeld centre of a fusion category is `1`. -/
theorem gaussPhase_drinfeldCenter (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A] [IsFusion ℂ A]
    [IsFusion ℂ (DrinfeldCenter A)] : gaussPhase (DrinfeldCenter A) = 1 := by
  let _ := IsMultitensor.rigidCategory ℂ A
  let _ := IsMultitensor.rigidCategory ℂ (DrinfeldCenter A)
  obtain ⟨r, hr, e⟩ := isTotallyPositive_globalDim ℂ A (globalDim ℂ A) (minpoly.aeval ℚ _)
  rw [gaussPhase_eq, fpGaussSum_drinfeldCenter A, e, Complex.norm_real, Real.norm_of_nonneg hr.le,
    div_self (Complex.ofReal_ne_zero.2 hr.ne')]

/-- Witt equivalent fusion categories have the same phase. -/
theorem IsWittEquivalent.gaussPhase_eq (h : IsWittEquivalent ℂ C D) :
    gaussPhase C = gaussPhase D := by
  obtain ⟨-, -, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _, h₁, h₂, hP⟩ := h
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  let _ : RigidCategory D := IsMultitensor.rigidCategory ℂ D
  obtain ⟨hP₁, -⟩ := h₁.isFusion_and_globalDim
  obtain ⟨hP₂, -⟩ := h₂.isFusion_and_globalDim
  let _ : RigidCategory P₁ := IsMultitensor.rigidCategory ℂ P₁
  let _ : RigidCategory P₂ := IsMultitensor.rigidCategory ℂ P₂
  obtain ⟨a, ha, ea⟩ := h₁.fpGaussSum_eq
  obtain ⟨b, hb, eb⟩ := h₂.fpGaussSum_eq
  have e₁ : gaussPhase P₁ = gaussPhase C := by
    rw [TensorCat.gaussPhase_eq P₁, TensorCat.gaussPhase_eq C, ea, norm_mul, Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 ha.ne')]
  have e₂ : gaussPhase P₂ = gaussPhase D := by
    rw [TensorCat.gaussPhase_eq P₂, TensorCat.gaussPhase_eq D, eb, norm_mul, Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg hb.le, mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 hb.ne')]
  rw [← e₁, ← e₂, hP.gaussPhase_eq]

/-- The phase of a category with trivial Müger centre is not zero. -/
theorem gaussPhase_ne_zero (hC : HasTrivialMugerCenter C) : gaussPhase C ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have hp := @IsDeligneProduct.gaussPhase_eq_mul C _ _ _ _ _ _ C _ _ _ _ (reverseBraiding C) _
    (DrinfeldCenter C) _ _ _ _ _ _ _ _
    (DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter hC)
    DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided
  rw [gaussPhase_drinfeldCenter C] at hp
  intro h0
  rw [h0, zero_mul] at hp
  exact one_ne_zero hp

namespace VecG

open groupCohomology

/-- The semion category is non-degenerate. -/
theorem hasTrivialMugerCenter_semion :
    HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) := by
  refine VecG.hasTrivialMugerCenter fun g hg => ?_
  rcases eq_one_or_eq_genTwo g with rfl | rfl
  · rfl
  · exfalso
    have h := congrArg Units.val (hg genTwo)
    rw [semion_braid, if_pos ⟨rfl, rfl⟩] at h
    simp [imagUnit] at h
    norm_num at h

attribute [local instance] VecG.isFusion in
/-- The square of the phase of the semion category is `-i`. -/
theorem gaussPhase_semion_sq :
    gaussPhase (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ^ 2 = -Complex.I := by
  rw [TensorCat.gaussPhase_eq, (isPositiveTwist_twist semion).fpGaussSum_eq, gaussSum_twist,
    Fintype.sum_eq_add (1 : Multiplicative (ZMod 2)) genTwo one_ne_genTwo
      (fun g hg => absurd (eq_one_or_eq_genTwo g) (by tauto)),
    semion_braid, semion_braid, if_neg (fun h => one_ne_genTwo h.1), if_pos ⟨rfl, rfl⟩, div_pow,
    ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  simp [imagUnit, Complex.normSq_apply, sq]
  field_simp
  linear_combination Complex.I_sq

end VecG

end TensorCat

import Canon.Lemmas.TensorCat.ComponentPivotalModels
import Canon.Lemmas.TensorCat.ModuleTraceModels
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.FRS.MoritaEquivalence
import Canon.TensorCat.SymmetricFrobenius
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Algebras of vector spaces for tests of domain walls

The algebra `ℚ` with counit `1` and with counit `2`, the pairs, and the dimension of the space of
maps from the unit into an algebra of coordinates.
-/

namespace TensorCat.DomainWallModels

open CategoryTheory MonoidalCategory MonObj ComonObj Frobenius SymmetricFrobeniusModels
open Limits
open scoped TensorProduct

universe v u

/-- The algebra `ℚ` with the counit `c`. -/
noncomputable abbrev line (c : ℚˣ) : FrobeniusObj (FGModuleCat.of ℚ (Fin 1 → ℚ)) :=
  FGModuleCat.weightedFrobenius ℚ fun _ => c

/-- The maps from the unit into `n` coordinates form a space of dimension `n`. -/
theorem finrank_hom_unit (n : ℕ) :
    Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ (Fin n → ℚ)) = n := by
  let e : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ (Fin n → ℚ)) ≃ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun f => f.hom.hom (1 : ℚ)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      invFun := fun v => FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v)
      left_inv := fun f => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (LinearMap.ext_ring (one_smul ℚ (f.hom.hom (1 : ℚ)))))
      right_inv := fun v => one_smul ℚ v }
  rw [e.finrank_eq]
  simp

/-- `ℚ` with the counit `1` is Δ-separable and symmetric. -/
theorem line_one_comul_mul_symmetric :
    (@ComonObj.comul _ _ _ _ (line 1).toComonObj ≫ @MonObj.mul _ _ _ _ (line 1).toMonObj = 𝟙 _) ∧
      @IsSymmetricAlgebra _ _ _ _ (FGModuleCat.of ℚ (Fin 1 → ℚ)) (line 1).toMonObj _
        (Iso.refl _) (@ComonObj.counit _ _ _ _ (line 1).toComonObj) := by
  let _ := weightedCoalgebra ℚ fun _ : Fin 1 => (1 : ℚˣ)
  have : FrobeniusAlgebra ℚ (Fin 1 → ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine ⟨(comul_mul_iff _).2 ?_, (symmetric_iff _).2 fun a b => by rw [_root_.mul_comm]⟩
  change LinearMap.mul' ℚ (Fin 1 → ℚ) (copairingComul ℚ _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  ext i
  fin_cases i; simp

/-- `ℚ` with the counit `2` is not Δ-separable. -/
theorem line_two_not_comul_mul :
    ¬ @ComonObj.comul _ _ _ _ (line (Units.mk0 2 (by norm_num))).toComonObj ≫
      @MonObj.mul _ _ _ _ (line (Units.mk0 2 (by norm_num))).toMonObj = 𝟙 _ := by
  let _ := weightedCoalgebra ℚ fun _ : Fin 1 => (Units.mk0 (2 : ℚ) (by norm_num))
  have : FrobeniusAlgebra ℚ (Fin 1 → ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  have h1 := (comul_mul_iff _).1 h
  change LinearMap.mul' ℚ (Fin 1 → ℚ) (copairingComul ℚ _ _ _ 1) = _ at h1
  rw [mul'_copairingComul_one] at h1
  have h2 := congrFun h1 0
  simp at h2

/-- The symmetric braiding of vector spaces has the trivial twist. -/
theorem isTwist_refl : IsTwist (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) :=
  (isRibbon_refl_of_symmetric (C := FGModuleCat.{0} ℚ)).1

section Component

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (u : 𝟙_ M ≅ 𝟙_ M)

/-- The retract of the unit given by an automorphism of the unit. -/
@[simps]
def unitRetract : Retract (𝟙_ M) (𝟙_ M) where
  i := u.inv
  r := u.hom

/-- The component of that retract. -/
abbrev Whole := (componentSubcategory ((unitRetract u).r ≫ (unitRetract u).i)
  ((unitRetract u).r ≫ (unitRetract u).i)).FullSubcategory

/-- Every object lies in the component of an automorphism of the unit. -/
abbrev toWhole (A : M) : Whole u :=
  ⟨A, by constructor <;> simp [unitRetract]⟩

/-- A Frobenius algebra in the component of an automorphism of the unit. -/
@[instance_reducible]
def liftFrobenius (A : M) [FrobeniusObj A] : FrobeniusObj (toWhole u A) where
  one := ObjectProperty.homMk (u.inv ≫ η[A])
  mul := ObjectProperty.homMk μ[A]
  one_mul := ObjectProperty.hom_ext _ (by
    change (u.inv ≫ η[A]) ▷ A ≫ μ[A] = u.inv ▷ A ≫ (λ_ A).hom
    simp)
  mul_one := ObjectProperty.hom_ext _ (by
    change A ◁ (u.inv ≫ η[A]) ≫ μ[A] = A ◁ u.inv ≫ (ρ_ A).hom
    simp)
  mul_assoc := ObjectProperty.hom_ext _ (MonObj.mul_assoc A)
  counit := ObjectProperty.homMk (ε[A] ≫ u.hom)
  comul := ObjectProperty.homMk Δ[A]
  counit_comul := ObjectProperty.hom_ext _ (by
    change Δ[A] ≫ (ε[A] ≫ u.hom) ▷ A = (λ_ A).inv ≫ u.hom ▷ A
    simp)
  comul_counit := ObjectProperty.hom_ext _ (by
    change Δ[A] ≫ A ◁ (ε[A] ≫ u.hom) = (ρ_ A).inv ≫ A ◁ u.hom
    simp)
  comul_assoc := ObjectProperty.hom_ext _ (ComonObj.comul_assoc A)
  mul_comul := ObjectProperty.hom_ext _ (FrobeniusObj.mul_comul A)
  mul_comul' := ObjectProperty.hom_ext _ (FrobeniusObj.mul_comul' A)

end Component

/-- The opposite algebra. -/
@[instance_reducible]
def oppositeMon {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C)
    [MonObj A] : MonObj A where
  one := η[A]
  mul := (β_ A A).hom ≫ μ[A]
  one_mul := by simp [BraidedCategory.braiding_naturality_left_assoc]
  mul_one := by simp [BraidedCategory.braiding_naturality_right_assoc]
  mul_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
      MonObj.mul_assoc]
    simp only [Iso.inv_hom_id_assoc]
    rw [← BraidedCategory.yang_baxter_assoc]
    simp
/-- The multiplication of matrices is not commutative. -/
theorem matrices_not_comm :
    (β_ (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) _).hom ≫
      @MonObj.mul _ _ _ _ FGModuleCat.matrixFrobenius.toMonObj ≠
        @MonObj.mul _ _ _ _ FGModuleCat.matrixFrobenius.toMonObj := fun h => by
  have h1 := congrArg (fun f => f.hom.hom
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ] Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ))) h
  change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single (0 : Fin 2) (1 : Fin 2) 1 =
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * Matrix.single (1 : Fin 2) (0 : Fin 2) 1 :
      Matrix (Fin 2) (Fin 2) ℚ) at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

/-- The pivotal structure of vector spaces with the trivial twist. -/
@[instance_reducible]
noncomputable def vecTwistPivotal : PivotalCategoryB (FGModuleCat.{0} ℚ) :=
  twistPivotal (Iso.refl _) isTwist_refl

/-- If `f ⊗ 𝟙 = 𝟙 ⊗ g` for spaces then it is a scalar. -/
theorem exists_eq_smul_of_whisker_eq {N M : FGModuleCat.{0} ℚ} (f : N ⟶ N) (g : M ⟶ M)
    (h : f ▷ M = N ◁ g) : ∃ c : ℚ, f ▷ M = c • 𝟙 (N ⊗ M) := by
  by_cases hM : ∃ m : M.obj, m ≠ 0
  · obtain ⟨m, hm⟩ := hM
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hm
    refine ⟨φ (g.hom.hom m), ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (TensorProduct.ext' fun n x => ?_))⟩
    have h1 : f.hom.hom n ⊗ₜ[ℚ] m = n ⊗ₜ[ℚ] g.hom.hom m :=
      congrArg (fun k => k.hom.hom (n ⊗ₜ[ℚ] m)) h
    have h2 := congrArg
      (fun t => TensorProduct.rid ℚ N.obj (LinearMap.lTensor N.obj φ t)) h1
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφ, one_smul] at h2
    change f.hom.hom n ⊗ₜ[ℚ] x = φ (g.hom.hom m) • (n ⊗ₜ[ℚ] x)
    rw [h2, TensorProduct.smul_tmul']
  · simp only [ne_eq, not_exists, not_not] at hM
    refine ⟨0, ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (TensorProduct.ext' fun n x => ?_))⟩
    change f.hom.hom n ⊗ₜ[ℚ] x = (0 : ℚ) • (n ⊗ₜ[ℚ] x)
    rw [hM x, TensorProduct.tmul_zero, TensorProduct.tmul_zero, smul_zero]

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y Y' : C} [MonObj Y] [MonObj Y']

/-- Left multiplication by an element commutes with a homomorphism. -/
theorem mulLeft_comp (l : 𝟙_ C ⟶ Y) (p : Y ⟶ Y') [IsMonHom p] :
    ((λ_ Y).inv ≫ l ▷ Y ≫ μ[Y]) ≫ p = p ≫ (λ_ Y').inv ≫ (l ≫ p) ▷ Y' ≫ μ[Y'] := by
  simp only [Category.assoc, IsMonHom.mul_hom, tensorHom_def, leftUnitor_inv_naturality_assoc,
    comp_whiskerRight, whisker_exchange_assoc]

/-- Right multiplication by an element commutes with a homomorphism. -/
theorem mulRight_comp (l : 𝟙_ C ⟶ Y) (p : Y ⟶ Y') [IsMonHom p] :
    ((ρ_ Y).inv ≫ Y ◁ l ≫ μ[Y]) ≫ p = p ≫ (ρ_ Y').inv ≫ Y' ◁ (l ≫ p) ≫ μ[Y'] := by
  simp only [Category.assoc, IsMonHom.mul_hom, tensorHom_def', rightUnitor_inv_naturality_assoc,
    MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

/-- The unit multiplies as the identity from the left. -/
theorem mulLeft_one : (λ_ Y).inv ≫ η[Y] ▷ Y ≫ μ[Y] = 𝟙 Y := by simp

/-- The unit multiplies as the identity from the right. -/
theorem mulRight_one : (ρ_ Y).inv ≫ Y ◁ η[Y] ≫ μ[Y] = 𝟙 Y := by simp

/-- Left multiplication on a product of bimodules is the action on the first factor. -/
theorem comp_mulLeft {Z N M : C} [MonObj Z] {Q : BimoduleStructure Y Z N}
    {P : BimoduleStructure Z Y M} {π : N ⊗ M ⟶ Y}
    (h : Q.IsTensorOver P (BimoduleStructure.self Y) π) (l : 𝟙_ C ⟶ Y) :
    π ≫ (λ_ Y).inv ≫ l ▷ Y ≫ μ[Y] = ((λ_ N).inv ≫ l ▷ N ≫ Q.actLeft) ▷ M ≫ π := by
  have := h.left_compat
  change Y ◁ π ≫ μ[Y] = _ at this
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, this]
  simp

/-- Right multiplication on a product of bimodules is the action on the second factor. -/
theorem comp_mulRight {Z N M : C} [MonObj Z] {Q : BimoduleStructure Y Z N}
    {P : BimoduleStructure Z Y M} {π : N ⊗ M ⟶ Y}
    (h : Q.IsTensorOver P (BimoduleStructure.self Y) π) (l : 𝟙_ C ⟶ Y) :
    π ≫ (ρ_ Y).inv ≫ Y ◁ l ≫ μ[Y] = N ◁ ((ρ_ M).inv ≫ M ◁ l ≫ P.actRight) ≫ π := by
  have := h.right_compat
  change π ▷ Y ≫ μ[Y] = _ at this
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, this]
  simp

end Generic

/-- A product of two nonzero algebras is not Morita equivalent to the field. -/
theorem product_not_moritaEquivalent_unit {Y Y₁ Y₂ : FGModuleCat.{0} ℚ} [MonObj Y] [MonObj Y₁]
    [MonObj Y₂] (p₁ : Y ⟶ Y₁) (p₂ : Y ⟶ Y₂) [IsMonHom p₁] [IsMonHom p₂]
    (hY : IsLimit (BinaryFan.mk p₁ p₂)) (h₁ : ¬ IsZero Y₁) (h₂ : ¬ IsZero Y₂) :
    ¬ IsBimoduleMoritaEquivalent (𝟙_ (FGModuleCat.{0} ℚ)) Y := by
  rintro ⟨M, N, P, Q, -, π, hπ⟩
  obtain ⟨hc⟩ := hπ.isCoequalizer
  have : IsIso π := isIso_colimit_cocone_parallelPair_of_eq (by
    have h1 := Q.actRight_one
    have h2 := P.one_actLeft
    simp only [MonObj.one_def, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
      Category.id_comp] at h1 h2
    rw [h1, h2, MonoidalCategory.triangle]) hc
  let l : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ Y := hY.lift (BinaryFan.mk η[Y₁] (0 : _ ⟶ Y₂))
  have l₁ : l ≫ p₁ = η[Y₁] := hY.fac _ ⟨WalkingPair.left⟩
  have l₂ : l ≫ p₂ = 0 := hY.fac _ ⟨WalkingPair.right⟩
  let L : Y ⟶ Y := (λ_ Y).inv ≫ l ▷ Y ≫ μ[Y]
  let R : Y ⟶ Y := (ρ_ Y).inv ≫ Y ◁ l ≫ μ[Y]
  have L₁ : L ≫ p₁ = p₁ := by
    rw [mulLeft_comp, l₁, mulLeft_one, Category.comp_id]
  have L₂ : L ≫ p₂ = 0 := by
    rw [mulLeft_comp, l₂]; simp
  have R₁ : R ≫ p₁ = p₁ := by
    rw [mulRight_comp, l₁, mulRight_one, Category.comp_id]
  have R₂ : R ≫ p₂ = 0 := by
    rw [mulRight_comp, l₂]; simp
  have hLR : L = R := BinaryFan.IsLimit.hom_ext hY (L₁.trans R₁.symm) (L₂.trans R₂.symm)
  let f : N ⟶ N := (λ_ N).inv ≫ l ▷ N ≫ Q.actLeft
  let g : M ⟶ M := (ρ_ M).inv ≫ M ◁ l ≫ P.actRight
  have hf : π ≫ L = f ▷ M ≫ π := comp_mulLeft hπ l
  have hg : π ≫ R = N ◁ g ≫ π := comp_mulRight hπ l
  obtain ⟨c, hc⟩ := exists_eq_smul_of_whisker_eq f g
    ((cancel_mono π).1 (hf.symm.trans ((congrArg (π ≫ ·) hLR).trans hg)))
  have hL : L = c • 𝟙 Y := by rw [← cancel_epi π, hf, hc]; simp
  have e₁ : c • p₁ = p₁ := by rwa [hL, Linear.smul_comp, Category.id_comp] at L₁
  have e₂ : c • p₂ = 0 := by rwa [hL, Linear.smul_comp, Category.id_comp] at L₂
  have hη : ∀ (A : FGModuleCat.{0} ℚ) [MonObj A], η[A] = 0 → IsZero A := fun A _ h0 => by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← cancel_epi (λ_ A).hom, Category.comp_id, comp_zero, ← MonObj.one_mul A, h0]
    simp
  rcases eq_or_ne c 0 with rfl | hc0
  · refine h₁ (hη Y₁ ?_)
    rw [zero_smul] at e₁
    rw [← IsMonHom.one_hom p₁, ← e₁, comp_zero]
  · refine h₂ (hη Y₂ ?_)
    rw [← IsMonHom.one_hom p₂, (smul_eq_zero.1 e₂).resolve_left hc0, comp_zero]

/-- The unit object as a Frobenius algebra. -/
@[instance_reducible]
def unitFrobenius (C : Type u) [Category.{v} C] [MonoidalCategory C] : FrobeniusObj (𝟙_ C) where
  comul := (λ_ (𝟙_ C)).inv
  counit := 𝟙 _
  counit_comul := by simp
  comul_counit := by simp [unitors_inv_equal]
  comul_assoc := by monoidal
  mul_comul := by simp only [MonObj.mul_def]; monoidal
  mul_comul' := by simp only [MonObj.mul_def]; monoidal

/-- The unit is Δ-separable symmetric for the trivial twist of a symmetric category. -/
theorem unitFrobenius_comul_mul_symmetric (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] :
    letI := unitFrobenius C
    (Δ[𝟙_ C] ≫ μ[𝟙_ C] = 𝟙 _) ∧ IsSymmetricAlgebra (𝟙_ C) (Iso.refl _) ε[𝟙_ C] := by
  let _ := unitFrobenius C
  refine ⟨(λ_ (𝟙_ C)).inv_hom_id, ?_⟩
  rw [isSymmetricAlgebra_iff_pairing]
  simp [MonObj.mul_def, unitors_equal, unitors_inv_equal]

/-- The projection of the pairs to a coordinate. -/
noncomputable def proj (i : Fin 2) :
    FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 1 → ℚ) :=
  FGModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.proj i)

/-- The pairs are the product of two copies of the field. -/
noncomputable def pairsIsLimit :
    Limits.IsLimit (Limits.BinaryFan.mk (proj 0) (proj 1)) :=
  Limits.BinaryFan.isLimitMk
    (fun s => FGModuleCat.ofHom (LinearMap.pi
      ![(LinearMap.proj 0).comp s.fst.hom.hom, (LinearMap.proj 0).comp s.snd.hom.hom]))
    (fun s => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun j => by fin_cases j; rfl)))
    (fun s => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun j => by fin_cases j; rfl)))
    (fun s m h₁ h₂ => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun j => by
        fin_cases j
        · exact congrFun (congrArg (fun f => f.hom.hom x) h₁) 0
        · exact congrFun (congrArg (fun f => f.hom.hom x) h₂) 0)))

/-- The projections of the pairs are homomorphisms of algebras. -/
theorem proj_isMonHom (i : Fin 2) : @IsMonHom _ _ _ _ _ pairs.toMonObj (line 1).toMonObj (proj i) :=
  letI := pairs
  letI := line 1
  ⟨ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (funext fun _ => rfl))),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => funext fun _ => rfl))⟩

/-- Multiplication exhibits the unit object as its own tensor square over itself. -/
theorem unitSquare (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (BimoduleStructure.self (𝟙_ C)).IsTensorOver (BimoduleStructure.self (𝟙_ C))
      (BimoduleStructure.self (𝟙_ C)) μ[𝟙_ C] where
  condition := by
    change μ[𝟙_ C] ▷ 𝟙_ C ≫ μ[𝟙_ C] =
      ((α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ μ[𝟙_ C]) ≫ μ[𝟙_ C]
    rw [MonObj.mul_assoc, Category.assoc]
  isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => (λ_ (𝟙_ C)).inv ≫ s.π)
    (fun s => Iso.hom_inv_id_assoc _ _)
    (fun s m hm => by
      change μ[𝟙_ C] ≫ m = s.π at hm
      rw [← hm]
      exact (Iso.inv_hom_id_assoc (λ_ (𝟙_ C)) m).symm)⟩
  left_compat := (Iso.inv_comp_eq _).2 (MonObj.mul_assoc _) |>.symm
  right_compat := MonObj.mul_assoc _

section Linear

open MonoidalLeftAction ModuleTraceModels

/-- The identity is a module functor. -/
@[instance_reducible]
def idLeftLinear (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (𝟭 C).LeftLinear C where
  μₗ c d := 𝟙 (c ⊗ d)
  δₗ c d := 𝟙 (c ⊗ d)
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The sign of the objects as a transformation of the identity of the signs. -/
def signTransformation : 𝟭 Signs ⟶ 𝟭 Signs where
  app n := PointedSkel.ofScalar rfl (signChar n.as : ℚˣ)
  naturality m n f := PointedSkel.hom_ext (by
    by_cases h : m.as = n.as
    · simp [h, mul_comm]
    · simp [PointedSkel.val_eq_zero f h])

/-- The sign differs at the odd object. -/
theorem signTransformation_not_linear :
    ¬ (𝟙 (odd ⊗ (𝟙_ Signs)) ≫ odd ◁ signTransformation.app (𝟙_ Signs) =
      signTransformation.app (odd ⊗ 𝟙_ Signs) ≫ 𝟙 (odd ⊗ (𝟙_ Signs))) := fun h => by
  have h1 := congrArg Subtype.val h
  simp [signTransformation, signChar] at h1
  norm_num at h1

end Linear

/-- The zero space. -/
noncomputable abbrev zeroSpace : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 0 → ℚ)

/-- The zero space is a zero object. -/
theorem isZero_zeroSpace : IsZero zeroSpace :=
  (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun _ => funext fun i => i.elim0)))

/-- The zero summand of the unit. -/
noncomputable def zeroRetract : Retract zeroSpace (𝟙_ (FGModuleCat.{0} ℚ)) where
  i := 0
  r := 0
  retract := isZero_zeroSpace.eq_of_src _ _

/-- The component of the zero summand has only zero objects. -/
theorem isZero_component (X : ComponentPivotalModels.Component zeroRetract) : IsZero X := by
  have h0 : IsZero X.obj := (IsZero.iff_id_eq_zero _).2 (by
    have h := X.property.1
    simp only [zeroRetract, comp_zero, MonoidalPreadditive.zero_whiskerRight] at h
    rw [← cancel_epi (λ_ X.obj).hom, Category.comp_id, comp_zero, ← Category.id_comp (λ_ X.obj).hom,
      ← h, zero_comp])
  exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (h0.eq_of_src _ _))

/-- The field is not zero. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ (FGModuleCat.{0} ℚ)) := fun hz =>
  one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom (1 : ℚ)) ((IsZero.iff_id_eq_zero _).1 hz))

end TensorCat.DomainWallModels

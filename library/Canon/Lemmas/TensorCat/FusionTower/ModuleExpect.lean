import Canon.Lemmas.InternalEnd.Expectation
import Canon.Lemmas.TensorCat.FusionTower.ModuleLimit

/-!
# The expectation of the limit algebra of a tower on a module category

Let a unitary fusion category `C` act on a unitary module category `M`, let `T` be an object of
`C` with tower `W_n`, let `A` be an algebra of internal endomorphisms of an object `X` of `M`, and
let `ε₀ : A ⟶ 𝟙` be a morphism of `C`. The algebraic expectations
`A.expect ε₀ : End (W_n ⊙ X) → End W_n` commute with the amplifications, so they define a linear
map from the limit algebra `TowerModuleAlg T X` to the algebra `towerAlg T` of the endomorphisms
of the unit object in the limit category of the tower. When `ε₀` is a retraction of the unit of
`A` it restricts to the identity on `towerAlg T`.

## Main definitions

* `TensorCat.moduleTowerExpect T A ε₀`: the expectation of the limit algebra.

## Main results

* `TensorCat.moduleTowerExpect_levelHom`: its value on an element of level `n`.
* `TensorCat.moduleTowerExpect_moduleIncl`: it is the identity on `towerAlg T`.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] [RightRigidCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M]

/-- The algebraic expectation on the level `n`: an endomorphism `s` of `W_n ⊙ X` goes to the
endomorphism `A.expect ε₀ s` of `W_n`, seen on `W_n ⊗ 𝟙`. -/
noncomputable def moduleExpectLevel (T : C) {X : M} (A : InternalEnd C X) (ε₀ : A.obj ⟶ 𝟙_ C)
    (n : ℕ) : End (towerObj T n ⊙ₗ X) →ₗ[ℂ] TowerHom T n (𝟙_ C) (𝟙_ C) where
  toFun s := (ρ_ (towerObj T n)).hom ≫ A.expect ε₀ s ≫ (ρ_ (towerObj T n)).inv
  map_add' s t := by
    have h := A.expect_add ℂ ε₀ (c := towerObj T n) (d := towerObj T n) s t
    rw [show A.expect ε₀ (s + t) = A.expect ε₀ s + A.expect ε₀ t from h, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' r s := by
    have h := A.expect_smul ℂ ε₀ (c := towerObj T n) (d := towerObj T n) r s
    rw [show A.expect ε₀ (r • s) = r • A.expect ε₀ s from h, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply]

/-- The expectations of the levels are compatible with the amplifications. -/
theorem moduleExpectLevel_moduleAmp (T : C) {X : M} (A : InternalEnd C X) (ε₀ : A.obj ⟶ 𝟙_ C)
    (n : ℕ) (s : End (towerObj T n ⊙ₗ X)) :
    moduleExpectLevel T A ε₀ (n + 1) (moduleAmp T X n s) =
      towerAmp T n (𝟙_ C) (𝟙_ C) (moduleExpectLevel T A ε₀ n s) := by
  have h := A.expect_amplify ε₀ T (c := towerObj T n) (d := towerObj T n) s
  show (ρ_ (T ⊗ towerObj T n)).hom ≫
      A.expect ε₀ ((αₗ T (towerObj T n) X).hom ≫ T ⊴ₗ s ≫ (αₗ T (towerObj T n) X).inv) ≫
        (ρ_ (T ⊗ towerObj T n)).inv =
    (α_ T (towerObj T n) (𝟙_ C)).hom ≫
      T ◁ ((ρ_ (towerObj T n)).hom ≫ A.expect ε₀ s ≫ (ρ_ (towerObj T n)).inv) ≫
        (α_ T (towerObj T n) (𝟙_ C)).inv
  rw [h]
  monoidal

/-- The expectations of the levels are compatible with the iterated amplifications. -/
theorem moduleExpectLevel_moduleAmpLE (T : C) {X : M} (A : InternalEnd C X) (ε₀ : A.obj ⟶ 𝟙_ C)
    {m n : ℕ} (h : m ≤ n) (s : End (towerObj T m ⊙ₗ X)) :
    moduleExpectLevel T A ε₀ n (moduleAmpLE T X h s) =
      towerAmpLE T (𝟙_ C) (𝟙_ C) h (moduleExpectLevel T A ε₀ m s) := by
  induction h with
  | refl => rw [moduleAmpLE_refl, towerAmpLE_refl]
  | step h ih =>
    rw [moduleAmpLE_succ T X h, moduleExpectLevel_moduleAmp, ih, ← towerAmpLE_succ]

/-- The expectation as a function on the direct limit. -/
private noncomputable def moduleTowerExpectFun (T : C) {X : M} (A : InternalEnd C X)
    (ε₀ : A.obj ⟶ 𝟙_ C) (x : TowerModuleAlg T X) : towerAlg T :=
  DirectLimit.lift (fun _ _ h => moduleAmpLE T X h)
    (fun n s => TowerLimit.homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨𝟙_ C⟩) n
      (moduleExpectLevel T A ε₀ n s))
    (fun _ _ h s => ((congrArg (TowerLimit.homMk _) (moduleExpectLevel_moduleAmpLE T A ε₀ h s)).trans
      (TowerLimit.homMk_towerAmpLE h _)).symm) x

/-- The value of `moduleTowerExpectFun` on the class of an endomorphism `s` of level `n` is the
class of `moduleExpectLevel T A ε₀ n s`. -/
private theorem moduleTowerExpectFun_levelHom (T : C) {X : M} (A : InternalEnd C X)
    (ε₀ : A.obj ⟶ 𝟙_ C) (n : ℕ) (s : End (towerObj T n ⊙ₗ X)) :
    moduleTowerExpectFun T A ε₀ (moduleLevelHom T X n s) =
      TowerLimit.homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨𝟙_ C⟩) n
        (moduleExpectLevel T A ε₀ n s) :=
  rfl

/-- The expectation of the limit algebra of the tower on `X` onto the endomorphisms of the unit
object in the limit category of the tower: the algebraic expectation along `ε₀` on every
level. -/
noncomputable def moduleTowerExpect (T : C) {X : M} (A : InternalEnd C X) (ε₀ : A.obj ⟶ 𝟙_ C) :
    TowerModuleAlg T X →ₗ[ℂ] towerAlg T where
  toFun := moduleTowerExpectFun T A ε₀
  map_add' x y := by
    obtain ⟨n, s, t, rfl, rfl⟩ := exists_moduleLevelHom₂ T X x y
    rw [← map_add, moduleTowerExpectFun_levelHom, moduleTowerExpectFun_levelHom,
      moduleTowerExpectFun_levelHom, map_add]
    exact TowerLimit.homMk_add n _ _
  map_smul' r x := by
    obtain ⟨n, s, rfl⟩ := exists_moduleLevelHom T X x
    rw [← map_smul, moduleTowerExpectFun_levelHom, moduleTowerExpectFun_levelHom, map_smul]
    exact TowerLimit.homMk_smul n r _

/-- The expectation of an element of level `n`. -/
theorem moduleTowerExpect_levelHom (T : C) {X : M} (A : InternalEnd C X) (ε₀ : A.obj ⟶ 𝟙_ C)
    (n : ℕ) (s : towerObj T n ⊙ₗ X ⟶ towerObj T n ⊙ₗ X) :
    moduleTowerExpect T A ε₀ (moduleLevelHom T X n s) =
      TowerLimit.homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨𝟙_ C⟩) n
        ((ρ_ (towerObj T n)).hom ≫ A.expect ε₀ s ≫ (ρ_ (towerObj T n)).inv) :=
  rfl

/-- The expectation restricts to the identity on the endomorphisms of the unit object in the
limit category of the tower, when `ε₀` is a retraction of the unit of `A`. -/
theorem moduleTowerExpect_moduleIncl (T : C) {X : M} (A : InternalEnd C X) {ε₀ : A.obj ⟶ 𝟙_ C}
    (hε : η[A.obj] ≫ ε₀ = 𝟙 (𝟙_ C)) (x : towerAlg T) :
    moduleTowerExpect T A ε₀ (moduleIncl T X x) = x := by
  obtain ⟨n, y, rfl⟩ := TowerLimit.exists_levelHom (𝟙_ C) x
  rw [moduleIncl_levelHom, moduleInclLevel_apply, moduleTowerExpect_levelHom,
    A.expect_actionHomLeft hε]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

end TensorCat

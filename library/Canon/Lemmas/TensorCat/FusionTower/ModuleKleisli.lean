import Canon.Lemmas.TensorCat.FusionTower.ModuleExpect

/-!
# Morphisms `𝟙 ⟶ A` of the limit category and the limit algebra on a module category

Let a unitary fusion category `C` act on a unitary module category `M`, let `T` be an object of
`C` with tower `W_n`, and let `A` be an algebra of internal endomorphisms of an object `X` of
`M`. A morphism `f : W_n ⟶ W_n ⊗ A` of `C` gives the endomorphism `A.kleisli f` of `W_n ⊙ X`, and
this is compatible with the amplifications. Hence the morphisms from the unit object to `A` in the
limit category of the tower are identified, linearly, with the limit algebra `TowerModuleAlg T X`.
Under this identification the product of the limit algebra is the composition of morphisms of
free right `A`-modules.

## Main definitions

* `TensorCat.towerKleisli T A`: the linear map from the morphisms `𝟙 ⟶ A` of the limit category
  to the limit algebra.

## Main results

* `TensorCat.towerKleisli_bijective`: it is bijective.
* `TensorCat.towerKleisli_one`, `TensorCat.towerKleisli_mul`: the unit of `A` goes to `1`, and
  the product is that of free right `A`-modules.
* `TensorCat.towerKleisli_mul_moduleIncl`, `TensorCat.moduleIncl_mul_towerKleisli`: the products
  with the endomorphisms of the unit object.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M]

/-- The level `n` of `towerKleisli`: a morphism `f : W_n ⊗ 𝟙 ⟶ W_n ⊗ A` goes to the endomorphism
`A.kleisli (ρ⁻¹ ≫ f)` of `W_n ⊙ X`. -/
noncomputable def towerKleisliLevel (T : C) {X : M} (A : InternalEnd C X) (n : ℕ) :
    TowerHom T n (𝟙_ C) A.obj →ₗ[ℂ] End (towerObj T n ⊙ₗ X) where
  toFun f := A.kleisli ((ρ_ (towerObj T n)).inv ≫ f)
  map_add' f g := by
    rw [Preadditive.comp_add]
    exact A.kleisli_add ℂ _ _
  map_smul' r f := by
    rw [Linear.comp_smul]
    exact A.kleisli_smul ℂ r _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The map of level `n` sends `f` to `A.kleisli` of `f` precomposed with the inverse of the right
unitor of `W_n`. -/
theorem towerKleisliLevel_apply (T : C) {X : M} (A : InternalEnd C X) (n : ℕ)
    (f : towerObj T n ⊗ 𝟙_ C ⟶ towerObj T n ⊗ A.obj) :
    towerKleisliLevel T A n f = A.kleisli ((ρ_ (towerObj T n)).inv ≫ f) :=
  rfl

/-- The levels of `towerKleisli` are compatible with the amplifications. -/
theorem towerKleisliLevel_towerAmp (T : C) {X : M} (A : InternalEnd C X) (n : ℕ)
    (f : TowerHom T n (𝟙_ C) A.obj) :
    towerKleisliLevel T A (n + 1) (towerAmp T n (𝟙_ C) A.obj f) =
      moduleAmp T X n (towerKleisliLevel T A n f) := by
  have h := A.kleisli_whiskerLeft T ((ρ_ (towerObj T n)).inv ≫ f)
  show A.kleisli ((ρ_ (T ⊗ towerObj T n)).inv ≫ (α_ T (towerObj T n) (𝟙_ C)).hom ≫ T ◁ f ≫
      (α_ T (towerObj T n) A.obj).inv) =
    (αₗ T (towerObj T n) X).hom ≫ T ⊴ₗ A.kleisli ((ρ_ (towerObj T n)).inv ≫ f) ≫
      (αₗ T (towerObj T n) X).inv
  rw [← h]
  congr 1
  monoidal

/-- The maps of the levels are compatible with the iterated amplifications. -/
theorem towerKleisliLevel_towerAmpLE (T : C) {X : M} (A : InternalEnd C X) {m n : ℕ} (h : m ≤ n)
    (f : TowerHom T m (𝟙_ C) A.obj) :
    towerKleisliLevel T A n (towerAmpLE T (𝟙_ C) A.obj h f) =
      moduleAmpLE T X h (towerKleisliLevel T A m f) := by
  induction h with
  | refl => rw [towerAmpLE_refl, moduleAmpLE_refl]
  | step h ih =>
    rw [towerAmpLE_succ T _ _ h, towerKleisliLevel_towerAmp, ih, ← moduleAmpLE_succ]

/-- `towerKleisli` as a function on the direct limit. -/
private noncomputable def towerKleisliFun (T : C) {X : M} (A : InternalEnd C X)
    (f : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩) : TowerModuleAlg T X :=
  DirectLimit.lift (fun _ _ h => towerAmpLE T (𝟙_ C) A.obj h)
    (fun n y => moduleLevelHom T X n (towerKleisliLevel T A n y))
    (fun _ _ h y => ((congrArg (moduleLevelHom T X _) (towerKleisliLevel_towerAmpLE T A h y)).trans
      (moduleLevelHom_moduleAmpLE T X h _)).symm) f

/-- The value of `towerKleisliFun` on the class of a morphism `f` of level `n` is the class of
`towerKleisliLevel T A n f`. -/
private theorem towerKleisliFun_homMk (T : C) {X : M} (A : InternalEnd C X) (n : ℕ)
    (f : TowerHom T n (𝟙_ C) A.obj) :
    towerKleisliFun T A (TowerLimit.homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨A.obj⟩) n f) =
      moduleLevelHom T X n (towerKleisliLevel T A n f) :=
  rfl

/-- The linear map from the morphisms `𝟙 ⟶ A` of the limit category of the tower to the limit
algebra of the tower on `X`: the class of `f : W_n ⊗ 𝟙 ⟶ W_n ⊗ A` goes to the class of the
endomorphism `A.kleisli (ρ⁻¹ ≫ f)` of `W_n ⊙ X`. -/
noncomputable def towerKleisli (T : C) {X : M} (A : InternalEnd C X) :
    ((⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩) →ₗ[ℂ] TowerModuleAlg T X where
  toFun := towerKleisliFun T A
  map_add' f g := by
    obtain ⟨n, x, y, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f g
    rw [← TowerLimit.homMk_add, towerKleisliFun_homMk, towerKleisliFun_homMk,
      towerKleisliFun_homMk, map_add, map_add]
  map_smul' r f := by
    obtain ⟨n, x, rfl⟩ := TowerLimit.exists_homMk f
    rw [← TowerLimit.homMk_smul, towerKleisliFun_homMk, towerKleisliFun_homMk, map_smul,
      map_smul, RingHom.id_apply]

/-- The image of the class of a morphism of level `n`. -/
theorem towerKleisli_homMk (T : C) {X : M} (A : InternalEnd C X) (n : ℕ)
    (f : TowerHom T n (𝟙_ C) A.obj) :
    towerKleisli T A (TowerLimit.homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨A.obj⟩) n f) =
      moduleLevelHom T X n (A.kleisli ((ρ_ (towerObj T n)).inv ≫ f)) :=
  rfl

/-- The unit of `A` goes to the unit of the limit algebra. -/
theorem towerKleisli_one (T : C) {X : M} (A : InternalEnd C X) :
    towerKleisli T A (TowerLimit.ofHom T η[A.obj]) = 1 := by
  have h := A.kleisli_unit (𝟙 (𝟙_ C))
  rw [Category.id_comp, id_actionHomLeft] at h
  rw [← map_one (moduleLevelHom T X 0)]
  exact (towerKleisli_homMk T A 0 _).trans (congrArg (moduleLevelHom T X 0) h)

/-- The product of the limit algebra, on the morphisms `𝟙 ⟶ A` of the limit category: the
composition of morphisms of free right `A`-modules (first `f`, then `g`). -/
theorem towerKleisli_mul (T : C) {X : M} (A : InternalEnd C X)
    (f g : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩) :
    towerKleisli T A g * towerKleisli T A f =
      towerKleisli T A (f ≫ TowerLimit.ofHom T (λ_ A.obj).inv ≫
        TowerLimit.whiskerRight g A.obj ≫ TowerLimit.ofHom T μ[A.obj]) := by
  obtain ⟨n, x, y, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f g
  rw [TowerLimit.whiskerRight_homMk, TowerLimit.ofHom_eq_homMk _ n,
    TowerLimit.ofHom_eq_homMk _ n, TowerLimit.homMk_comp_homMk, TowerLimit.homMk_comp_homMk,
    TowerLimit.homMk_comp_homMk, towerKleisli_homMk, towerKleisli_homMk, towerKleisli_homMk,
    ← map_mul]
  congr 1
  have h := A.kleisli_comp ((ρ_ (towerObj T n)).inv ≫ x) ((ρ_ (towerObj T n)).inv ≫ y)
  refine h.symm.trans ?_
  congr 1
  monoidal

/-- The product of a morphism `𝟙 ⟶ A` of the limit category with an endomorphism `b` of the unit
object on the right: precomposition with `b`. -/
theorem towerKleisli_mul_moduleIncl (T : C) {X : M} (A : InternalEnd C X)
    (f : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩) (b : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨𝟙_ C⟩) :
    towerKleisli T A f * moduleIncl T X b = towerKleisli T A (b ≫ f) := by
  obtain ⟨n, x, y, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f b
  rw [TowerLimit.homMk_comp_homMk, towerKleisli_homMk, towerKleisli_homMk]
  refine (congrArg (moduleLevelHom T X n (A.kleisli ((ρ_ (towerObj T n)).inv ≫ x)) * ·)
    (moduleIncl_levelHom T X n y)).trans ?_
  rw [← map_mul, moduleInclLevel_apply]
  congr 1
  refine (A.kleisli_precomp _ _).symm.trans ?_
  congr 1
  simp

/-- The product of a morphism `𝟙 ⟶ A` of the limit category with an endomorphism `b` of the unit
object on the left: postcomposition with `b ⊗ 𝟙_A`. -/
theorem moduleIncl_mul_towerKleisli (T : C) {X : M} (A : InternalEnd C X)
    (f : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩) (b : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨𝟙_ C⟩) :
    moduleIncl T X b * towerKleisli T A f =
      towerKleisli T A (f ≫ TowerLimit.ofHom T (λ_ A.obj).inv ≫
        TowerLimit.whiskerRight b A.obj ≫ TowerLimit.ofHom T (λ_ A.obj).hom) := by
  obtain ⟨n, x, y, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f b
  rw [TowerLimit.whiskerRight_homMk, TowerLimit.ofHom_eq_homMk _ n,
    TowerLimit.ofHom_eq_homMk _ n, TowerLimit.homMk_comp_homMk, TowerLimit.homMk_comp_homMk,
    TowerLimit.homMk_comp_homMk, towerKleisli_homMk, towerKleisli_homMk]
  refine (congrArg (· * moduleLevelHom T X n (A.kleisli ((ρ_ (towerObj T n)).inv ≫ x)))
    (moduleIncl_levelHom T X n y)).trans ?_
  rw [← map_mul, moduleInclLevel_apply]
  congr 1
  refine (A.kleisli_postcomp _ _).symm.trans ?_
  congr 1
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Two elements of levels `m` and `n` of the limit algebra are equal exactly when they agree
after amplification to a common level. -/
theorem moduleLevelHom_eq_moduleLevelHom_iff (T : C) (X : M) {m n : ℕ}
    (s : End (towerObj T m ⊙ₗ X)) (t : End (towerObj T n ⊙ₗ X)) :
    moduleLevelHom T X m s = moduleLevelHom T X n t ↔
      ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k), moduleAmpLE T X hm s = moduleAmpLE T X hn t :=
  Quotient.eq

variable [RightRigidCategory C]

/-- `towerKleisli` is bijective: every endomorphism of `W_n ⊙ X` is `A.kleisli f` for exactly one
morphism `f : W_n ⟶ W_n ⊗ A`. -/
theorem towerKleisli_bijective (T : C) {X : M} (A : InternalEnd C X) :
    Function.Bijective (towerKleisli T A) := by
  constructor
  · refine (injective_iff_map_eq_zero (towerKleisli T A)).2 fun f hf => ?_
    obtain ⟨n, x, rfl⟩ := TowerLimit.exists_homMk f
    rw [towerKleisli_homMk, ← map_zero (moduleLevelHom T X n),
      moduleLevelHom_eq_moduleLevelHom_iff] at hf
    obtain ⟨k, hk, hk', hf⟩ := hf
    rw [map_zero, ← towerKleisliLevel_apply, ← towerKleisliLevel_towerAmpLE,
      towerKleisliLevel_apply] at hf
    have h1 : (ρ_ (towerObj T k)).inv ≫ towerAmpLE T (𝟙_ C) A.obj hk x = 0 := by
      have h2 := (A.kleisliEquiv ℂ (towerObj T k) (towerObj T k)).map_eq_zero_iff
        (x := (ρ_ (towerObj T k)).inv ≫ towerAmpLE T (𝟙_ C) A.obj hk x)
      exact h2.1 hf
    have h3 : towerAmpLE T (𝟙_ C) A.obj hk x = 0 := by
      rw [← cancel_epi (ρ_ (towerObj T k)).inv, h1, Limits.comp_zero]
    rw [← TowerLimit.homMk_towerAmpLE hk x, h3, TowerLimit.homMk_zero]
  · intro y
    obtain ⟨n, s, rfl⟩ := exists_moduleLevelHom T X y
    refine ⟨TowerLimit.homMk n ((ρ_ (towerObj T n)).hom ≫ A.unkleisli s), ?_⟩
    rw [towerKleisli_homMk, Iso.inv_hom_id_assoc, A.kleisli_unkleisli]

end TensorCat

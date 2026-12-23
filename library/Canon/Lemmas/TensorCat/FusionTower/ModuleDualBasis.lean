import Canon.Lemmas.TensorCat.FusionTower.ModuleKleisli
import Canon.Lemmas.TensorCat.FusionTower.Intertwiner
import Canon.Lemmas.TensorCat.FusionTower.SectorLevel

/-!
# The basis of the limit algebra of a module tower over the tower algebra

Let a unitary fusion category `C` act on a unitary module category `M`, let `T` be an object of
`C` with tower `W_n`, let `X` be an object of `M` with an algebra `A` of internal endomorphisms,
and let `F` be a frame of the object `A` in the limit category of the tower: a finite family of
morphisms `f_j : 𝟙 ⟶ A` with `∑ f_j† ≫ f_j = 𝟙`. The limit algebra `R₀` of the endomorphisms of
the objects `W_n ⊙ X` contains the algebra `N₀` of the endomorphisms of the unit object of the
limit category, and every element of `R₀` is `κ g` for exactly one morphism `g : 𝟙 ⟶ A` of the
limit category. The elements `q_j = κ f_j` generate `R₀` as a right module over `N₀`, with
coordinates `κ g ↦ g ≫ f_j†`, and the structure constants of the ring `R₀` in this family are the
matrices, in the frame and its powers, of the unit and the multiplication of the algebra `A`.

## Main definitions

* `TensorCat.moduleTowerBasis T A F j`: the element `q_j = κ f_j` of the limit algebra.
* `TensorCat.moduleTowerCoord T A F j`: the `j`-th coordinate, a linear map from the limit algebra
  to the endomorphisms of the unit object.

## Main results

* `TensorCat.sum_moduleTowerBasis_mul_moduleIncl_coord`: `∑ q_j (coord_j x) = x`.
* `TensorCat.moduleTowerCoord_mul_moduleIncl`, `TensorCat.moduleTowerCoord_moduleTowerBasis`,
  `TensorCat.exists_forall_moduleTowerCoord_mem_towerLevel`: the coordinates are linear over
  `N₀` on the right, their values at the `q_k` are the entries of the idempotent of the sector of
  the frame, and they preserve the levels from some level on.
* `TensorCat.moduleIncl_mul_moduleTowerBasis`: `b q_k = ∑ q_j λ(b)_{jk}`, with `λ` the sector of
  the frame.
* `TensorCat.sum_moduleTowerBasis_mul_unit`, `TensorCat.moduleTowerBasis_mul`: the unit of `R₀` and
  the products `q_j q_k` in terms of the matrices of the unit and the multiplication of `A`.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M] {X : M}
  (T : C) (A : InternalEnd C X) (F : TowerFrame T A.obj)

/-- The basis of the limit algebra of the module tower over the endomorphisms of the unit object
of the limit category, for a frame `f_j : 𝟙 ⟶ A` of the algebra of internal endomorphisms:
`q_j = κ f_j`. -/
noncomputable def moduleTowerBasis (j : F.J) : TowerModuleAlg T X :=
  towerKleisli T A (F.f j)

/-- The left action of the endomorphisms of the unit object on the basis is the sector of the
frame: `b q_k = ∑ q_j λ(b)_{jk}`. -/
theorem moduleIncl_mul_moduleTowerBasis (b : towerAlg T) (k : F.J) :
    moduleIncl T X b * moduleTowerBasis T A F k =
      ∑ j, moduleTowerBasis T A F j * moduleIncl T X (F.sector b j k) := by
  have h : ∀ j, moduleTowerBasis T A F j * moduleIncl T X (F.sector b j k) =
      towerKleisli T A (((F.f k ≫ TowerLimit.ofHom T (λ_ A.obj).inv ≫
        TowerLimit.whiskerRight b A.obj ≫ TowerLimit.ofHom T (λ_ A.obj).hom) ≫
          dagger (F.f j)) ≫ F.f j ≫ 𝟙 _) := fun j => by
    rw [moduleTowerBasis, towerKleisli_mul_moduleIncl, F.sector_apply,
      TowerLimit.unitWhisker_apply, Category.comp_id]
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun j _ => h j, ← map_sum, F.sum_comp_dagger_comp, Category.comp_id,
    moduleTowerBasis, moduleIncl_mul_towerKleisli]

/-- The unit of the limit algebra in the basis: the coefficients are the entries of the matrix of
the unit of the algebra of internal endomorphisms. -/
theorem sum_moduleTowerBasis_mul_unit :
    ∑ j, moduleTowerBasis T A F j *
      moduleIncl T X ((TowerFrame.unit T).intertwiner F η[A.obj] j ()) = 1 := by
  have h : ∀ j, moduleTowerBasis T A F j *
      moduleIncl T X ((TowerFrame.unit T).intertwiner F η[A.obj] j ()) =
        towerKleisli T A ((TowerLimit.ofHom T η[A.obj] ≫ dagger (F.f j)) ≫ F.f j ≫ 𝟙 _) :=
    fun j => by
      have hu : (TowerFrame.unit T).intertwiner F η[A.obj] j () =
          (TowerLimit.ofHom T η[A.obj] ≫ dagger (F.f j) :
            (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨𝟙_ C⟩) :=
        Category.id_comp (TowerLimit.ofHom T η[A.obj] ≫ dagger (F.f j))
      rw [moduleTowerBasis, towerKleisli_mul_moduleIncl, hu, Category.comp_id]
  rw [Finset.sum_congr rfl fun j _ => h j, ← map_sum, F.sum_comp_dagger_comp, Category.comp_id,
    towerKleisli_one]

/-- The products of the elements of the basis: the coefficients are the entries of the matrix of
the multiplication of the algebra of internal endomorphisms. -/
theorem moduleTowerBasis_mul (j k : F.J) :
    moduleTowerBasis T A F j * moduleTowerBasis T A F k =
      ∑ l, moduleTowerBasis T A F l *
        moduleIncl T X ((F.tensor F).intertwiner F μ[A.obj] l (j, k)) := by
  have h : ∀ l, moduleTowerBasis T A F l *
      moduleIncl T X ((F.tensor F).intertwiner F μ[A.obj] l (j, k)) =
        towerKleisli T A (((F.f k ≫ TowerLimit.ofHom T (λ_ A.obj).inv ≫
          TowerLimit.whiskerRight (F.f j) A.obj ≫ TowerLimit.ofHom T μ[A.obj]) ≫
            dagger (F.f l)) ≫ F.f l ≫ 𝟙 _) := fun l => by
    have ht : (F.tensor F).intertwiner F μ[A.obj] l (j, k) =
        ((F.f k ≫ TowerLimit.ofHom T (λ_ A.obj).inv ≫ TowerLimit.whiskerRight (F.f j) A.obj) ≫
          TowerLimit.ofHom T μ[A.obj] ≫ dagger (F.f l) : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨𝟙_ C⟩) :=
      rfl
    rw [moduleTowerBasis, towerKleisli_mul_moduleIncl, ht, Category.comp_id]
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun l _ => h l, ← map_sum, F.sum_comp_dagger_comp, Category.comp_id,
    moduleTowerBasis, moduleTowerBasis, towerKleisli_mul]

section Coord

variable [RightRigidCategory C]

/-- The coordinates of the limit algebra of the module tower in the basis of a frame `f_j` of
the algebra of internal endomorphisms: the `j`-th coordinate of `κ g` is `g ≫ f_j†`. -/
noncomputable def moduleTowerCoord (j : F.J) : TowerModuleAlg T X →ₗ[ℂ] towerAlg T :=
  (Linear.rightComp ℂ (⟨𝟙_ C⟩ : TowerLimit T) (dagger (F.f j))).comp
    (LinearEquiv.ofBijective (towerKleisli T A) (towerKleisli_bijective T A)).symm.toLinearMap

/-- The `j`-th coordinate of `κ g` is `g ≫ f_j†`. -/
theorem moduleTowerCoord_towerKleisli (j : F.J) (g : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩) :
    moduleTowerCoord T A F j (towerKleisli T A g) = g ≫ dagger (F.f j) := by
  have h : (LinearEquiv.ofBijective (towerKleisli T A) (towerKleisli_bijective T A)).symm
      (towerKleisli T A g) = g :=
    (LinearEquiv.ofBijective (towerKleisli T A) (towerKleisli_bijective T A)).symm_apply_apply g
  show (LinearEquiv.ofBijective (towerKleisli T A) (towerKleisli_bijective T A)).symm
      (towerKleisli T A g) ≫ dagger (F.f j) = g ≫ dagger (F.f j)
  rw [h]

/-- The coordinates are linear over the endomorphisms of the unit object on the right. -/
theorem moduleTowerCoord_mul_moduleIncl (j : F.J) (x : TowerModuleAlg T X) (b : towerAlg T) :
    moduleTowerCoord T A F j (x * moduleIncl T X b) = moduleTowerCoord T A F j x * b := by
  obtain ⟨g, rfl⟩ := (towerKleisli_bijective T A).2 x
  rw [towerKleisli_mul_moduleIncl, moduleTowerCoord_towerKleisli,
    moduleTowerCoord_towerKleisli, End.mul_def, Category.assoc]

/-- The coordinates of the basis are the entries of the idempotent of the sector of the
frame. -/
theorem moduleTowerCoord_moduleTowerBasis (j k : F.J) :
    moduleTowerCoord T A F j (moduleTowerBasis T A F k) = F.sector 1 j k := by
  rw [moduleTowerBasis, moduleTowerCoord_towerKleisli, TowerFrame.sector_one_apply]

/-- Every element of level `n` of the limit algebra is `κ` of a morphism of level `n`. -/
theorem exists_isOfLevel_towerKleisli {n : ℕ} {x : TowerModuleAlg T X}
    (hx : x ∈ moduleLevel T X n) :
    ∃ g : (⟨𝟙_ C⟩ : TowerLimit T) ⟶ ⟨A.obj⟩,
      TowerLimit.IsOfLevel n g ∧ towerKleisli T A g = x := by
  obtain ⟨s, rfl⟩ := mem_moduleLevel_iff.1 hx
  refine ⟨TowerLimit.homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨A.obj⟩) n
    ((ρ_ (towerObj T n)).hom ≫ A.unkleisli s), TowerLimit.isOfLevel_homMk n _, ?_⟩
  rw [towerKleisli_homMk, Iso.inv_hom_id_assoc, InternalEnd.kleisli_unkleisli]

/-- The coordinates preserve the levels from some level on. -/
theorem exists_forall_moduleTowerCoord_mem_towerLevel :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x ∈ moduleLevel T X n, ∀ j,
      moduleTowerCoord T A F j x ∈ towerLevel T n := by
  obtain ⟨n₀, h⟩ := F.exists_forall_isOfLevel
  refine ⟨n₀, fun n hn x hx j => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_isOfLevel_towerKleisli T A hx
  rw [moduleTowerCoord_towerKleisli]
  exact mem_towerLevel_iff.2 (hg.comp (h n hn j).dagger)

/-- The expansion of an element of the limit algebra in the basis: `∑ q_j (coord_j x) = x`. -/
theorem sum_moduleTowerBasis_mul_moduleIncl_coord (x : TowerModuleAlg T X) :
    ∑ j, moduleTowerBasis T A F j * moduleIncl T X (moduleTowerCoord T A F j x) = x := by
  obtain ⟨g, rfl⟩ := (towerKleisli_bijective T A).2 x
  have h : ∀ j, moduleTowerBasis T A F j *
      moduleIncl T X (moduleTowerCoord T A F j (towerKleisli T A g)) =
        towerKleisli T A ((g ≫ dagger (F.f j)) ≫ F.f j ≫ 𝟙 _) := fun j => by
    rw [moduleTowerBasis, moduleTowerCoord_towerKleisli, towerKleisli_mul_moduleIncl,
      Category.comp_id]
  rw [Finset.sum_congr rfl fun j _ => h j, ← map_sum, F.sum_comp_dagger_comp, Category.comp_id]

end Coord

end TensorCat

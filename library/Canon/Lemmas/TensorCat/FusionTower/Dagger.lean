import Canon.Lemmas.TensorCat.FusionTower.Whisker
import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.CStarPositive

/-!
# The dagger of the limit category of a tower

Let `A` be an object of a unitary fusion category `C`.  The amplification maps of the tower of `A`
commute with the dagger of `C`, since the associator is unitary and the dagger commutes with
whiskering.  Hence the dagger of `C` passes to the limit category `TowerLimit A`: the class of a
morphism of level `n` goes to the class of its dagger.  The dagger of the limit category is
positive.

## Main statements

* `TensorCat.dagger_towerAmp`, `TensorCat.dagger_towerAmpLE`: amplification commutes with the
  dagger.
* `TensorCat.TowerLimit.instDaggerCategory`: the dagger of the limit category, with
  `TensorCat.TowerLimit.dagger_homMk`, `TensorCat.TowerLimit.dagger_ofHom` and
  `TensorCat.TowerLimit.dagger_whiskerRight`.
* `TensorCat.TowerLimit.eq_zero_of_dagger_comp_self`: positivity of the dagger of the limit
  category.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

/-- Amplification by one level commutes with the dagger. -/
theorem dagger_towerAmp (n : ℕ) {c d : C} (f : TowerHom A n c d) :
    dagger (towerAmp A n c d f) = towerAmp A n d c (dagger f) := by
  rw [towerAmp_apply, towerAmp_apply]
  show dagger ((α_ A (towerObj A n) c).hom ≫ A ◁ f ≫ (α_ A (towerObj A n) d).inv) = _
  rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator_inv,
    IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_associator, Category.assoc]

/-- Iterated amplification commutes with the dagger. -/
theorem dagger_towerAmpLE {m n : ℕ} (h : m ≤ n) {c d : C} (f : TowerHom A m c d) :
    dagger (towerAmpLE A c d h f) = towerAmpLE A d c h (dagger f) := by
  induction h with
  | refl => simp
  | step h ih => rw [towerAmpLE_succ A c d h, dagger_towerAmp, ih, ← towerAmpLE_succ]

namespace TowerLimit

/-- The dagger of a morphism of the limit category, as a map: the class of the dagger of a
representative. -/
private noncomputable def daggerMap {c d : TowerLimit A} (f : c ⟶ d) : d ⟶ c :=
  DirectLimit.map (F₁ := fun n => TowerHom A n c.obj d.obj)
    (F₂ := fun n => TowerHom A n d.obj c.obj) (fun _ _ h => towerAmpLE A c.obj d.obj h)
    (fun _ _ h => towerAmpLE A d.obj c.obj h) (fun _ x => dagger x)
    (fun _ _ h x => (dagger_towerAmpLE h x).symm) f

/-- The dagger of the class of a morphism of level `n` is the class of its dagger. -/
private theorem daggerMap_homMk {c d : TowerLimit A} (n : ℕ) (f : TowerHom A n c.obj d.obj) :
    daggerMap (homMk n f) = homMk n (dagger f) :=
  rfl

/-- The dagger of the limit category: the class of a morphism of level `n` goes to the class of
its dagger. -/
noncomputable instance instDaggerCategory : DaggerCategory (TowerLimit A) where
  dagger {c d} :=
    { toFun := daggerMap
      map_add' := fun f g => by
        obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
        rw [← homMk_add, daggerMap_homMk, map_add, homMk_add, daggerMap_homMk, daggerMap_homMk]
      map_smul' := fun r f => by
        obtain ⟨n, x, rfl⟩ := exists_homMk f
        rw [← homMk_smul, daggerMap_homMk, dagger_smul, homMk_smul, daggerMap_homMk] }
  dagger_comp {c d e} f g := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
    rw [homMk_comp_homMk]
    exact (congrArg (homMk n) (dagger_comp x y)).trans (homMk_comp_homMk n _ _).symm
  dagger_dagger {c d} f := by
    obtain ⟨n, x, rfl⟩ := exists_homMk f
    exact congrArg (homMk n) (dagger_dagger x)

/-- The dagger of the class of a morphism of level `n` is the class of its dagger. -/
@[simp] theorem dagger_homMk {c d : TowerLimit A} (n : ℕ) (f : TowerHom A n c.obj d.obj) :
    dagger (homMk n f) = homMk n (dagger f) :=
  rfl

/-- The dagger of the image of a morphism of `C` is the image of its dagger. -/
@[simp] theorem dagger_ofHom {c d : C} (g : c ⟶ d) : dagger (ofHom A g) = ofHom A (dagger g) :=
  (dagger_homMk (c := ⟨c⟩) (d := ⟨d⟩) 0 (towerObj A 0 ◁ g)).trans
    (congrArg (homMk 0) (IsUnitaryFusion.dagger_whiskerLeft _ g))

/-- The right action of `C` on the limit category commutes with the dagger. -/
theorem dagger_whiskerRight {p q : TowerLimit A} (f : p ⟶ q) (z : C) :
    dagger (whiskerRight f z) = whiskerRight (dagger f) z := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [whiskerRight_homMk, dagger_homMk, dagger_homMk, whiskerRight_homMk, dagger_comp,
    dagger_comp, IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerRight,
    IsUnitaryFusion.dagger_associator, Category.assoc]

/-- The dagger of the limit category is positive, as that of `C` is: `f† ≫ f = 0` only for
`f = 0`. -/
theorem eq_zero_of_dagger_comp_self {c d : TowerLimit A} (f : c ⟶ d) (h : dagger f ≫ f = 0) :
    f = 0 := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [dagger_homMk, homMk_comp_homMk, ← homMk_zero n, homMk_eq_homMk_iff] at h
  obtain ⟨k, hk, hk', h⟩ := h
  rw [map_zero, towerAmpLE_comp, ← dagger_towerAmpLE] at h
  rw [← homMk_towerAmpLE hk x, IsUnitaryFusion.eq_zero_of_dagger_comp_self _ h, homMk_zero]

end TowerLimit

end TensorCat

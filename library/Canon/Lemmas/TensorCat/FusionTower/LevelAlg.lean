import Canon.Lemmas.TensorCat.FusionTower.LevelStar
import Canon.Lemmas.TensorCat.FusionTower.Whisker

/-!
# The levels of the limit category of a tower

A morphism of the limit category of the tower of `A` is of level `n` when it is the class of a
morphism `W_n ⊗ c ⟶ W_n ⊗ d`. The morphisms of level `n` contain the images of the morphisms of
`C` and are closed under the linear operations, composition, the right action of `C`, the dagger
and amplification. The endomorphisms of level `n` of the unit object form a finite-dimensional
star-subalgebra of the algebra of all its endomorphisms in the limit category; these subalgebras
increase with `n` and exhaust it.

## Main definitions

* `TensorCat.TowerLimit.IsOfLevel n f`: the morphism `f` of the limit category is of level `n`.
* `TensorCat.towerAlg A`: the algebra of the endomorphisms of the unit object in the limit
  category.
* `TensorCat.towerLevel A n`: its star-subalgebra of the endomorphisms of level `n`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C}

namespace TowerLimit

/-- A morphism of the limit category is *of level `n`* when it is the class of a morphism
`W_n ⊗ c ⟶ W_n ⊗ d`. -/
def IsOfLevel (n : ℕ) {p q : TowerLimit A} (f : p ⟶ q) : Prop :=
  ∃ x : TowerHom A n p.obj q.obj, homMk n x = f

/-- The class of a morphism of level `n` is of level `n`. -/
theorem isOfLevel_homMk {p q : TowerLimit A} (n : ℕ) (x : TowerHom A n p.obj q.obj) :
    IsOfLevel n (homMk (c := p) (d := q) n x) :=
  ⟨x, rfl⟩

/-- A morphism of level `m` is of every level `n ≥ m`. -/
theorem IsOfLevel.mono {m n : ℕ} (h : m ≤ n) {p q : TowerLimit A} {f : p ⟶ q}
    (hf : IsOfLevel m f) : IsOfLevel n f := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨towerAmpLE A p.obj q.obj h x, homMk_towerAmpLE h x⟩

/-- Every morphism of the limit category is of some level. -/
theorem exists_isOfLevel {p q : TowerLimit A} (f : p ⟶ q) : ∃ n, IsOfLevel n f := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  exact ⟨n, x, rfl⟩

/-- A sum of two morphisms of level `n` is of level `n`. -/
theorem IsOfLevel.add {n : ℕ} {p q : TowerLimit A} {f g : p ⟶ q} (hf : IsOfLevel n f)
    (hg : IsOfLevel n g) : IsOfLevel n (f + g) := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  exact ⟨x + y, homMk_add n x y⟩

/-- A scalar multiple of a morphism of level `n` is of level `n`. -/
theorem IsOfLevel.smul {n : ℕ} {p q : TowerLimit A} {f : p ⟶ q} (hf : IsOfLevel n f) (r : ℂ) :
    IsOfLevel n (r • f) := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨r • x, homMk_smul n r x⟩

/-- A composite of two morphisms of level `n` is of level `n`. -/
theorem IsOfLevel.comp {n : ℕ} {p q r : TowerLimit A} {f : p ⟶ q} {g : q ⟶ r}
    (hf : IsOfLevel n f) (hg : IsOfLevel n g) : IsOfLevel n (f ≫ g) := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  exact ⟨x ≫ y, (homMk_comp_homMk n x y).symm⟩

/-- The image of a morphism of `C` is of every level. -/
theorem isOfLevel_ofHom {c d : C} (g : c ⟶ d) (n : ℕ) : IsOfLevel n (ofHom A g) :=
  ⟨towerObj A n ◁ g, (ofHom_eq_homMk g n).symm⟩

/-- The right action of `C` preserves the levels. -/
theorem IsOfLevel.whiskerRight {n : ℕ} {p q : TowerLimit A} {f : p ⟶ q} (hf : IsOfLevel n f)
    (z : C) : IsOfLevel n (whiskerRight f z) := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨_, (whiskerRight_homMk n x z).symm⟩

/-- The dagger preserves the levels. -/
theorem IsOfLevel.dagger [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {n : ℕ}
    {p q : TowerLimit A} {f : p ⟶ q} (hf : IsOfLevel n f) : IsOfLevel n (dagger f) := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨DaggerCategory.dagger x, (dagger_homMk n x).symm⟩

end TowerLimit

/-- The algebra of the endomorphisms of the unit object in the limit category of the tower of
`A`: the union of the algebras of endomorphisms of the objects `W_n`. -/
abbrev towerAlg (A : C) : Type v :=
  End (⟨𝟙_ C⟩ : TowerLimit A)

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- The star-subalgebra of the endomorphisms of level `n` of the unit object in the limit
category. -/
noncomputable def towerLevel (A : C) (n : ℕ) : StarSubalgebra ℂ (towerAlg A) :=
  (TowerLimit.levelHom A (𝟙_ C) n).range

/-- An endomorphism of the unit object lies in the `n`-th level subalgebra exactly when it is of
level `n`. -/
theorem mem_towerLevel_iff {n : ℕ} {x : towerAlg A} :
    x ∈ towerLevel A n ↔ TowerLimit.IsOfLevel n (show (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩ from x) :=
  Iff.rfl

/-- The levels increase. -/
theorem towerLevel_mono (A : C) : Monotone (towerLevel A) := fun _ _ h _ hx =>
  mem_towerLevel_iff.2 ((mem_towerLevel_iff.1 hx).mono h)

/-- The levels exhaust the algebra. -/
theorem exists_mem_towerLevel (x : towerAlg A) : ∃ n, x ∈ towerLevel A n :=
  TowerLimit.exists_isOfLevel (show (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩ from x)

/-- The levels are finite-dimensional. -/
instance towerLevel_finiteDimensional (A : C) (n : ℕ) : FiniteDimensional ℂ (towerLevel A n) :=
  Module.Finite.of_surjective
    ((TowerLimit.levelHom A (𝟙_ C) n).toAlgHom.rangeRestrict.toLinearMap)
    (TowerLimit.levelHom A (𝟙_ C) n).toAlgHom.rangeRestrict_surjective

end TensorCat

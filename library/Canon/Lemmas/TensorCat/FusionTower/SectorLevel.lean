import Canon.Lemmas.TensorCat.FusionTower.Sector

/-!
# The sector of a frame preserves the levels

The morphisms of a frame of an object `c` in the limit category of the tower of `A` are finitely
many, so they are all of one level `n₀`. From that level on, the entries
`f_a† (x ⊗ 𝟙_c) f_b` of the sector of the frame at an endomorphism `x` of level `n` of the unit
object are again of level `n`.

## Main results

* `TensorCat.TowerFrame.exists_forall_isOfLevel`: the morphisms of a frame are of one common
  level.
* `TensorCat.TowerFrame.exists_forall_sector_mem_towerLevel`: the sector of a frame preserves the
  levels from some level on.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

namespace TowerFrame

open TowerLimit

/-- The morphisms of a frame are all of one level, and then of every higher level. -/
theorem exists_forall_isOfLevel {c : C} (F : TowerFrame A c) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a, IsOfLevel n (F.f a) := by
  choose m hm using fun a => exists_isOfLevel (F.f a)
  exact ⟨Finset.univ.sup m, fun n hn a =>
    (hm a).mono ((Finset.le_sup (Finset.mem_univ a)).trans hn)⟩

/-- The sector of a frame preserves the levels of the endomorphisms of the unit object from some
level on. -/
theorem exists_forall_sector_mem_towerLevel {c : C} (F : TowerFrame A c) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x ∈ towerLevel A n, ∀ a b, F.sector x a b ∈ towerLevel A n := by
  obtain ⟨n₀, h⟩ := F.exists_forall_isOfLevel
  refine ⟨n₀, fun n hn x hx a b => ?_⟩
  rw [mem_towerLevel_iff] at hx ⊢
  rw [show (F.sector x a b : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) =
      F.f b ≫ (ofHom A (λ_ c).inv ≫ whiskerRight x c ≫ ofHom A (λ_ c).hom) ≫ dagger (F.f a) from
    (F.sector_apply_eq_sectorEntry x a b).trans (F.sectorEntry_def x a b)]
  exact (h n hn b).comp ((((isOfLevel_ofHom _ n).comp ((hx.whiskerRight c).comp
    (isOfLevel_ofHom _ n)))).comp (h n hn a).dagger)

end TowerFrame

end TensorCat

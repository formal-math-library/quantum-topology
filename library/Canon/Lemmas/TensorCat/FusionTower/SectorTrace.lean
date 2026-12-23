import Canon.Lemmas.TensorCat.FusionTower.Sector
import Canon.Lemmas.TensorCat.FusionTower.Trace

/-!
# The sector of a frame scales the trace

For an object `A` of a C*-fusion category `C` with non-zero Frobenius–Perron dimension, the trace
of the limit category of the tower of `A` restricts to a trace `τ` on `N₀ = End_𝔇(𝟙)`.  The sector
`λ` of a frame of an object `c` satisfies `(τ ⊗ Tr) λ(x) = FPdim(c) τ(x)`.

## Main results

* `TensorCat.TowerFrame.sum_tr_sector`: the sector of a frame of `c` scales the trace by the
  Frobenius–Perron dimension of `c`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section SectorTrace

variable [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {A : C}

open TowerLimit in
/-- Trace scaling: `(τ ⊗ Tr) λ_c(x) = FPdim(c) τ(x)`. -/
theorem TowerFrame.sum_tr_sector (hA : FPdim A ≠ 0) {c : C} (F : TowerFrame A c)
    (x : towerAlg A) :
    ∑ a, TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A) (F.sector x a a) =
      FPdim c * TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A) x := by
  have h1 : ∀ a, TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A) (F.sector x a a) =
      TowerLimit.tr (⟨c⟩ : TowerLimit A) ((unitWhiskerHom c x ≫ dagger (F.f a)) ≫ F.f a) :=
    fun a => by
      rw [sector_apply_eq_sectorEntry, sectorEntry_def]
      exact tr_comp_comm hA (F.f a) (unitWhiskerHom c x ≫ dagger (F.f a))
  simp only [h1]
  rw [← map_sum]
  have h2 : ∑ a, ((unitWhiskerHom c x ≫ dagger (F.f a)) ≫ F.f a : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) =
      unitWhiskerHom c x := by
    have h := F.sum_comp_dagger_comp (unitWhiskerHom c x) (𝟙 _)
    simpa only [Category.comp_id] using h
  have h3 : TowerLimit.tr (⟨c⟩ : TowerLimit A) (unitWhiskerHom c x) =
      TowerLimit.tr (⟨𝟙_ C ⊗ c⟩ : TowerLimit A) (whiskerRight x c) := by
    rw [unitWhiskerHom_def]
    refine (tr_comp_comm hA (ofHom A (λ_ c).inv) (whiskerRight x c ≫ ofHom A (λ_ c).hom)).trans ?_
    have h : ofHom A (λ_ c).hom ≫ ofHom A (λ_ c).inv = 𝟙 _ := (ofIso A (λ_ c)).hom_inv_id
    rw [Category.assoc, h]
    exact congrArg _ (Category.comp_id _)
  exact (congrArg _ h2).trans (h3.trans (tr_whiskerRight hA x c))

end SectorTrace

end TensorCat

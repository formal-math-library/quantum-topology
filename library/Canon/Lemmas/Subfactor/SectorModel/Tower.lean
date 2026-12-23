/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.SectorModel.Dagger
import Canon.Lemmas.TensorCat.FusionTower.Extension
import Canon.Lemmas.TensorCat.FusionTower.SectorDagger
import Canon.Lemmas.TensorCat.FusionTower.SectorLevel
import Canon.Lemmas.TensorCat.FusionTower.SectorTrace
import Canon.Lemmas.TensorCat.Stability.Frame
import Canon.Lemmas.TensorCat.UnitarySubcategory

/-!
# The algebraic model of a tower with an extension

Let `B` be an object of a C*-fusion category `C` of which the unit object is a retract, `N₀` the
algebra of the tower of `B`, and `P` a class of objects of `C` closed under the tensor product,
each object of which carries a frame. A pre-extension `E` of the tower by an algebra object `a`
in `P`, in the frame chosen for `a`, gives a term of `Subfactor.SectorPreModel` for the full
subcategory on `P`, the algebra `a` and the Frobenius–Perron dimension: the small algebra is
`N₀` with its levels, the large algebra, its trace, the map `e`, the basis and the coordinates
are those of `E`, the functor to the sectors of `N₀` is the sector functor of the frames, and
the two stability estimates are those of the tower. Since the frames are orthonormal, the
functor to sectors of this model is compatible with the dagger of `C`.

## Main definitions and statements

* `TensorCat.TowerPreExtension.sectorPreModel`: the model of a pre-extension.
* `TensorCat.TowerPreExtension.sectorPreModel_isDagger`: the functor to sectors of the model is
  unitary in the sense of matrices, for the dagger of the full subcategory.
-/

universe v' v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C]

namespace TowerPreExtension

variable {B : C} {a : C} [MonObj a] {F : TowerFrame B a} (E : TowerPreExtension.{v'} B F)

/-- The algebra `E.R₀` is a ring. -/
instance : Ring E.R₀ :=
  E.ringR

/-- The algebra `E.R₀` is a star ring. -/
instance : StarRing E.R₀ :=
  E.starRingR

/-- `E.R₀` is a complex algebra. -/
instance : Algebra ℂ E.R₀ :=
  E.algebraR

/-- The adjoint of `E.R₀` is conjugate-linear. -/
instance : StarModule ℂ E.R₀ :=
  E.starModuleR

/-- The trace of a pre-extension is normalised. -/
theorem τ_one (hB : FPdim B ≠ 0) : E.τ 1 = 1 := by
  rw [← map_one E.ι, E.τ_ι]
  exact TowerLimit.tr_one hB

/-- The squared two-norm of a matrix over `N₀` for the trace of a pre-extension is its squared
two-norm for the trace of the tower. -/
theorem matNormSq_τ_ι {J' J : Type*} [Fintype J'] [Fintype J] (ξ : Matrix J' J (towerAlg B)) :
    Subfactor.matNormSq E.τ E.ι ξ =
      ∑ j, ∑ k, (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit B) (star (ξ j k) * ξ j k)).re := by
  unfold Subfactor.matNormSq
  simp only [E.τ_ι]

end TowerPreExtension

section Model

variable {B : C} (r : Retract (𝟙_ C) B) (hinf : ¬ FiniteDimensional ℂ (towerAlg B))
  {P : ObjectProperty C} [P.IsMonoidal] (Fr : ∀ c : P.FullSubcategory, TowerFrame B c.obj)
  {a : C} [MonObj a] (ha : P a) (E : TowerPreExtension.{v'} B (Fr ⟨a, ha⟩))

/-- **The model of a pre-extension.** A pre-extension of the tower of `B` by an algebra object
`a` of a monoidal class `P` of objects with frames, in the frame of `a`, gives the data of the
algebraic model of a subfactor for the full subcategory on `P`: the small algebra is the algebra
of the tower with its levels, the large algebra with its trace, basis and coordinates is that of
the pre-extension, the functor to the sectors is the sector functor of the frames, and the
stability estimates are those of the tower. -/
noncomputable def TowerPreExtension.sectorPreModel :
    @Subfactor.SectorPreModel.{v, u, v, v'} P.FullSubcategory _ _ _ _ ⟨a, ha⟩
      (monObjFullSubcategory P a ha) (fun c => FPdim c.obj) :=
  letI := monObjFullSubcategory P a ha
  { N₀ := towerAlg B
    R₀ := E.R₀
    ι := E.ι
    ι_injective := E.ι_injective
    Nl := towerLevel B
    Rl := E.Rl
    Nl_mono := towerLevel_mono B
    Rl_mono := E.Rl_mono
    Nl_exhaust := exists_mem_towerLevel
    Rl_exhaust := E.Rl_exhaust
    Rl_finite := E.Rl_finite
    ι_mem := E.ι_mem
    N₀_infinite := hinf
    τ := E.τ
    τ_one := E.τ_one (FPdim_pos_of_retract_unit r).ne'
    τ_comm := E.τ_comm
    τ_star := E.τ_star
    τ_nonneg := E.τ_nonneg
    τ_faithful := E.τ_faithful
    gens := E.gens
    adjoin_gens := E.adjoin_gens
    gens_idem := E.gens_idem
    Φ := towerSect P Fr
    faithful := towerSect_faithful Fr r
    Φ_star := fun c x => map_star (Fr c).sector x
    Φ_trace := fun c x => by
      simp only [E.τ_ι]
      exact (Fr c).sum_tr_sector (FPdim_pos_of_retract_unit r).ne' x
    Φ_level := fun c => (Fr c).exists_forall_sector_mem_towerLevel
    stab := fun c d => by
      obtain ⟨K, m₀, n₀, h⟩ := TowerFrame.exists_stability_towerLevel r (Fr c) (Fr d)
      refine ⟨K, m₀, n₀, fun n hn ξ hξl hξc hξi ζ hζl hζc hζi => ?_⟩
      obtain ⟨g, hg⟩ := h n hn ξ hξl hξc hξi ζ hζl hζc hζi
      refine ⟨ObjectProperty.homMk g, ?_⟩
      rw [E.matNormSq_τ_ι, E.matNormSq_τ_ι]
      exact hg
    stab_unit := by
      obtain ⟨K, m₀, h⟩ := TowerLimit.exists_stability_unit_towerLevel r
      refine ⟨K, m₀, fun n ξ hξ hξc ζ hζ hζc => ?_⟩
      obtain ⟨s, hs⟩ := h n ξ hξ hξc ζ hζ hζc
      refine ⟨s, ?_⟩
      rw [E.τ_ι, E.τ_ι]
      exact hs
    e := E.e
    e_ι := E.e_ι
    e_mul_ι := E.e_mul_ι
    e_ι_mul := E.e_ι_mul
    e_level := E.e_level
    q := E.q
    coord := E.coord
    coord_mul_ι := E.coord_mul_ι
    coord_q := E.coord_q
    coord_level := E.coord_level
    expand := E.expand
    left := E.left
    unit := by
      rw [towerSect_ε_comp_map_mat]
      exact E.unit
    mul := fun j k => by
      rw [towerSect_μ_comp_map_mat]
      exact E.mul j k }

attribute [local instance] daggerFullSubcategory

/-- The functor to sectors of the model of a pre-extension is compatible with the dagger of the
full subcategory: the matrix of the dagger of a morphism is the conjugate transpose of its
matrix, and the matrices of the tensorator and of the unit of the monoidal structure are
unitary. -/
theorem TowerPreExtension.sectorPreModel_isDagger :
    letI := monObjFullSubcategory P a ha
    (E.sectorPreModel r hinf Fr ha).toSectorCore.IsDagger :=
  ⟨fun g => towerSect_map_dagger_mat Fr g, fun c d => towerSect_δ_mat Fr c d, towerSect_η_mat Fr⟩

end Model

end TensorCat

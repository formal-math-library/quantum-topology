import Canon.Lemmas.InternalEnd.Unit
import Canon.Lemmas.TensorCat.FusionTower.Extension
import Canon.Lemmas.TensorCat.FusionTower.ModuleDualBasis
import Canon.Lemmas.TensorCat.FusionTower.ModuleExpectLaws
import Canon.Lemmas.TensorCat.FusionTower.ModuleLimitTrace

/-!
# The pre-extension of a tower given by a module category

Let a C*-fusion category `C` act on a unitary module category `M` with a C*-positive dagger, let
`T` be an object of `C` of which the unit object is a retract, let `X` be a non-zero object of `M`
and `A` an algebra of internal endomorphisms of `X`. The limit algebra of the algebras of
endomorphisms of the objects `W_n ⊙ X`, with its levels, its trace, the expectation along a
retraction of the unit of `A` and the basis given by a frame of `A`, is a pre-extension of the
tower of `T` by the algebra object `A`.

## Main results

* `TensorCat.nonempty_towerPreExtension`: the tower of `T` has a pre-extension by `A`, for every
  frame of `A`.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M]

/-- The module category gives a pre-extension of the tower of `T` by an algebra `A` of internal
endomorphisms of a non-zero object `X`, for every frame of `A`: the limit algebra of the algebras
of endomorphisms of the objects `W_n ⊙ X`. -/
theorem nonempty_towerPreExtension (hM : IsCStarPositive M) {T : C} (r : Retract (𝟙_ C) T)
    {X : M} (hX : ¬ Limits.IsZero X) (A : InternalEnd C X) (F : TowerFrame T A.obj) :
    Nonempty (TowerPreExtension.{v₂} T F) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  obtain ⟨ε₀, hε⟩ := A.exists_retraction_one ℂ hX
  have hT : 0 < FPdim T := FPdim_pos_of_retract_unit r
  exact ⟨{
    R₀ := TowerModuleAlg T X
    ι := moduleIncl T X
    ι_injective := moduleIncl_injective hM hT hX
    Rl := moduleLevel T X
    Rl_mono := moduleLevel_mono T X
    Rl_exhaust := exists_mem_moduleLevel T X
    Rl_finite := fun n => moduleLevel_finiteDimensional T X n
    ι_mem := fun _ _ hx => moduleIncl_mem_moduleLevel T X hx
    τ := moduleLimitTrace T X
    τ_ι := moduleLimitTrace_moduleIncl hM hT.ne' hX
    τ_comm := moduleLimitTrace_mul_comm hM hT.ne'
    τ_star := moduleLimitTrace_star hM hT.ne'
    τ_nonneg := moduleLimitTrace_star_mul_self_re_im hM hT
    τ_faithful := eq_zero_of_moduleLimitTrace_star_mul_self hM hT hX
    gens := {a | star a * a * (star a * a) = star a * a}
    adjoin_gens := adjoin_partialIsometry_towerModuleAlg hM T X
    gens_idem := fun _ h => h
    e := moduleTowerExpect T A ε₀
    e_ι := moduleTowerExpect_moduleIncl T A hε
    e_mul_ι := moduleTowerExpect_mul_moduleIncl T A ε₀
    e_ι_mul := fun b x => moduleTowerExpect_moduleIncl_mul T A ε₀ x b
    e_level := ⟨0, fun _ _ _ hx => moduleTowerExpect_mem_towerLevel T A ε₀ hx⟩
    q := moduleTowerBasis T A F
    coord := moduleTowerCoord T A F
    coord_mul_ι := moduleTowerCoord_mul_moduleIncl T A F
    coord_q := moduleTowerCoord_moduleTowerBasis T A F
    coord_level := exists_forall_moduleTowerCoord_mem_towerLevel T A F
    expand := sum_moduleTowerBasis_mul_moduleIncl_coord T A F
    left := moduleIncl_mul_moduleTowerBasis T A F
    unit := sum_moduleTowerBasis_mul_unit T A F
    mul := moduleTowerBasis_mul T A F }⟩

end TensorCat

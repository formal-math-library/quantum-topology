import Canon.Lemmas.FurtherTheory.AGS.FlatnessRelations
import Canon.Lemmas.Supplements.AGS.ModuliProjection

/-!
# The moduli algebra by flatness relations

The projection from the invariant elements of the loop algebra onto the moduli algebra is defined by
the central projection `χ⁰ ∏_ν χ^(K ν)`.  Here it is the quotient map by the relations that give the
quantum characters of the loops the values of their labels.

## Main results

* `Supplements.AGS.isModuliProjection_iff_relations`: the quotient by the flatness relations.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj TensorCat
open _root_.AGS FurtherTheory.AGS
open DefectTQFT.AGS (IsModuliProjection)

namespace Supplements.AGS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The moduli algebra is the quotient by the flatness relations.**  Over a complex modular
category a linear map `π` is the projection onto the moduli algebra for the labels `K` if and only
if it is the quotient map of algebras by the least two-sided ideal that contains the relations
`c^b = d(b)` for the loop around the cilium and `c^b = s_{K_ν b} / d(K_ν)` for the loop around the
`ν`-th marked point, where `b` runs through the labels. -/
theorem isModuliProjection_iff_relations {θ : 𝟭 C ≅ 𝟭 C} {F : BraidedCategory.CoendAlgebra C}
    {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
    {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸} :
    IsModuliProjection ℂ θ F g K π ↔ IsModular ℂ θ ∧
      ∃ (κ : 𝟭 C ≅ 𝟭 C) (M : Monodromy (graphAlgebra F g m).X), κ ≪≫ κ = θ.symm ∧
        IsBoundaryMonodromy κ F g m M ∧ Function.Surjective π ∧
        (∀ x y, π (invariantMul x y) = π x * π y) ∧ π η[(graphAlgebra F g m).X] = 1 ∧
        IsLeast {I : Submodule ℂ (𝟙_ C ⟶ (graphAlgebra F g m).X) |
          (∀ x ∈ I, ∀ y, invariantMul x y ∈ I ∧ invariantMul y x ∈ I) ∧
          (∀ b : TensorCat.SimpleClass C, quantumCharacter κ M b.out -
            ribbonScalarDim ℂ θ b.out • η[(graphAlgebra F g m).X] ∈ I) ∧
          ∀ ν (b : TensorCat.SimpleClass C),
            quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) ν)) b.out -
              (sMatrix ℂ θ (K ν.rev) b / ribbonScalarDim ℂ θ (K ν.rev).out) •
                η[(graphAlgebra F g m).X] ∈ I} (LinearMap.ker π) := by
  have key : ∀ {κ : 𝟭 C ≅ 𝟭 C} {M : Monodromy (graphAlgebra F g m).X}, IsModular ℂ θ →
      κ ≪≫ κ = θ.symm → IsBoundaryMonodromy κ F g m M → _ := fun {κ M} h hκ hM =>
    isLeast_ker_markedProjection (k := ℂ) (κ := κ) (by rwa [hκ, Iso.symm_symm_eq]) hM (K ∘ Fin.rev)
  have hone : ∀ {p : 𝟙_ C ⟶ (graphAlgebra F g m).X},
      η[(graphAlgebra F g m).X] - p ∈ LinearMap.ker π →
      π η[(graphAlgebra F g m).X] = π p := fun {p} hp => by
    rw [← sub_add_cancel η[(graphAlgebra F g m).X] p, map_add, LinearMap.mem_ker.1 hp, zero_add]
  constructor
  · rintro ⟨h, -, κ, M, hκ, hM, ⟨he, hem, he1, hek⟩, -⟩
    obtain ⟨-, -, J, hJ, hp, hleast⟩ := key h hκ hM
    rw [hκ, Iso.symm_symm_eq] at hleast
    obtain rfl : LinearMap.ker π = J := Submodule.ext fun x => by rw [LinearMap.mem_ker, hek, hJ]
    exact ⟨h, κ, M, hκ, hM, he, hem, (hone hp).trans he1, hleast⟩
  · rintro ⟨h, κ, M, hκ, hM, he, hem, he1, hek⟩
    obtain ⟨-, -, J, hJ, hp, hleast⟩ := key h hκ hM
    rw [hκ, Iso.symm_symm_eq] at hleast
    obtain rfl := hek.unique hleast
    exact isModuliProjection h hκ hM ⟨he, hem, (hone hp).symm.trans he1, fun x => by
      rw [← hJ, LinearMap.mem_ker]⟩

end Supplements.AGS

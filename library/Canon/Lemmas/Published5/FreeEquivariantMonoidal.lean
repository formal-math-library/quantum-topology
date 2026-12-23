/-
Values of the tensor structure of the functor to the equivariantization of a de-equivariantization.
-/
import Canon.Published5.FreeEquivariant

/-!
# The tensor structure of the free modules as equivariant objects

Let `D` be a monoidal category over the representations of a finite group `G`, and `A` the algebra
of functions on `G` in `D`. The tensor structure of the functor `X ↦ A ⊗ X` to the equivariant
objects of the de-equivariantization of `D` comes from the multiplication and the unit of `A`.

* `Published5.μ_freeEquivariant`: the isomorphism `(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)`.
* `Published5.ε_freeEquivariant`: the isomorphism `A ≅ A ⊗ 𝟙`.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (Φ : CentralFunctor (Rep.FinDim k G) D)

/-- The tensor structure multiplies the functions. -/
theorem μ_freeEquivariant (X Y : D) :
    μ (Mod.forget Φ.regularAlgebra.X) ((freeOver Φ).obj X) ((freeOver Φ).obj Y) ≫
      (μ (freeEquivariant Φ).toFunctor X Y).1.hom = freeProduct Φ X Y :=
  (existsUnique_freeMonoidal Φ).choose_spec.1 X Y

/-- The unit isomorphism takes the unit of `A` to the unit of `A`. -/
theorem ε_freeEquivariant :
    ε (Mod.forget (D := D) Φ.regularAlgebra.X) ≫ (ε (freeEquivariant Φ).toFunctor).1.hom =
      (λ_ (𝟙_ D)).inv ≫ MonObj.one ▷ 𝟙_ D := by
  let U := Equivariant.forget Φ.deEquivAction ⋙ Mod.forget Φ.regularAlgebra.X
  let : ((freeEquivariant Φ).toFunctor ⋙ U).LaxMonoidal := freeLaxMonoidal Φ
  have : (Mod.forget (D := D) Φ.regularAlgebra.X).Faithful := ⟨fun hf => Mod.hom_ext _ _ hf⟩
  exact (congrArg (· ≫ _) (Category.comp_id _)).symm.trans (ε_comp_map_ε (U := U)
    ((exists_freeUnitIso Φ).imp fun _ => (congrArg (· ≫ _) (Category.comp_id _)).trans)
    (isSplitEpi_μ_forget Φ)
    fun X Y => (congrArg (· ≫ _) (Category.comp_id _)).trans (μ_freeEquivariant Φ X Y))

end Published5

end

/-
The central functor of a braided functor from the representations of a group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The central functor of a braided functor

A braided functor from the finite-dimensional representations of a group to a braided category
`D`, composed with the embedding of `D` in its Drinfeld centre, is a central functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v w u

namespace TensorCat.Gauging

variable {k : Type v} [Field k] {G : Type v} [Group G] {D : Type u} [Category.{w} D]
  [MonoidalCategory D] [BraidedCategory D]

/-- The central functor given by a braided functor `ι` from the finite-dimensional
representations of a group to a braided category `D`: a representation `V` goes to `ι V`, with
half-braiding the braiding of `ι V` with the objects of `D`. It is braided for either braiding of
the centre, as the representations form a symmetric category. -/
def centralFunctorOfBraided (ι : Rep.FinDim k G ⥤ D) [ι.Braided] :
    CentralFunctor (Rep.FinDim k G) D :=
  letI : BraidedCategory (Center D) := reverseBraiding (Center D)
  { toFunctor := ι ⋙ Center.ofBraided D
    braided :=
      { toMonoidal := inferInstance
        braided := fun X Y => by
          apply Center.ext
          simp only [Center.comp_f, Functor.LaxMonoidal.comp_μ, Center.ofBraided_μ_f,
            Functor.comp_map, Center.ofBraided_map_f, Functor.comp_obj]
          have hβ : (β_ ((Center.ofBraided D).obj (ι.obj X))
              ((Center.ofBraided D).obj (ι.obj Y))).hom.f = (β_ (ι.obj Y) (ι.obj X)).inv := by
            change inv (β_ (ι.obj Y) (ι.obj X)).hom = _
            exact IsIso.Iso.inv_hom _
          rw [hβ]
          erw [Category.id_comp, Category.id_comp]
          have h (U V : Rep.FinDim k G) : μ ι U V ≫ ι.map (β_ U V).hom =
              (β_ (ι.obj U) (ι.obj V)).hom ≫ μ ι V U := Functor.LaxBraided.braided U V
          refine (cancel_epi (β_ (ι.obj Y) (ι.obj X)).hom).1 (Eq.trans ?_
            (Iso.hom_inv_id_assoc (β_ (ι.obj Y) (ι.obj X)) (μ ι Y X)).symm)
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι.map (β_ X Y).hom)
            (h Y X).symm).trans (by
              rw [Category.assoc, ← ι.map_comp, SymmetricCategory.symmetry, ι.map_id,
                Category.comp_id])) } }

variable (ι : Rep.FinDim k G ⥤ D) [ι.Braided]

/-- The unit comparison of the functor to `D` under the central functor of `ι` is that of `ι`. -/
theorem centralFunctorOfBraided_ε :
    ε ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) = ε ι := by
  change 𝟙 (𝟙_ D) ≫ (𝟙 (𝟙_ D) ≫ ε ι) = _
  simp

/-- The tensor comparison of the functor to `D` under the central functor of `ι` is that of
`ι`. -/
theorem centralFunctorOfBraided_μ (V W : Rep.FinDim k G) :
    μ ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) V W = μ ι V W := by
  change 𝟙 (ι.obj V ⊗ ι.obj W) ≫ (𝟙 (ι.obj V ⊗ ι.obj W) ≫ μ ι V W) = _
  simp

/-- The functor to `D` under the central functor of `ι` carries braidings to braidings. -/
theorem centralFunctorOfBraided_braided (V W : Rep.FinDim k G) :
    μ ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) V W ≫
        ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).map (β_ V W).hom =
      (β_ (((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).obj V)
          (((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).obj W)).hom ≫
        μ ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) W V := by
  rw [centralFunctorOfBraided_μ, centralFunctorOfBraided_μ]
  exact Functor.LaxBraided.braided V W

end TensorCat.Gauging

end

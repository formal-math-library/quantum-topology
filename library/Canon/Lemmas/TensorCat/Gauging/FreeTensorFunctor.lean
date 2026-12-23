/-
The free module functor to a de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage
import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.TensorCat.Gauging.DeEquivariantization

/-!
# The free module functor to a de-equivariantization

Let `A` be the algebra of functions on a finite group in a braided category `D`.  The functor that
sends an object `X` of `D` to the free module `A ⊗ X` is a tensor functor from `D` to the category
of `A`-modules with the tensor product over `A`.
-/

open CategoryTheory MonoidalCategory

universe v w u

namespace TensorCat

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsIdempotentComplete D]
  (ι : Rep.FinDim k G ⥤ D) [ι.Braided]

/-- The free module functor is a tensor functor from `D` to its de-equivariantization. -/
theorem nonempty_monoidal_freeMod (hι : IsTensorFunctor k ι) :
    letI := deEquivTensorCategory ι
    Nonempty (Gauging.freeMod (deEquivAlgebra ι).X).Monoidal := by
  refine Gauging.braidedViaCenter_eq ι ▸ ?_
  let T := Gauging.centralFunctorOfBraided ι
  let := T.tensorCategory
  let := T.tensorProjection
  have := Gauging.isCommMonObj_ofBraided ι
  exact ⟨Gauging.freeModMonoidal (Gauging.centralFunctorOfBraided_regularBraiding ι)
    T.tensorCategory_spec.1⟩

/-- The tensor product over `A` of a module `M` with the free module on `Y` is `M ⊗ Y`. -/
theorem nonempty_tensor_freeMod_iso (hι : IsTensorFunctor k ι) (M : Mod D (deEquivAlgebra ι).X)
    (Y : D) :
    letI := deEquivTensorCategory ι
    Nonempty ((M ⊗ (Gauging.freeMod (deEquivAlgebra ι).X).obj Y).X ≅ M.X ⊗ Y) := by
  revert M
  refine Gauging.braidedViaCenter_eq ι ▸ fun M => ?_
  let T := Gauging.centralFunctorOfBraided ι
  let := T.tensorCategory
  let := T.tensorProjection
  have := Gauging.isCommMonObj_ofBraided ι
  exact ⟨(Gauging.tensorFreeIso (Gauging.centralFunctorOfBraided_regularBraiding ι)
    T.tensorCategory_spec.1 M Y).symm⟩

end TensorCat

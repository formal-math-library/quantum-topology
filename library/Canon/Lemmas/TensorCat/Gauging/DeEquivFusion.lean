/-
De-equivariantizations are fusion.
-/
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage
import Canon.Lemmas.TensorCat.Gauging.ModFusion
import Canon.Lemmas.TensorCat.Gauging.ModRigid

/-!
# The de-equivariantization is a fusion category

The modules over the image of the functions on `G` in a braided fusion category form a fusion
category with a braided `G`-crossed structure which is the one of the de-equivariantization.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj

universe v w u

namespace TensorCat.Gauging

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G]
  {D : Type u} [Category.{w} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [IsIdempotentComplete D]
  (ι : Rep.FinDim k G ⥤ D) [ι.Braided] [ι.Full]

/-- The de-equivariantization along the representations is a fusion category. -/
theorem isFusion_deEquiv (hι : IsTensorFunctor k ι) :
    letI := (centralFunctorOfBraided ι).tensorCategory
    IsFusion k (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) := by
  let := (centralFunctorOfBraided ι).tensorCategory
  let := (centralFunctorOfBraided ι).tensorProjection
  have := isCommMonObj_ofBraided ι
  have h := (centralFunctorOfBraided ι).tensorCategory_spec.1
  let := IsMultitensor.rigidCategory k D
  exact isFusion_mod_of_rigid (T := centralFunctorOfBraided ι) h
    (bijective_smul_one_ofBraided ι hι)
    (nonempty_rigidCategory_mod (centralFunctorOfBraided_regularBraiding ι) h)

end TensorCat.Gauging

end

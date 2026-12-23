/-
The functions on a group in the image of a braided functor.
-/
import Canon.Lemmas.TensorCat.Gauging.RegularImage
import Canon.Lemmas.TensorCat.Gauging.CrossedStructure
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Gauging.CentralOfBraided

/-!
# The algebra of a de-equivariantization

For a braided functor `ι` from the representations of a finite group to a braided category `D`,
the central functor of `ι` has the braidings as half-braidings, and its functor to `D` is `ι`;
so the facts on the image of the functions on `G` apply to the algebra of the
de-equivariantization.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal

universe v w u

namespace TensorCat.Gauging

variable {k : Type v} [Field k] {G : Type v} [Group G] {D : Type u} [Category.{w} D]
  [MonoidalCategory D] [BraidedCategory D] (ι : Rep.FinDim k G ⥤ D) [ι.Braided]

variable [Finite G]

/-- The half-braiding of the algebra is the braiding. -/
theorem centralFunctorOfBraided_regularBraiding (X : D) :
    (centralFunctorOfBraided ι).regularBraiding X =
      β_ (centralFunctorOfBraided ι).regularAlgebra.X X :=
  Iso.ext rfl

/-- The translation by one is the identity. -/
theorem regularTranslation_one : (centralFunctorOfBraided ι).regularTranslation (1 : G) = 𝟙 _ :=
  (congrArg (((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).mapMon.map ·)
    (Rep.FinDim.regularAlgebraTranslation_one k G)).trans
      (((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).mapMon.map_id _)

/-- The translations multiply as in the group. -/
theorem regularTranslation_comp (g h : G) :
    (centralFunctorOfBraided ι).regularTranslation h ≫
        (centralFunctorOfBraided ι).regularTranslation g =
      (centralFunctorOfBraided ι).regularTranslation (g * h) :=
  (((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).mapMon.map_comp _ _).symm.trans
    (congrArg _ (Rep.FinDim.regularAlgebraTranslation_comp k G h g))

/-- The algebra is commutative. -/
theorem isCommMonObj_ofBraided : IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X :=
  isCommMonObj_regularAlgebra _ (centralFunctorOfBraided_braided ι)

variable [Preadditive D] [Linear k D]

/-- The points of the algebra are the multiples of its unit, each once, when `ι` is a full
tensor functor. -/
theorem bijective_smul_one_ofBraided [ι.Full] (hι : IsTensorFunctor k ι) :
    Function.Bijective fun a : k => a • η[(centralFunctorOfBraided ι).regularAlgebra.X] := by
  have := hι.additive
  have := hι.linear
  have := hι.faithful
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Additive :=
    ⟨fun {_ _ _ _} => ι.map_add⟩
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Linear k :=
    ⟨fun f r => ι.map_smul r f⟩
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Full :=
    ⟨fun f => ι.map_surjective f⟩
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Faithful :=
    ⟨fun h => ι.map_injective h⟩
  exact bijective_smul_one (centralFunctorOfBraided ι)

variable [MonoidalPreadditive D] [MonoidalLinear k D] [IsIdempotentComplete D]

/-- The modules over the algebra have a braided crossed structure, with the translations as action,
the grading by the double braiding and the crossed braiding over the braiding of `D`. -/
theorem exists_isModuleCrossed_ofBraided (hι : IsTensorFunctor k ι) :
    letI := (centralFunctorOfBraided ι).tensorCategory
    ∃ S : BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X),
      IsModuleCrossed (centralFunctorOfBraided ι) S := by
  classical
  let := Fintype.ofFinite G
  have := hι.additive
  have := isCommMonObj_ofBraided ι
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Additive :=
    ⟨fun {_ _ _ _} => ι.map_add⟩
  exact exists_isModuleCrossed (centralFunctorOfBraided_regularBraiding ι)
    (monodromy_regularAlgebra _ (centralFunctorOfBraided_braided ι))
    (imageSplitting _ (centralFunctorOfBraided_braided ι))

end TensorCat.Gauging

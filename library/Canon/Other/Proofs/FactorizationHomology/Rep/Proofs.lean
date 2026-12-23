import Canon.Other.Proofs.AlgebraicGroup.Reductive
import Canon.Other.Proofs.CharacterVariety.CharacterStack
import Canon.Other.Proofs.FactorizationHomology.Rep
import Canon.Other.Proofs.Manifold.Surface.FiniteType
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepUniversal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Factorization homology of punctured surfaces: proof

The character stack theorem for punctured surfaces.
-/

open CategoryTheory

namespace Canon

/-- For a reductive group `G` over a field of characteristic zero and a punctured surface `S`, the
category `Rep G` of algebraic representations is locally presentable, and the factorization
homology of `S` with coefficients in it exists and is equivalent, as a category, to the
quasi-coherent sheaves on the `G`-character stack of `S`.

Route: the identification of sheaves on the stack with modules over an algebra of functions is
`EquivariantModule.equivalenceQCoh`, for the algebra of `Hom(π₁, G)` with `π₁` not assumed free.
Departure from Theorem 5.14 with its gluing patterns and excision: the colimit over the unions of
discs is computed directly as `EquivariantModule.isBicolimit_freeMonodromy`. A cocone is a functor
on `Rep G` with monodromy of the fundamental group (`RepMonodromy`, `coconeIsoMk`), as
the unions of discs around a finite family of points cover a power of the surface; the functors
out of the equivariant modules are these data by monadicity of the forgetful functor
(`FreeAction.exists_iso_lift`). Reductivity and characteristic zero are not used. -/
theorem isRepFactorizationHomology_characterStackQCoh_proved (k : Type) [Field k] [CharZero k]
    (O : Type) [CommRing O] [HopfAlgebra k O] (_hG : IsReductive k O)
    (g p : ℕ) (_hp : 0 < p) (S : Type) [TopologicalSpace S]
    (hS : IsPuncturedClosedSurface g p S) (x : S) :
    IsLocallyPresentable.{0} (AlgebraicRep (affineGroupPoints k O)) ∧
      ∃ D : PresentableLinearCategory.{0, 0, 1} k, IsRepFactorizationHomology k O 2 S D ∧
        Nonempty (D.carrier ≌
          CharacterStackQCoh (affineGroupPoints k O) (FundamentalGroup S x)) :=
  have := hS.isHausdorffLocallyEuclidean
  have := hS.pathConnectedSpace x
  ⟨AlgebraicRep.isLocallyPresentable_of_universal
      (AlgebraicRep.isUniversalPoint_id k O),
    exists_isRepFactorizationHomology_characterStackQCoh k O 2 S x⟩

end Canon

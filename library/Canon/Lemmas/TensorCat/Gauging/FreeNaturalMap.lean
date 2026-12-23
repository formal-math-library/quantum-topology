/-
The map of regular algebras of a functor over the representations of a group.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleMap

/-!
# The algebra map of a functor over the representations

Let `T` and `T'` be central functors from the representations of a finite group `G` to `D` and
`D'`, let `F : D ⥤ D'` be a monoidal functor and `θ` a monoidal isomorphism of the functor under
`T` followed by `F` with the functor under `T'`.  Its component at the functions on `G` is an
isomorphism of the algebras commuting with the translations, `TensorCat.Gauging.AlgebraMap.ofIso`.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] {F : D ⥤ D'} [F.Monoidal]
  {T : CentralFunctor (Rep.FinDim k G) D} {T' : CentralFunctor (Rep.FinDim k G) D'}

/-- The isomorphism of regular algebras given by a monoidal isomorphism of the two functors
from the representations. -/
def AlgebraMap.ofIso
    (θ : (T.toFunctor ⋙ Center.forget D) ⋙ F ≅ T'.toFunctor ⋙ Center.forget D')
    [NatTrans.IsMonoidal θ.hom] : AlgebraMap F T T' where
  φ := (θ.app (Rep.FinDim.regularAlgebraMon k G).X).symm
  one := by
    have h := θ.inv.naturality η[(Rep.FinDim.regularAlgebraMon k G).X]
    have hu := NatTrans.IsMonoidal.unit (τ := θ.inv)
    change (ε (T'.toFunctor ⋙ Center.forget D') ≫ _) ≫ θ.inv.app _ =
      ε F ≫ F.map (ε (T.toFunctor ⋙ Center.forget D) ≫ _)
    rw [Category.assoc, h, reassoc_of% hu, Functor.LaxMonoidal.comp_ε, Category.assoc,
      F.map_comp]
    rfl
  mul := by
    have h := θ.inv.naturality μ[(Rep.FinDim.regularAlgebraMon k G).X]
    have hu := NatTrans.IsMonoidal.tensor (τ := θ.inv)
      (Rep.FinDim.regularAlgebraMon k G).X (Rep.FinDim.regularAlgebraMon k G).X
    change (Functor.LaxMonoidal.μ (T'.toFunctor ⋙ Center.forget D') _ _ ≫ _) ≫ θ.inv.app _ =
      (θ.inv.app _ ⊗ₘ θ.inv.app _) ≫ Functor.LaxMonoidal.μ F _ _ ≫
        F.map (Functor.LaxMonoidal.μ (T.toFunctor ⋙ Center.forget D) _ _ ≫ _)
    rw [Category.assoc, h, reassoc_of% hu, Functor.LaxMonoidal.comp_μ, Category.assoc,
      F.map_comp]
    rfl
  translation g := θ.inv.naturality (Rep.FinDim.regularAlgebraTranslation k G g).hom

end TensorCat.Gauging

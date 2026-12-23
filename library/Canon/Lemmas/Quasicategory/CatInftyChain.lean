import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf
import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion.SymmMonInfinity

/-!
# Chains of functors as simplices of `Cat_∞`

A chain `C₀ ⟶ C₁ ⟶ ⋯ ⟶ Cₙ` of functors of quasi-categories is a simplex of the nerve of the
category of quasi-categories, and so a simplex of its homotopy coherent nerve
`SSet.quasicategoryOfQuasicategories`, with identities for homotopies. Its vertices are the
`Cᵢ`, its faces and degeneracies are the chains read off along the maps of `Δ`, and the functor of
the edge of a chain `C₀ ⟶ C₁` is the functor of the chain.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace quasicategoryOfQuasicategories

/-- The simplex of `Cat_∞` of a chain `C₀ ⟶ C₁ ⟶ ⋯ ⟶ Cₙ` of functors of quasi-categories: the
image of the chain under the map from the nerve of the category of quasi-categories to its
homotopy coherent nerve, all homotopies being identities. -/
noncomputable def chainSimplex {n : ℕ} (x : ComposableArrows QCat.{u} n) :
    quasicategoryOfQuasicategories.{u} _⦋n⦌ :=
  (nerveToSimplicialNerve (ULiftHom.down : ULiftHom.{u + 1} QCat.KanCore.{u} ⥤ _)).app (op ⦋n⦌)
    (x ⋙ (ULiftHom.up : QCat.KanCore.{u} ⥤ ULiftHom.{u + 1} QCat.KanCore.{u}))

/-- The vertices of the simplex of a chain are the quasi-categories of the chain. -/
theorem chainSimplex_obj {n : ℕ} (x : ComposableArrows QCat.{u} n) (i : Fin (n + 1)) :
    (chainSimplex x).obj ⟨⟨i⟩⟩ = x.obj i :=
  rfl

/-- The simplicial operators act on the simplex of a chain by reindexing the chain. -/
theorem map_chainSimplex {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows QCat.{u} n) :
    quasicategoryOfQuasicategories.map θ.op (chainSimplex x) =
      chainSimplex (θ.toOrderHom.monotone.functor ⋙ x) :=
  (NatTrans.naturality_apply (nerveToSimplicialNerve
    (ULiftHom.down : ULiftHom.{u + 1} QCat.KanCore.{u} ⥤ _))
    θ.op (x ⋙ (ULiftHom.up : QCat.KanCore.{u} ⥤ ULiftHom.{u + 1} QCat.KanCore.{u}))).symm

/-- The functor of the edge of a chain `C₀ ⟶ C₁` is the functor of the chain. -/
theorem edgeFunctor_chainSimplex (x : ComposableArrows QCat.{u} 1) :
    edgeFunctor (chainSimplex x) = (x.map' 0 1).hom := by
  unfold edgeFunctor
  have h : (chainSimplex x).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      toUnit _ ≫ eHomEquiv SSet.{u} (C := QCat.KanCore.{u})
        (X := (x.obj 0 : QCat.{u})) (Y := (x.obj 1 : QCat.{u})) (x.map' 0 1) := by
    change nerveChainMap _ _ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = _
    rw [nerveChainMap, dif_pos (by decide)]
    rfl
  rw [h]
  rfl

end quasicategoryOfQuasicategories

end SSet

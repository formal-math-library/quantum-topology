import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.PointedMorita.ClosedCovers
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# The Morita category of factorization algebras with moving hyperplanes

The factorization higher Morita category of Gwilliam and Scheimbauer, Johnson-Freyd and Scheimbauer:
a cell consists of a cover of the axes by closed intervals, which determines a stratification of
`ℝⁿ` by hyperplanes, and of a factorization algebra that is constructible for this stratification.
In the space of cells the hyperplanes can move, appear and disappear.

## Main definitions

* `FactorizationHomology.movingSpaces`: the spaces of cells.
* `FactorizationHomology.IsMovingFactorizationMorita`: the Morita category with these cells.
-/

universe u

open CategoryTheory HigherCat Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- The spaces of cells with moving hyperplanes: at `r` and a multi-index `K` the total space, over
the covers of the axes with index `K`, of the spaces of chains of maps between factorization
algebras on `r` copies of `ℝⁿ` that are constructible for the hyperplanes of the cover
(`FactorizationHomology.isWeakEquivalence_fiberMap_movingSpaces`).  Pointed maps between sets of
copies and collapse maps act by push-forward, and so do the faces
(`FactorizationHomology.homotopyClass_ι_movingSpaces_map`).

The source topologises the set of covers; here a movement of the intervals is a zigzag of maps of
covers.  The space of covers with a given index is contractible
(`FactorizationHomology.ClosedCover.isWeakEquivalence_nerve_fiber`), and for the Morita category the
fibre over a cover without overlaps is the whole space of cells
(`FactorizationHomology.isWeakEquivalence_ι_movingSpaces`).  To be a functor of `K`, the total space
is written as the homotopy colimit over all covers `R` with a map from `K` to the index of `R`.

In the direction of the maps the cells are the chains of maps between pairs of a position of the
hyperplanes and a factorization algebra
(`FactorizationHomology.areWeaklyEquivalent_slice_movingSpaces`).  A map from `(s, A)` to `(t, B)`
is a map to `B` from the push-forward of `A` along the rescaling from `s` to `t`
(`FactorizationHomology.nonempty_edge_equiv`).

See more: johnson-freyd-scheimbauer-oplax-transformations p.79
See more: gwilliam-scheimbauer-duals-adjoints p.21 ; gwilliam-scheimbauer-duals-adjoints p.25 -/
def movingSpaces (𝒯 : Set (Set (Fin n))) (h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m) :=
  Functor.curry.obj ((𝟭 SegalGamma).prod (ClosedCover.toStratification n m) ⋙
    factorizationSpaces π 𝒯 h) ⋙ uliftHomotopyLan.{u} (ClosedCover.toIndex n m)

/-- A functor `B` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is the Morita
category of factorization algebras with moving hyperplanes*, with values in the rows `π`, if its
levels are Kan complexes, weakly equivalent to those of the `(n + 1 + m)`-fold Segal spaces that
underlie the spaces of cells with moving hyperplanes.  Nothing is completed.

It is the same as the Morita category of factorization algebras with fixed hyperplanes, which is
completed (`HigherCat.PointedPresentation.isFactorizationMorita_iff_isMovingFactorizationMorita`),
for `n ≥ 1`, if the rows present a complete symmetric monoidal `(∞, 1 + m)`-category with small
sifted colimits that the tensor product preserves.

See more: gwilliam-scheimbauer-duals-adjoints p.26
See more: johnson-freyd-scheimbauer-oplax-transformations p.79 -/
def IsMovingFactorizationMorita (h : IsSymmetricMonoidal (π.app (op (zeroIndex m))))
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  (∀ k K, SSet.KanComplex ((B.obj k).obj K)) ∧
    ∃ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
      (i : Z ⋙ underlyingSegal (n + 1 + m) ⟶ B),
      CobordismProgram.AreWeaklyEquivalent (Functor.uncurry.obj Z)
          (Functor.uncurry.obj (movingSpaces π {T | IsLowerSet T} h)) ∧
        (∀ k K, SSet.KanComplex ((Z.obj k).obj K)) ∧ ∀ k K, IsWeakEquivalence ((i.app k).app K)

end FactorizationHomology

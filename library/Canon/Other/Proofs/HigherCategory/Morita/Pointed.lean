import Canon.Other.Proofs.HigherCategory.Morita.Monoidal
import Canon.Other.Proofs.HigherCategory.Quasicategory.MonoidalUnit
import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation

/-!
# The pointed higher Morita category

For a symmetric monoidal higher category, the `E_n`-algebras and iterated bimodules in the objects
under the unit make up the pointed higher Morita category: every object and morphism carries a map
from the unit. It is formed as the Morita category of a monoidal quasicategory is, row by row.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

/-- Append `m` indices `[0]`. -/
def padZeros (k m : ℕ) : MultiSimplex k ⥤ MultiSimplex (k + m) :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (zero m)) ⋙ joinIndex k m

end MultiSimplex

namespace GammaSpace

/-- The underlying symmetric monoidal `(∞, k)`-category of a `(k + m)`-one: the values where the
last `m` indices are `[0]`.


-/
def truncateTo {k m : ℕ} (A : GammaSpace.{u} (k + m)) : GammaSpace.{u} k :=
  (𝟭 SegalGamma).prod (MultiSimplex.padZeros k m).op ⋙ A

end GammaSpace

/-- Sections that are algebras stay so after pushing forward along a map of diagrams. -/
def EnAlgebra.map {n : ℕ} {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (A : EnAlgebra F) (φ : F ⟶ F') :
    EnAlgebra F' :=
  ⟨A.1.push φ, fun e hc he ↦ SSet.isEquivalenceEdge_mk'_app (A.2 e hc he) (φ.app _)⟩

namespace SymmetricMonoidalHigherCategory

variable {m : ℕ}

/-- The index `(⟨γ⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩, l)` of the entry `k` in the grid at `(⟨γ⟩, l)`. -/
noncomputable def gridIndex (n m : ℕ) :
    (SegalGamma × (MultiSimplex m)ᵒᵖ) × (MultiSimplex n)ᵒᵖ ⥤ SegalGamma × (MultiSimplex m)ᵒᵖ :=
  Functor.prod'
    (((CategoryTheory.Prod.fst SegalGamma (MultiSimplex m)ᵒᵖ).prod (SegalGamma.ofSimplices n)) ⋙
      SegalGamma.smash)
    (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _)

/-- The diagrams `[k] ↦ C(⟨γ⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩, l)` on `(Δ^op)^n`: the underlying `E_n`-monoidal
quasicategories of all the rows of `C` and of their powers, obtained by restricting the symmetric
monoidal structure along the grids.


-/
noncomputable def gridDiagram (C : SymmetricMonoidalHigherCategory.{u} m) (n : ℕ) :
    SegalGamma × (MultiSimplex m)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  Functor.curry.obj (gridIndex n m ⋙ C.diagram)

variable (C : SymmetricMonoidalHigherCategory.{u} m)
  (e : C.MonoidalUnit) (n : ℕ)

/-- The diagram of objects under the units, restricted along the grids as in `gridDiagram`: the
`E_n`-monoidal quasicategories `C_{1/}` of all the rows. -/
noncomputable def pointedGrid :
    SegalGamma × (MultiSimplex m)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  Functor.curry.obj (gridIndex n m ⋙ SSet.pointedDiagram C.diagram (C.unitPointing e))

/-- The map of grids forgetting the pointings. -/
noncomputable def pointedGridForget : C.pointedGrid e n ⟶ C.gridDiagram n :=
  Functor.curry.map (Functor.whiskerLeft (gridIndex n m)
    (SSet.pointedDiagram.forget C.diagram (C.unitPointing e)))

/-- The `((n + 1) + m)`-uple spaces of pointed composite algebras over finite pointed sets: the
first `n + 1` indices are those of composite algebras, the last `m` those of the rows of `C`.


-/
noncomputable def pointedMoritaGamma : GammaSpace.{u} ((n + 1) + m) :=
  Functor.prod'
      (Functor.prod' (CategoryTheory.Prod.fst _ _)
        (CategoryTheory.Prod.snd _ _ ⋙ (MultiSimplex.innerProj (n + 1) m).op))
      (CategoryTheory.Prod.snd _ _ ⋙ (MultiSimplex.outerProj (n + 1) m).op) ⋙
    moritaSpace (C.pointedGrid e n)

end SymmetricMonoidalHigherCategory

/-- A model of the pointed higher Morita category of `E_n`-algebras in a symmetric monoidal
`(∞, m + 1)`-category: an injectively fibrant diagram over finite pointed sets of complete
`((n + 1) + m)`-fold Segal spaces, equivalent to the completion of the underlying fold Segal spaces
of the pointed composite algebras.


-/
structure PointedMoritaCategory {m : ℕ} (C : SymmetricMonoidalHigherCategory.{u} m)
    (e : C.MonoidalUnit) (n : ℕ) where
  /-- A fibrant model of the pointed composite algebras. -/
  uple : GammaSpace.{u} ((n + 1) + m)
  /-- The underlying fold Segal spaces. -/
  fold : GammaSpace.{u} ((n + 1) + m)
  /-- Their completion. -/
  completion : GammaSpace.{u} ((n + 1) + m)
  /-- The higher category. -/
  category : GammaSpace.{u} ((n + 1) + m)
  /-- The map to the fibrant model. -/
  toUple : C.pointedMoritaGamma e n ⟶ uple
  /-- The map from the underlying fold Segal spaces. -/
  fromFold : fold ⟶ uple
  /-- The completion map. -/
  toCompletion : fold ⟶ completion
  /-- The map to the fibrant model of the completion. -/
  toCategory : completion ⟶ category
  toUple_equivalence : IsLevelwiseWeakEquivalence toUple
  fromFold_universal : ∀ k, MultiSimplicialSpace.IsUnderlyingNFold
    (Functor.whiskerLeft (CategoryTheory.Prod.sectR (SegalGamma.mk k) _) fromFold)
  toCompletion_universal : GammaSpace.IsCompletion toCompletion
  toCategory_equivalence : IsLevelwiseWeakEquivalence toCategory
  category_fibrant : IsInjectivelyFibrant category

namespace PointedMoritaCategory

variable {m n : ℕ} {C : SymmetricMonoidalHigherCategory.{u} m}
  {e : C.MonoidalUnit}
  (M : PointedMoritaCategory C e n)

/-- The underlying `(∞, n)`-category, over finite pointed sets: algebras and iterated bimodules,
with only the invertible morphisms above degree `n`.

-/
def underlyingNCategory : GammaSpace.{u} n :=
  M.category.truncateTo.truncate

/-- The index of the objects of the underlying `(∞, n)`-category. -/
abbrev objectIndex (n m : ℕ) : MultiSimplex ((n + 1) + m) :=
  (MultiSimplex.padZeros (n + 1) m).obj ((MultiSimplex.snocZero n).obj (MultiSimplex.zero n))

/-- An object is the algebra `A` of `C` when it is equivalent to the image in the completion of an
object of the space of pointed composite algebras whose algebra, forgetting the pointing, is `A`.


-/
def IsObjectOf (a : M.underlyingNCategory.Object)
    (A : EnAlgebra ((C.gridDiagram n).obj (SegalGamma.mk 1, op (MultiSimplex.zero m)))) : Prop :=
  ∃ x : ((C.pointedMoritaGamma e n).level 1).Object,
    EnAlgebra.map (EnAlgebra.ofObject (F := C.pointedGrid e n) x)
        ((C.pointedGridForget e n).app (SegalGamma.mk 1, op (MultiSimplex.zero m))) = A ∧
      ∃ y : (M.fold.obj (SegalGamma.mk 1, op (objectIndex n m))) _⦋0⦌,
        SSet.π₀.mk ((M.fromFold.app (SegalGamma.mk 1, op (objectIndex n m))).app (op ⦋0⦌) y) =
            SSet.π₀.mk ((M.toUple.app (SegalGamma.mk 1, op (objectIndex n m))).app (op ⦋0⦌)
              (MultiSimplicialSpace.degenerate x (objectIndex n m))) ∧
          SSet.π₀.mk (((M.toCompletion ≫ M.toCategory).app
              (SegalGamma.mk 1, op (objectIndex n m))).app (op ⦋0⦌) y) =
            SSet.π₀.mk (X := M.category.obj (SegalGamma.mk 1, op (objectIndex n m))) a

end PointedMoritaCategory

end Canon

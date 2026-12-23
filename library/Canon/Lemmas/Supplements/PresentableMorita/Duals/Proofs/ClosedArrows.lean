import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsBindingPaths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Cells
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong

/-!
# Sets of 1-morphisms of Morita categories that contain the data of duals

In the Morita category of the algebras with two multiplications in a symmetric monoidal
quasicategory every object has a dual and every 1-morphism has adjoints. These are made from a few
1-morphisms: an algebra as a module over itself and its reverse, folded to the left or to the
right, the given morphisms, the same read backwards, and identities, by tensor products and
composition. So a set of 1-morphisms that is closed under these operations contains the duals, the
adjoints, and, for objects, the evaluations and coevaluations.

## Main definitions

* `Supplements.IsClosedUnderDuals`: the closure conditions.
* `Supplements.cellsWithin`: the morphisms of all dimensions between such 1-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (bindingShape bindingMap)
open Canon.FoldGrid (fstCollapse bindingShape_len_le_one)
open Canon.Planar (Curve curveVertex)

noncomputable section

namespace Supplements

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})

/-- The tuples of `p` cells of the Morita category, chains of `a` cells in the first direction and
of `b` cells in the second. -/
abbrev moritaLevel (p a b : ℕ) : SSet.{u} :=
  (S.moritaGamma 2).obj (Canon.SegalGamma.mk p, op (bindingShape a b))

variable {S} in
/-- The edge of a chain of two 1-morphisms opposite to a vertex. -/
abbrev moritaFace (i : Fin 3) (t : moritaLevel S 1 2 0 _⦋0⦌) : moritaLevel S 1 1 0 _⦋0⦌ :=
  S.restrictPoint (bindingMap (SimplexCategory.δ i) (𝟙 ⦋0⦌)) t

variable {S} in
/-- The identity of an object. -/
abbrev moritaId (x : moritaLevel S 1 0 0 _⦋0⦌) : moritaLevel S 1 1 0 _⦋0⦌ :=
  S.restrictPoint fstCollapse x

variable {S} in
/-- The ends of a 1-morphism. -/
abbrev moritaEnd (i : Fin 2) (x : moritaLevel S 1 1 0 _⦋0⦌) : moritaLevel S 1 0 0 _⦋0⦌ :=
  S.restrictPoint (bindingMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌)) x

/-- The set `P` of path components of 1-morphisms is closed under composition, under tensor
products of any number of factors, and under reading backwards in either direction; it contains the
identities of the ends of its members, and with the identity of an algebra also the algebra as a
module over itself and its reverse, folded to the left or to the right. -/
structure IsClosedUnderDuals (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
    (P : Set (SSet.π₀ (moritaLevel S 1 1 0))) : Prop where
  comp (t : moritaLevel S 1 2 0 _⦋0⦌) : SSet.π₀.mk (moritaFace 2 t) ∈ P →
    SSet.π₀.mk (moritaFace 0 t) ∈ P → SSet.π₀.mk (moritaFace 1 t) ∈ P
  tensor (p : ℕ) (w : moritaLevel S p 1 0 _⦋0⦌) :
    (∀ β, SSet.π₀.mk (((S.moritaGamma 2).map
      (Prod.mkHom (toCanonGamma.map (SegalGamma.segalMorphism p β)) (𝟙 _))).app _ w) ∈ P) →
    SSet.π₀.mk (((S.moritaGamma 2).map
      (Prod.mkHom (toCanonGamma.map (SegalGamma.foldMorphism p)) (𝟙 _))).app _ w) ∈ P
  ends (x : moritaLevel S 1 1 0 _⦋0⦌) (i : Fin 2) : SSet.π₀.mk x ∈ P →
    SSet.π₀.mk (moritaId (moritaEnd i x)) ∈ P
  reverse (σ : Fin 3 → Bool) (hσ : σ (Fin.last 2) = false) (x : moritaLevel S 1 1 0 _⦋0⦌) :
    SSet.π₀.mk x ∈ P → SSet.π₀.mk ((S.revLevel σ hσ _ _).app _ x) ∈ P
  cap (x : moritaLevel S 1 0 0 _⦋0⦌) : SSet.π₀.mk (moritaId x) ∈ P →
    SSet.π₀.mk (curveVertex (Curve.cap (𝟙 _)) (Curve.isValid_cap _) fstCollapse 0 (𝟙 ⦋1⦌) hgood
      (bindingShape_len_le_one le_rfl zero_le_one) x : moritaLevel S 1 1 0 _⦋0⦌) ∈ P
  cup (x : moritaLevel S 1 0 0 _⦋0⦌) : SSet.π₀.mk (moritaId x) ∈ P →
    SSet.π₀.mk (curveVertex (Curve.cup (𝟙 _)) (Curve.isValid_cup _) fstCollapse 0 (𝟙 ⦋1⦌) hgood
      (bindingShape_len_le_one le_rfl zero_le_one) x : moritaLevel S 1 1 0 _⦋0⦌) ∈ P

/-- The bar construction of the underlying n-fold Segal spaces, in that of all cubes. -/
abbrev deloopingι {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    deloopingSpace (A ⋙ underlyingSegal n) ⟶ deloopingSpace A :=
  (deloopingSpaceFunctor n).map
    (Functor.whiskerLeft A (underlyingSegalCounit n) ≫ (Functor.rightUnitor _).hom)

/-- The cell of the value at `⟨1⟩` that an operator cuts out of a `k`-morphism of the bar
construction. -/
def deloopingCell {n k : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {κ : Fin n → SimplexCategory}
    (θ : (consFunctor n).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor k (n + 1)).obj (⦋1⦌, ⦋0⦌)) :
    (((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌ ⟶ (A.obj (1 : ℕ)).obj (op κ) :=
  (deloopingSpace A).map θ.op

/-- The `k`-morphisms of the delooping of a symmetric monoidal n-fold category all of whose cells of
shape `κ` lie in `P`. -/
def cellsWithin {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {κ : Fin n → SimplexCategory}
    (P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))) (k : ℕ) :
    Set (SSet.π₀ ((((deloopingSpace (A ⋙ underlyingSegal n)).cells k) _⦋1⦌) _⦋0⦌)) :=
  {c | ∀ θ : (consFunctor n).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor k (n + 1)).obj (⦋1⦌, ⦋0⦌),
    SSet.mapπ₀ (deloopingCell A θ) (StandardForms.AnySize.mapCells (deloopingι A) k c) ∈ P}

end Supplements

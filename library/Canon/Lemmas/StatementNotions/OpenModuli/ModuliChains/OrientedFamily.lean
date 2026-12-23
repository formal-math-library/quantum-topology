/-
Classes of oriented families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FlagSystem
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Dictionary
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Powers
import Canon.StatementNotions.OpenModuli.DetSystem

/-!
# Classes of oriented families of surfaces

## Main definitions

* `StatementNotions.OpenModuli.surfaceSystem`: the system of oriented families of surfaces.
* `StatementNotions.OpenModuli.OrientedFamily.cls`: the class of a family.
-/

open CategoryTheory Simplicial ChainFactorization Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

/-- The system of oriented families of surfaces. -/
def surfaceSystem (L : Type u) : GluingSystem SimplexCategory L :=
  orientedSystem (SurfaceFamily.detOrientationTheory L)

/-- The category of classes of oriented families of surfaces. -/
def surfaceCategory (L : Type u) : OrientedCategory L := (surfaceSystem L).category

variable {L : Type u}

/-- A family of surfaces over a simplex, with an orientation of its determinant line. -/
abbrev OrientedFamily (α β : OpenBoundary L) (n : ℕ) : Type _ :=
  (X : OpenClosedFamily α.1 β.1 n) × X.toOpen.DetOrientation

variable {α α' β β' γ : OpenBoundary L} {m n : ℕ}

namespace OrientedFamily

/-- The class of an oriented family. -/
def cls (x : OrientedFamily α β n) : ((surfaceCategory L).hom α β).simplices _⦋n⦌ :=
  (surfaceSystem L).cls (n := n) ⟨x.1.toOpen, x.2⟩

theorem cls_eq_cls {x y : OrientedFamily α β n} : x.cls = y.cls ↔
    ∃ φ, SurfaceFamily.IsIso x.1.toOpen y.1.toOpen φ ∧ SurfaceFamily.IsCarried φ x.2 y.2 :=
  (surfaceSystem L).cls_eq_cls (n := n)

theorem cls_surjective : Surjective (cls (α := α) (β := β) (n := n)) := fun σ =>
  let ⟨x, h⟩ := (surfaceSystem L).cls_surjective (n := n) σ
  ⟨⟨x.1.toOpenClosed, x.2⟩, h⟩

theorem map_cls (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).simplices.map θ.op x.cls =
      cls ⟨x.1.comap θ.toOrderHom, x.2.comap θ.toOrderHom⟩ :=
  (surfaceSystem L).map_cls θ ⟨x.1.toOpen, x.2⟩

theorem δ_cls (i : Fin (n + 2)) (x : OrientedFamily α β (n + 1)) :
    ((surfaceCategory L).hom α β).simplices.δ i x.cls =
      cls ⟨x.1.comap i.succAbove, x.2.comap i.succAbove⟩ :=
  map_cls (SimplexCategory.δ i) x

theorem σ_cls (i : Fin (n + 1)) (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).simplices.σ i x.cls =
      cls ⟨x.1.comap i.predAbove, x.2.comap i.predAbove⟩ :=
  map_cls (SimplexCategory.σ i) x

theorem reverse_cls (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).reverse x.cls = cls ⟨x.1, -x.2⟩ :=
  (surfaceSystem L).reverse_cls ⟨x.1.toOpen, x.2⟩

theorem degree_cls (x : OrientedFamily α β n) :
    ((surfaceCategory L).hom α β).degree x.cls = x.1.degree :=
  ((surfaceSystem L).degree_cls ⟨x.1.toOpen, x.2⟩).trans x.1.eulerChar_eq

theorem comp_cls {x : OrientedFamily α β n} {y : OrientedFamily β γ n}
    {z : OrientedFamily α γ n} {i j} (h : x.1.IsComposite y.1 z.1 i j)
    (h' : SurfaceFamily.IsGlued i j x.2 y.2 z.2) :
    ((surfaceCategory L).comp α β γ).toFun n y.cls x.cls = z.cls :=
  (surfaceSystem L).comp_cls ⟨i, j, OpenClosedFamily.isComposite_toOpen_iff.2 h, h'⟩

theorem union_cls {x : OrientedFamily α α' n} {y : OrientedFamily β β' n}
    {z : OrientedFamily (α.union β) (α'.union β') n} {i j}
    (h : OpenClosedFamily.IsUnion x.1 y.1 z.1 i j) (h' : SurfaceFamily.IsGlued j i y.2 x.2 z.2) :
    ((surfaceCategory L).union α α' β β').toFun n x.cls y.cls = z.cls :=
  (surfaceSystem L).union_cls ⟨i, j, OpenClosedFamily.isUnion_toOpen_iff.2 h, h'⟩

end OrientedFamily

end StatementNotions.OpenModuli

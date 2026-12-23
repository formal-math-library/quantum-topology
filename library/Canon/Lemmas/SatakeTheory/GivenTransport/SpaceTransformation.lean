import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# Transformations of sections along a space

## Main definitions

* `SatakeTheory.PositionValue`: sections over a tuple with the value at a position given by sections
  along a space.
* `SatakeTheory.IsUniversalTransformation`: a transformation from a tuple of sections along a space to
  the pullback of sections along another space, universal at every object.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral
open LanglandsTheory.Sections (positionPoints)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The value of the family `a` of sections over a tuple at the position `r`, as a family of
sections along a space. -/
structure PositionValue {σ₀ : ComposableArrows O 0}
    (a : L ⟶ (vertexSections ω β p σ₀ : SSet.{w})) (r : Fin (π.obj (σ₀.obj 0)).card) where
  /-- The space. -/
  space : SSet.{w}
  /-- Its map to the base. -/
  base : space ⟶ B
  /-- The map from the points at the position. -/
  map : positionPoints ω σ₀ r ⟶ space
  map_base : map ≫ base = pullback.snd _ _ ≫ β
  /-- The sections. -/
  sections : L ⟶ (underlying (coCartesianSectionsProj p (base ▷ NFin.{w})) : SSet.{w})
  valueAt_eq : a ≫ valueAt ω β p σ₀ r = sections ≫ positionSections p map map_base

variable {K Y : SSet.{w}} {k : K ⟶ B} {y : Y ⟶ B}

/-- The transformation `u` of sections along `K` leads from the tuple `x` of the families `V i`,
with projections `pr`, to the pullback of the family `N` along `g`, and is universal at every
object. -/
structure IsUniversalTransformation {r : ℕ} (V : Fin r → (L ⟶ sectionsOn p k))
    (N : L ⟶ sectionsOn p y) (g : K ⟶ Y) (hg : g ≫ y = k) (x : L ⟶ sectionsOn p k)
    (pr : Fin r → (L ⊗ Δ[1] ⟶ sectionsOn p k)) (u : L ⊗ Δ[1] ⟶ sectionsOn p k) : Prop where
  ι₀_proj : ∀ i, ι₀ ≫ pr i = x
  ι₁_proj : ∀ i, ι₁ ≫ pr i = V i
  isCoCartesian : ∀ i,
    IsCoCartesianTransformation (coCartesianSectionsProj p _) (NFin.rho r i).edge (pr i)
  ι₀_eq : ι₀ ≫ u = x
  ι₁_eq : ι₁ ≫ u = N ≫ sectionsPullback p g hg
  over : u ≫ coCartesianSectionsProj p _ = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.fold r).edge
  universal : ∀ l : L _⦋0⦌, IsUniversalOver (sectionsIndex p k) (sectionsIndex p y)
    (sectionsFunctor p g hg) (FinPtd.fold r) (𝟙 _) (x := HomotopyCategory.mk (x.app _ l))
    (y := HomotopyCategory.mk (N.app _ l))
    (HomotopyCategory.homMk (MapEdge.component u ι₀_eq ι₁_eq l).toTruncated)

end SatakeTheory

end

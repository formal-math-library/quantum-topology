/-
Spheres of boxes and the data which compare two modular functors on them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairComponent

/-!
# Spheres of boxes

A comparison of two modular functors in genus zero starts from the spheres all of whose points,
but perhaps one, carry one label, the box.

## Main definitions

* `FarTopology.ConformalBlocks.IsSphere`: a connected surface of genus zero.
* `FarTopology.ConformalBlocks.CommutesWithFixing`: maps commuting with the morphisms fixing a
  point.
* `FarTopology.ConformalBlocks.BoxData`: what is asked of the spheres of boxes.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type}

/-- A surface of genus zero with one component. -/
def IsSphere (S : MarkedSurface) : Prop :=
  ConnectedSpace S.surface.carrier ∧ HasRankLE 0 S

variable [LabelSet Λ] [Finite Λ]

variable (V W : BordismB.ModularFunctor Λ)

/-- All points carry the label `β`. -/
def IsAllBox (β : Λ) (X : Labeled Λ) : Prop :=
  IsSphere X.toMarkedSurface ∧ ∀ x, X.label x = β

/-- `T` commutes with the morphisms of the surface `C` which fix `p` and preserve `l`, `l'`. -/
def CommutesWithFixing (C : MarkedSurface) (p : C.points) (l l' : C.points → Λ)
    (T : V.obj (Labeled.mk C l) →ₗ[ℂ] W.obj (Labeled.mk C l')) : Prop :=
  ∀ (φ : Morphism.MarkedDiffeo C C), φ.1 p = p →
    ∀ (f : Labeled.mk C l ⟶ Labeled.mk C l) (f' : Labeled.mk C l' ⟶ Labeled.mk C l'),
      f.toMorphism = ⟨Quot.mk _ φ, 0⟩ → f'.toMorphism = ⟨Quot.mk _ φ, 0⟩ →
      ∀ x, T (V.map f x) = W.map f' (T x)

/-- All points but `p` carry the label `β`. -/
def IsBoxy (β : Λ) (X : Labeled Λ) (p : X.toMarkedSurface.points) : Prop :=
  IsSphere X.toMarkedSurface ∧ ∀ x, x ≠ p → X.label x = β

/-- Genus-zero data of two functors for a label `β` (the box): comparisons of the spheres all of
whose points carry `β`; for every sphere with `β` at all points but one, intertwiners unique up to a factor
and none between two labels of that point; for every label such a sphere with a bijective
intertwiner and non-zero space; the number of boxes fixed by the label modulo that of the unit. -/
structure BoxData (β : Λ) where
  /-- The comparison of the spheres of boxes. -/
  base (X : Labeled Λ) : V.obj X →ₗ[ℂ] W.obj X
  /-- It is bijective. -/
  base_bijective : ∀ X, IsAllBox β X → Function.Bijective (base X)
  /-- It is natural. -/
  base_natural : ∀ (X Y : Labeled Λ) (f : X ⟶ Y), IsAllBox β X → IsAllBox β Y →
    ∀ x, base Y (V.map f x) = W.map f (base X x)
  /-- Intertwiners are proportional. -/
  schur : ∀ (X : Labeled Λ) (p : X.toMarkedSurface.points), IsBoxy β X p →
    ∀ T S : V.obj X →ₗ[ℂ] W.obj X,
      CommutesWithFixing V W _ p X.label X.label T → CommutesWithFixing V W _ p X.label X.label S →
      Function.Bijective S → ∃ k : ℂ, T = k • S
  /-- None between two labels. -/
  schur_ne : ∀ (X : Labeled Λ) (p : X.toMarkedSurface.points), IsBoxy β X p → ∀ ν ν', ν ≠ ν' →
    ∀ T : V.obj (relabel X p ν) →ₗ[ℂ] W.obj (relabel X p ν'),
      CommutesWithFixing V W _ p _ _ T → T = 0
  /-- The sphere of boxes of each label. -/
  cluster : Λ → Labeled Λ
  /-- Its special point. -/
  point : ∀ μ, (cluster μ).toMarkedSurface.points
  /-- The other points carry the box. -/
  isBoxy : ∀ μ, IsBoxy β (cluster μ) (point μ)
  /-- The special point carries the label. -/
  label_point : ∀ μ, (cluster μ).label (point μ) = μ
  /-- An intertwiner of each cluster. -/
  clusterMap : ∀ μ, V.obj (cluster μ) →ₗ[ℂ] W.obj (cluster μ)
  /-- It is bijective. -/
  bijective : ∀ μ, Function.Bijective (clusterMap μ)
  /-- It intertwines. -/
  commutes : ∀ μ, CommutesWithFixing V W _ (point μ) (cluster μ).label (cluster μ).label
    (clusterMap μ)
  /-- The space of a cluster is not zero. -/
  nontrivial : ∀ μ, Nontrivial (V.obj (cluster μ))
  /-- The cluster of the unit has a box. -/
  two_le_card : 2 ≤ (cluster LabelSet.one).toMarkedSurface.points.card
  /-- The label fixes the number of boxes modulo that of the unit. -/
  congr_card : ∀ (A : Labeled Λ) (a : A.toMarkedSurface.points), IsBoxy β A a →
    Nontrivial (V.obj A) →
    A.toMarkedSurface.points.card ≡ (cluster (A.label a)).toMarkedSurface.points.card
      [MOD (cluster LabelSet.one).toMarkedSurface.points.card - 1]

end FarTopology.ConformalBlocks

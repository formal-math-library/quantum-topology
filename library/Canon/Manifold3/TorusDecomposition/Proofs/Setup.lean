import Canon.Manifold3.TorusDecomposition
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Vocabulary for the uniqueness of torus decompositions

The predicates shared by the files that prove that decompositions with the fewest tori are
isotopic.  They are scaffolding of that proof and not notions of the library.

* `NormalSurfaces.TorusUniqueness.IsToralPiece`: what a piece of a cut manifold is.
* `NormalSurfaces.TorusUniqueness.IsInnerTorus`, `IsParallelPair`, `IsGeomAtoroidal`: bicollared
  incompressible tori in a piece and products between them.
* `NormalSurfaces.TorusUniqueness.IsEssentialAnnulus`: an annulus that is not parallel to the
  boundary.
* `NormalSurfaces.TorusUniqueness.HasSlope`: a loop of the boundary is, up to homotopy in the
  boundary, a fibre of a fibration.
* `NormalSurfaces.TorusUniqueness.IsFibreLike`: a loop and a fibre have non-trivial powers that are
  freely homotopic.
* `NormalSurfaces.TorusUniqueness.cutSet`: the open band of a collar taken away.
* `NormalSurfaces.TorusUniqueness.IsMovedTo`: carried by a smooth isotopy supported in the interior.
* `NormalSurfaces.TorusUniqueness.IsVertical`, `IsReduced`: a set crossing a collar along its
  lines, and the segments of it between tori all being essential annuli.
-/

open Set
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {X : Type*} [TopologicalSpace X]

/-- A compact, connected, irreducible, orientable 3-manifold whose boundary is not empty and
consists of tori that are injective on fundamental groups. -/
structure IsToralPiece (X : Type*) [TopologicalSpace X] : Prop where
  compactSpace : CompactSpace X
  connectedSpace : ConnectedSpace X
  isOrientableManifold : Canon.IsOrientableManifold 3 X
  isIrreducible : Canon.IsIrreducible X
  boundary_nonempty : (Canon.manifoldBoundary 3 X).Nonempty
  nonempty_torus : ∀ x ∈ Canon.manifoldBoundary 3 X,
    Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle)
  isPi1Injective : Canon.IsPi1Injective (Canon.manifoldBoundary 3 X)

/-- The set `F` is a torus with a product neighbourhood off the boundary, injective on fundamental
groups. -/
def IsInnerTorus (F : Set X) : Prop :=
  (∃ c : (Circle × Circle) × ℝ → X, Topology.IsOpenEmbedding c ∧
    range c ⊆ Canon.manifoldInterior 3 X ∧ range (fun p => c (p, 0)) = F) ∧
  Canon.IsPi1Injective F

/-- The embedded product `W` of a torus with the interval has `F` and `G` as its two ends. -/
def IsParallelBy (F G W : Set X) : Prop :=
  ∃ Φ : (Circle × Circle) × I → X, Topology.IsEmbedding Φ ∧ range Φ = W ∧
    range (fun p => Φ (p, 0)) = F ∧ range (fun p => Φ (p, 1)) = G

/-- Every inner torus is parallel to a component of the boundary. -/
def IsGeomAtoroidal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsInnerTorus F → ∃ x ∈ Canon.manifoldBoundary 3 X, ∃ W,
    IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) x) W

/-- The group of some boundary component has finite index in the group of the space. -/
def IsVirtuallyBoundary (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ x : Canon.manifoldBoundary 3 X, ((FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) x).range).FiniteIndex

/-- The map `a` is an annulus with a product neighbourhood, meeting the boundary in its two rims
only, with a core injective on fundamental groups, and with a spanning arc that is not homotopic
with fixed ends to a path of the boundary. -/
structure IsEssentialAnnulus (a : C(Circle × I, X)) : Prop where
  exists_collar : ∃ c : (Circle × I) × ℝ → X, Topology.IsOpenEmbedding c ∧ ∀ p, c (p, 0) = a p
  mem_boundary_iff : ∀ p, a p ∈ Canon.manifoldBoundary 3 X ↔ p.2 = 0 ∨ p.2 = 1
  core_injective : ∀ z, Function.Injective
    (FundamentalGroup.map (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z)
  not_homotopic_boundary : ∀ η : Path (a (1, 0)) (a (1, 1)),
    (∀ t, η t ∈ Canon.manifoldBoundary 3 X) →
      ¬ η.Homotopic
        { toFun := fun t => a (1, t)
          continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
          source' := rfl
          target' := rfl }

/-- The loop `γ` of the boundary is freely homotopic there to a parametrised fibre of `S`. -/
def HasSlope (S : Manifold3.SeifertFibration X) (γ : Circle → X) : Prop :=
  ∃ f g : C(Circle, Canon.manifoldBoundary 3 X), (∀ z, (f z : X) = γ z) ∧ f.Homotopic g ∧
    Function.Injective g ∧ range (fun z => (g z : X)) ∈ S.fibres.classes

/-- The map `z ↦ z ^ n` of the circle to itself. -/
noncomputable def circlePower (n : ℤ) : C(Circle, Circle) :=
  ⟨fun z => z ^ n, continuous_zpow n⟩

/-- The power `z ↦ z⁻¹` is injective. -/
theorem injective_circlePower_neg_one : Function.Injective (circlePower (-1)) := fun z w h =>
  inv_injective (by simpa [circlePower] using h)

/-- A power of the loop `γ` is freely homotopic to a power of a fibre of `S` in the boundary, both
powers other than zero. -/
def IsFibreLike (S : Manifold3.SeifertFibration X) (γ : C(Circle, X)) : Prop :=
  ∃ (g : C(Circle, X)) (m n : ℤ), m ≠ 0 ∧ n ≠ 0 ∧ Function.Injective g ∧
    range g ∈ S.fibres.classes ∧ range g ⊆ Canon.manifoldBoundary 3 X ∧
      (γ.comp (circlePower m)).Homotopic (g.comp (circlePower n))

/-- The open band of a collar taken away. -/
abbrev cutSet {S : Set X} (c : S × ℝ → X) : Set X := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A smooth family of diffeomorphisms from the identity, fixed off a compact set of the interior
contained in `U`, carries `A` onto `B`. -/
def IsMovedTo (U A B : Set M) : Prop :=
  ∃ (K : Set M) (ψ : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M), IsCompact K ∧ K ⊆ U ∧
    K ⊆ (𝓡∂ 3).interior M ∧ (∀ t, EqOn (ψ t) id Kᶜ) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl (𝓡∂ 3) M ∞ ∧ ψ 1 '' A = B

/-- The set `A` meets the collar `c` of `B` in lines: it is a union of lines of the collar. -/
def IsVertical {B : Set X} (c : B × ℝ → X) (A : Set X) : Prop :=
  ∀ (x : B) (t : ℝ), c (x, t) ∈ A ↔ (x : X) ∈ A

/-- Every component of the part of `A` in `Y` that meets the frontier of `Y`, and no boundary
point of the space, is an essential annulus of its component of `Y`. -/
def IsReduced (A Y : Set X) : Prop :=
  ∀ x ∈ A ∩ Y, (connectedComponentIn (A ∩ Y) x ∩ frontier Y).Nonempty →
    Disjoint (connectedComponentIn (A ∩ Y) x) (Canon.manifoldBoundary 3 X) →
      ∃ a : C(Circle × I, ↥(connectedComponentIn Y x)), IsEssentialAnnulus a ∧
        range (fun p => (a p : X)) = connectedComponentIn (A ∩ Y) x

end NormalSurfaces.TorusUniqueness

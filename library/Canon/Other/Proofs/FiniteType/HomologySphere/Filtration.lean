import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Finite type invariants of integral homology spheres

The module spanned by integral homology spheres carries three filtrations: by algebraically split
unit-framed links, by unit-framed boundary links and by Y-graphs. An invariant of
degree `d` for one of them vanishes on its step `d + 1`.
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- The set of homeomorphism classes of oriented integral homology spheres: two are identified
when an orientation-preserving homeomorphism exists between them.
-/
def HomologySphereClass : Type 1 :=
  Quot fun M N : OrientedHomologySphere => AreOrientedHomeomorphic M.orientation N.orientation

/-- The class of an oriented integral homology sphere. -/
def OrientedHomologySphere.toClass (M : OrientedHomologySphere) : HomologySphereClass :=
  Quot.mk _ M

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*}

/-- An algebraically split framed link: each component is null-homologous in the complement of
each other one, so that all linking numbers of pairs vanish.

-/
def IsAlgebraicallySplit (τ : ι → Circle × ℂ → M) : Prop :=
  ∀ i j, i ≠ j → ∃ γ : C(Circle, ↥(coreCircle (τ j))ᶜ),
    (∀ z, (γ z : M) = τ i (z, 0)) ∧ IsNullHomologousCurve γ

/-- A boundary link: its components bound disjoint surfaces, each a smoothly embedded compact
connected oriented surface whose boundary is the component.

-/
def IsBoundaryLink (τ : ι → Circle × ℂ → M) : Prop :=
  ∃ S : ι → Set M, Pairwise (fun i j => Disjoint (S i) (S j)) ∧ ∀ i,
    ∃ (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) F)
      (_ : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ConnectedSpace F) (_ : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) (f : F → M),
      IsEmbedding f ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ f ∧
        (∀ x, Function.Injective (differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) f x)) ∧
        Set.range f = S i ∧
        f '' ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F = coreCircle (τ i)

/-- The alternating sum of a family of homology spheres indexed by the subsets of `Fin d`, with
sign the parity of the subset. -/
def surgeryAlternatingSum (R : Type) [CommRing R] {d : ℕ}
    (N : Finset (Fin d) → OrientedHomologySphere) : HomologySphereClass →₀ R :=
  ∑ S : Finset (Fin d), Finsupp.single (N S).toClass ((-1 : R) ^ S.card)

/-- A link as the filtration by algebraically split links takes it: a framed link, algebraically
split and with every framing `+1` or `-1`. -/
def IsUnitFramedSplitLink (o : ManifoldOrientation (𝓡 3) M) (τ : ι → Circle × ℂ → M) : Prop :=
  IsFramedLinkTubes o τ ∧ IsUnitFramed o τ ∧ IsAlgebraicallySplit τ

/-- A link as the filtration by boundary links takes it: a framed boundary link with every
framing `+1` or `-1`. -/
def IsUnitFramedBoundaryLink (o : ManifoldOrientation (𝓡 3) M) (τ : ι → Circle × ℂ → M) : Prop :=
  IsFramedLinkTubes o τ ∧ IsUnitFramed o τ ∧ IsBoundaryLink τ

variable (R : Type) [CommRing R] (d : ℕ)

/-- The elements `[M, L] = ∑ (-1)^#L' M_L'`, summed over the sublinks `L'`, for the algebraically
split unit-framed links `L` with `d` components in integral homology spheres `M`. -/
def algebraicallySplitBrackets : Set (HomologySphereClass →₀ R) :=
  {x | ∃ (M : OrientedHomologySphere) (τ : Fin d → Circle × ℂ → M.carrier)
    (N : Finset (Fin d) → OrientedHomologySphere),
    IsUnitFramedSplitLink M.orientation τ ∧
      (∀ S, IsFramedSurgery M.orientation (N S).orientation fun i : S => τ i) ∧
      x = surgeryAlternatingSum R N}

/-- The filtration by algebraically split links: the span, over `R`, of the alternating sums
`∑ (-1)^#L' M_L'` over the sublinks `L'` of the algebraically split unit-framed links with `d`
components in integral homology spheres `M`.
-/
def algebraicallySplitFiltration : Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R (algebraicallySplitBrackets R d)

/-- The elements `[M, L] = ∑ (-1)^#L' M_L'` for the unit-framed boundary links `L` with `d`
components in integral homology spheres `M`. -/
def boundaryLinkBrackets : Set (HomologySphereClass →₀ R) :=
  {x | ∃ (M : OrientedHomologySphere) (τ : Fin d → Circle × ℂ → M.carrier)
    (N : Finset (Fin d) → OrientedHomologySphere),
    IsUnitFramedBoundaryLink M.orientation τ ∧
      (∀ S, IsFramedSurgery M.orientation (N S).orientation fun i : S => τ i) ∧
      x = surgeryAlternatingSum R N}

/-- The filtration by boundary links: the span, over `R`, of the alternating sums
`∑ (-1)^#L' M_L'` over the sublinks `L'` of the unit-framed boundary links with `d` components in
integral homology spheres `M`.
-/
def boundaryLinkFiltration : Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R (boundaryLinkBrackets R d)

/-- The elements `[M, G] = ∑ (-1)^#G' M_G'` for the families `G` of `d` disjoint Y-graphs in
integral homology spheres `M`. -/
def yGraphBrackets : Set (HomologySphereClass →₀ R) :=
  {x | ∃ (M : OrientedHomologySphere)
    (e : Fin d → EuclideanSpace ℝ (Fin 3) → M.carrier)
    (τ : Fin d × Bool × Fin 3 → Circle × ℂ → M.carrier)
    (N : Finset (Fin d) → OrientedHomologySphere),
    IsYGraphSurgeryLink M.orientation e τ ∧
      (∀ S, IsFramedSurgery M.orientation (N S).orientation
        fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} => τ c) ∧
      x = surgeryAlternatingSum R N}

/-- The Y-graph filtration: the span, over `R`, of the alternating sums `∑ (-1)^#G' M_G'` over
the subfamilies `G'` of the families of `d` disjoint Y-graphs in integral homology spheres `M`.
A Y-graph is given by an embedding of its neighbourhood, an open handlebody of genus three, and
`M_G'` is surgery on the images of its six-component link, so the leaves are arbitrary in `M`.
-/
def yGraphFiltration : Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R (yGraphBrackets R d)


variable {R}

/-- The linear map `v` vanishes on step `d + 1` of the steps `F`. -/
def VanishesAboveDegree {V A : Type*} [AddCommGroup V] [Module R V] [AddCommGroup A] [Module R A]
    (F : ℕ → Submodule R V) (d : ℕ) (v : V →ₗ[R] A) : Prop :=
  F (d + 1) ≤ LinearMap.ker v

/-- A finite type invariant of integral homology spheres of degree `d` with respect to `F`, which
is the filtration `F^as` by algebraically split links, `F^b` by boundary links or `F^Y` by
Y-graphs: a linear map on their span that vanishes on step `d + 1` of that filtration.

-/
def IsFiniteTypeHomologySphereInvariant (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    {A : Type*} [AddCommGroup A] [Module R A] (v : (HomologySphereClass →₀ R) →ₗ[R] A) : Prop :=
  (F = algebraicallySplitFiltration R ∨ F = boundaryLinkFiltration R ∨
    F = yGraphFiltration R) ∧ VanishesAboveDegree F d v

end Canon

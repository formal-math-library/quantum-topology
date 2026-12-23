/-
Sutured manifolds defined by sutured Heegaard diagrams: products with two-handles.
-/
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Published2.HandleAttachment.Basic
import Canon.Published2.Heegaard.Diagram
import Canon.Sutured.Diagram

/-!
# Sutured manifolds defined by sutured Heegaard diagrams

A sutured Heegaard diagram is a compact oriented surface `S` with two families of circles `α` and
`β` in its interior.  It defines a sutured manifold: the product `S × I` with two-handles attached
along the circles `α i × {0}` and `β j × {1}`, with the annuli `∂S × I` and the sutures
`∂S × {1/2}`.

## Main definitions

* `Sutured.IsDefinedBy γ o α β`: the sutured manifold is defined by the surface with the
  orientation `o` and by the circles `α i` and `β j`.
* `Sutured.ReachesBoundary α`: every component of the surface without the circles `α i` meets the
  boundary of the surface.
* `Sutured.BalancedDiagram.IsOn D o α β`: the surface and the circles of the balanced diagram are
  the given ones.
-/

open Metric Set Topology Published2
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {m n : ℕ}

/-- The two-handle `D² × D¹` of dimension three. -/
abbrev TwoHandle : Type := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1

/-- The attaching region `S¹ × D¹` of the two-handle. -/
abbrev AttachingRegion : Type := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1

/-- The map `φ` identifies the attaching region of a two-handle with an annulus in the interior of
the surface, whose core is the circle `c`. -/
structure IsTube (c : Circle → S) (φ : AttachingRegion → S) : Prop where
  /-- The annulus is embedded. -/
  isEmbedding : IsEmbedding φ
  /-- It lies in the interior of the surface. -/
  mem_interior : ∀ p, φ p ∈ (𝓡∂ 2).interior S
  /-- The circle is its core. -/
  core : φ '' {p | (p.2 : ℝ) = 0} = range c

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The sutured manifold `(M, γ)` as the product `S × I` with two-handles attached along the circles
`α i × {0}` and `β j × {1}`.  The annuli are `∂S × I` and the sutures are `∂S × {1/2}`. -/
structure HandleDecomposition (γ : SuturedManifold o) (oS : Manifold.Orientation (𝓡∂ 2) S)
    (α : Fin m → Circle → S) (β : Fin n → Circle → S) where
  /-- The product `S × I`. -/
  product : S × I → M
  /-- The attaching regions around the circles `α i`. -/
  lowerTube : Fin m → AttachingRegion → S
  /-- The attaching regions around the circles `β j`. -/
  upperTube : Fin n → AttachingRegion → S
  /-- The two-handles attached along the circles `α i × {0}`. -/
  lowerHandle : Fin m → TwoHandle → M
  /-- The two-handles attached along the circles `β j × {1}`. -/
  upperHandle : Fin n → TwoHandle → M
  /-- The lower attaching regions are annuli around the circles `α i`. -/
  isTube_lower : ∀ i, IsTube (α i) (lowerTube i)
  /-- The upper attaching regions are annuli around the circles `β j`. -/
  isTube_upper : ∀ j, IsTube (β j) (upperTube j)
  /-- The manifold is the product with the two-handles attached. -/
  isAttachment : HandleAttachment.IsAttachment
    (Fin.append (fun i p => (lowerTube i p, 0)) fun j p => (upperTube j p, 1)) product
    (Fin.append lowerHandle upperHandle) {p | p.2 = 0 ∨ p.2 = 1}
  /-- In the interior the product is smooth and preserves the orientation. -/
  smooth : ∀ x ∈ (𝓡∂ 2).interior S, ∀ t ∈ Ioo (0 : I) 1,
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ product (x, t) ∧
      (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o product (x, t)
  /-- `R₋` is what the handles make of the bottom of the product. -/
  rMinus_eq : γ.rMinus = HandleAttachment.newBoundary (fun i p => (lowerTube i p, 0)) product
    lowerHandle {p | p.2 = 0}
  /-- `R₊` is what the handles make of the top of the product. -/
  rPlus_eq : γ.rPlus = HandleAttachment.newBoundary (fun j p => (upperTube j p, 1)) product
    upperHandle {p | p.2 = 1}
  /-- There are no tori. -/
  tori_eq : γ.tori = ∅
  /-- The annuli are the product of the boundary of the surface and the interval. -/
  annuli_eq : γ.annuli = product '' {p | p.1 ∈ (𝓡∂ 2).boundary S}
  /-- The sutures are in the middle of the annuli. -/
  sutures_eq : ⋃ i, range (γ.suture i) =
    product '' {p | p.1 ∈ (𝓡∂ 2).boundary S ∧ (p.2 : ℝ) = 1 / 2}

/-- The sutured manifold `(M, γ)` is **defined by the sutured Heegaard diagram** `(S, α, β)`: it is
the product `S × I` with two-handles attached along the circles `α i × {0}` and `β j × {1}`. -/
def IsDefinedBy (γ : SuturedManifold o) (oS : Manifold.Orientation (𝓡∂ 2) S)
    (α : Fin m → Circle → S) (β : Fin n → Circle → S) : Prop :=
  Nonempty (HandleDecomposition γ oS α β)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Every component of the surface without the circles `α i` meets the boundary of the surface. -/
def ReachesBoundary (α : Fin m → Circle → S) : Prop :=
  ∀ x ∉ ⋃ i, range (α i),
    (connectedComponentIn (⋃ i, range (α i))ᶜ x ∩ (𝓡∂ 2).boundary S).Nonempty

/-- The balanced diagram `D` is **on the surface** `S` with the circles `α i` and `β j`: the map `e`
identifies `S` with the closed surface of `D` in `M`, smoothly in the interior, and carries the
circles to those of `D` and the orientation to that of the surface of `D`. -/
structure BalancedDiagram.IsOn {γ : SuturedManifold o} (D : BalancedDiagram γ)
    (oS : Manifold.Orientation (𝓡∂ 2) S) (α : Fin m → Circle → S) (β : Fin n → Circle → S)
    (e : S → M) : Prop where
  /-- The map is a topological embedding. -/
  isEmbedding : IsEmbedding e
  /-- The image is the closed surface of the diagram. -/
  range_eq : range e = closure (range D.inclusion)
  /-- The boundary of the surface is its part in the boundary of the manifold. -/
  mem_boundary_iff : ∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary S
  /-- The map is smooth in the interior. -/
  contMDiffAt : ∀ x ∈ (𝓡∂ 2).interior S, ContMDiffAt (𝓡∂ 2) (𝓡∂ 3) ∞ e x
  /-- The field followed by a positive basis of the surface is a positive basis of `M`. -/
  positive : ∀ x ∈ (𝓡∂ 2).interior S, ∃ b : Module.Basis
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x),
    b.orientation = oS.toFun x ∧ IsPositiveFrame o (e x) ![D.field (e x),
      mfderiv (𝓡∂ 2) (𝓡∂ 3) e x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
      mfderiv (𝓡∂ 2) (𝓡∂ 3) e x (b (Fin.cast finrank_euclideanSpace_fin.symm 1))]
  /-- The circles `α i` are the lower circles. -/
  lower : (range fun i => e '' range (α i)) = range fun i => D.inclusion '' range (D.lower i)
  /-- The circles `β j` are the upper circles. -/
  upper : (range fun j => e '' range (β j)) = range fun j => D.inclusion '' range (D.upper j)

end Sutured

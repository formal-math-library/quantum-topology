/-
The bangles and bracelets bases of cluster algebras of unpunctured surfaces.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.BandGraph.Collection.Multiplicity
import Canon.MarkedSurface.BandGraph.CurveElement
import Canon.MarkedSurface.BandGraph.GeometricType
import Canon.MarkedSurface.SnakeGraph.ClusterArc
import Canon.Cluster.TropicalSemifield
import Canon.FurtherTheorems.SurfaceBases
import Canon.Skein.Bracelet.Quantum
import Canon.StatementNotions.UpperClusterAlgebra
import Canon.Surface.Basic
import Canon.Topology.Surface.MarkedSurface.Bordered
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bases of cluster algebras of unpunctured surfaces

Statements that the bangles and the bracelets are bases of the cluster algebra of an unpunctured
surface, with coefficients of geometric type and full rank.
-/

open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster FurtherTheorems.SurfaceBases

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The bangles basis.** Let `(S, M)` be a bordered surface without punctures with at least two
marked points, `T` an ideal triangulation with triangles `R`, and `A` the cluster algebra of
geometric type with `m` frozen variables whose extended exchange matrix, the signed adjacency
matrix of `T` over the exponents of the coefficients, has rank `n`, over the Laurent polynomials
in the frozen variables. Then the cluster variables correspond bijectively to the arcs, every arc
and essential loop `c` has exactly one element `x_c`, that of an arc being the cluster variable
corresponding to it, and `x i` for the arc `T i`. The products over compatible collections lie in
`A`, different collections give different products, and these are a basis of `A` and also of the
upper cluster algebra of `A`.

Convention: a basis of `A`, as in Musiker, Schiffler and Williams, whose coefficient setting this is, and not Muller's quantum one; his added clause on the upper algebra `U` is the last claim.

Catalogue: qt-thm-w-bangles-basis-for-cluster-algebras-of-unpuncture
First proved or stated (we believe): Musiker, Schiffler, Williams (2011), Bases for cluster algebras from surfaces; Muller (2011), Locally acyclic cluster algebras; Muller (2013), A=U for locally acyclic cluster algebras. -/
theorem bangles_basis {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] (gen : Fin m → P),
      IsTropicalSemifield gen →
      ∀ {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n))
        (C : Matrix (Fin m) (Fin n) ℤ),
      ∀ (hB₀ : S₀.B = R.matrix), (∀ j, S₀.y j = ∏ i, gen i ^ C i j) →
      ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = n →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Bijective fun z => (φ z).arc) ∧
      (∀ c, ∃! z, IsCurveElement R S₀ c z) ∧
        (∀ φ, IsClusterArcCorrespondence T S₀ φ →
          ∀ z, curveElement hS hbd hT hTri R hB₀ (Sum.inl (φ z).arc) = z.1) ∧
        (∀ i, curveElement hS hbd hT hTri R hB₀ (Sum.inl (T i)) = S₀.x i) ∧
        (∀ μ, bangleElement hS hbd hT hTri R hB₀ μ ∈ S₀.clusterAlgebra) ∧
        Function.Injective (bangleElement hS hbd hT hTri R hB₀) ∧
        LinearIndependent (MonoidAlgebra ℤ P) (bangleElement hS hbd hT hTri R hB₀) ∧
        Submodule.span (MonoidAlgebra ℤ P)
            (Set.range (bangleElement hS hbd hT hTri R hB₀)) = S₀.clusterAlgebra.toSubmodule ∧
        Submodule.span (MonoidAlgebra ℤ P) (Set.range (bangleElement hS hbd hT hTri R hB₀)) =
          (StatementNotions.upperClusterAlgebra (MonoidAlgebra.of ℤ P) S₀.algebraicIndependent
            S₀.generates S₀.y S₀.skewSymmetrizable).toSubmodule := sorry

/-- **The bracelets basis.** With the surface and the triangulation `T` as for the bangles basis, let
`A` be the cluster algebra of a seed of geometric type whose exchange matrix is the signed adjacency
matrix of `T` and whose extended exchange matrix `E` has rank `n`. Then `A` lies in the Laurent
polynomials in the initial cluster, and the element `x c` of an arc `c` is its cluster variable.

A compatible collection `C` stands for its arcs, as often as they occur, and for the `k`-th bracelet
of every loop `ℓ` that occurs `k` times. Let `xC C` be the product of the elements of its members,
with the element `T k (x ℓ)` for this bracelet, where `T 1 = u`, `T 2 = u ^ 2 - 2` and
`T (k + 2) = u T (k + 1) - T k`. These products lie in `A` and form a basis of it. So do the products
`braceletProduct C`, in which the bracelet has the element of the closed loop that it is, the sum over
the good matchings of its own band graph: there `T 2` is `u ^ 2 - 2 Y`, with a coefficient `Y` that
depends on `ℓ`. Without coefficients the two families are the same.

The last claim is the same for a disc with three marked points. It is a single triangle and has no
arcs and no essential loops. So `T` is empty, the empty collection is the only one, and its element
`1` is a basis of `A`, which is `ℤP`.

Convention: the surface of the first claim is a bordered surface with marked points in the standing sense of Musiker, Schiffler and Williams (pdf p. 10), which excludes discs with one, two or three marked points. Of these the disc with three marked points has an ideal triangulation, without arcs, and is the last claim. A boundary segment has element `1` by being absent from `T` and from the collections, so it adds no hypothesis.

Catalogue: qt-thm-w-musikerschifflerwilliams-bracelets-basis
First proved or stated (we believe): Musiker, Schiffler, Williams (2011), Bases for cluster algebras from surfaces. -/
theorem bracelets_basis {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    (∀ hS : IsBordered o M, Nonempty (Realisation o T) ∧
      ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (gen : Fin m → P)
        (E : Matrix (Fin n ⊕ Fin m) (Fin n) ℤ), S₀.IsGeometricType gen E →
        ∀ hB₀ : S₀.B = R.matrix, (E.map (fun z : ℤ => (z : ℚ))).rank = n →
        let x := curveElement hS hbd hT hTri R hB₀
        let xC := fun C : CompatibleCollection (𝓡∂ 2) M =>
          (∏ᶠ γ : Arc (𝓡∂ 2) M, x (Sum.inl γ) ^ C (Sum.inl γ)) *
            ∏ᶠ (ℓ) (_ : C (Sum.inr ℓ) ≠ 0), Kauffman.quantumBracelet (x (Sum.inr ℓ)) (C (Sum.inr ℓ))
        S₀.clusterAlgebra ≤ S₀.laurentRing ∧
        (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Bijective fun z => (φ z).arc) ∧
        (∀ c, ∃! z, IsCurveElement R S₀ c z) ∧
          (∀ φ, IsClusterArcCorrespondence T S₀ φ → ∀ z, x (Sum.inl (φ z).arc) = z.1) ∧
          ∀ B ∈ ({xC, braceletProduct hS hbd hT hTri R hB₀} :
              Set (CompatibleCollection (𝓡∂ 2) M → F)),
            (∀ C, B C ∈ S₀.clusterAlgebra) ∧ LinearIndependent (MonoidAlgebra ℤ P) B ∧
              Submodule.span (MonoidAlgebra ℤ P) (Set.range B) = S₀.clusterAlgebra.toSubmodule) ∧
    (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) → M.card = 3 →
      Nonempty (Realisation o T) ∧ IsEmpty (Arc (𝓡∂ 2) M) ∧ IsEmpty (EssentialLoop (𝓡∂ 2) M) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S₀ : SemifieldSeed P F (Fin n)),
        let B := fun _ : CompatibleCollection (𝓡∂ 2) M => (1 : F)
        LinearIndependent (MonoidAlgebra ℤ P) B ∧
          Submodule.span (MonoidAlgebra ℤ P) (Set.range B) = S₀.clusterAlgebra.toSubmodule) := sorry

end MarkedSurface

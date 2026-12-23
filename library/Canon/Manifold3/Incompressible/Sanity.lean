/-
Tests for incompressible and π₁-injective subsets.
-/
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Knot.TrefoilBoundaryTorus
import Canon.Lemmas.Manifold3.InnerTorus
import Canon.Lemmas.Manifold3.InnerTorusCollar
import Canon.Lemmas.Manifold3.InnerTorusCore
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.ComponentIncompressible
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.ProjectivePlaneCurve
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.LShapedDisc
import Canon.Lemmas.Manifold3.CollaredDisc
import Canon.Lemmas.Manifold3.PuncturedHalfSpace
import Canon.Lemmas.Manifold3.ThickSphere
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.Models.TorusPointSum
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tests for `Manifold3.IsIncompressible` and `Manifold3.IsPi1Injective`

Examples: a level torus `T² × {1/2}` of the thickened torus `T² × [0, 1]`, its boundary torus
`T² × {0}`, the spanning disc of the solid torus, a disc that cannot be pushed into the
boundary, and the collared disc of the solid torus, the spanning disc together with a band of
the boundary torus: a disc that meets the boundary off its own boundary circle and still cannot
be pushed into the boundary; and the hemisphere of radius `2` in the closed half-space of `ℝ³`
with the point `(1, 0, 0)` removed: a disc whose boundary circle bounds a disc of the boundary
plane and which still cannot be pushed into the boundary, because it encloses the puncture.  In
a knot exterior: the boundary torus of the exterior of the trefoil knot is incompressible and
π₁-injective, and the boundary torus of the exterior of the unknot is not π₁-injective.

Non-examples.  The boundary torus of the solid torus and the parallel torus of radius `1 / 2`
are compressed by a meridian disc.  The unit sphere of `ℝ³`, the middle disc of the cylinder
`D² × [0, 1]`, which is parallel to the boundary, the bottom disc of that cylinder, which lies
in the boundary, and its L-shaped disc, half of the bottom face together with the rectangle
over its diameter, which is neither parallel to the boundary by a product region nor contained
in the boundary but is isotopic into it, carry only null-homotopic loops, but they are among the
excluded surfaces; so is the level projective plane of `ℝP² × [0, 1]`, which is even
π₁-injective and satisfies the loop condition.  The level sphere of `S² × [0, 1]` is
π₁-injective, satisfies the loop condition and bounds no ball, and is not incompressible either:
2-spheres are excluded whether or not they bound a ball.

Isotopies into the boundary: subsets of the boundary and boundary-parallel subsets with boundary
in the boundary are isotopic into the boundary; in a closed manifold only the empty subset is;
the notion is invariant under homeomorphisms; and a disc whose boundary circle is not
null-homotopic in the boundary is not isotopic into it, while the hemisphere over the puncture
shows that a disc whose boundary circle is null-homotopic in the boundary need not be.

Several components.  The two boundary tori of the thickened torus taken together, and two tori in
two copies of the 3-torus, are incompressible; a torus together with a sphere slice is not, since
the excluded surfaces are excluded as components.

The setting.  Seven subsets outside the setting of the source satisfy the loop condition and are
none of the excluded surfaces, but are not incompressible: a torus factor of the 4-torus, which
is not a 3-manifold; the torus slice of the disjoint union of the 3-torus and a point, which is
not a manifold; the torus of radius `1 / 2` together with the core circle of the solid
torus, and the whole of `ℝ³`, which are not surfaces; the open middle disc of the cylinder
`D² × [0, 1]`, a surface that is not a closed subset; the closed unit disc of the open solid
torus `ℂ × S¹`, a surface whose boundary circle does not lie in the boundary; and the radial
annulus of the solid torus, spanned between the core circle and a longitude, only one of whose
two boundary circles lies in the boundary.

Properties: the excluded surfaces are not incompressible; an incompressible subset is a
nonempty surface in a 3-manifold, closed in it, with boundary in the boundary, so that it has
no boundary points when the 3-manifold has none; a properly embedded surface of a 3-manifold is
in the setting of the source as soon as it is not empty, and a torus in a 3-manifold is
incompressible exactly when it satisfies the loop condition; for a closed surface in a
3-manifold, with boundary in the boundary, no component of which is excluded, incompressibility is the
sentence of the source, read for the simple closed curves of the subset that bound a disc of the
ambient space with interior off the subset; the boundary loop of a compressing disc of an
incompressible subset is null-homotopic in the subset.  On a surface a null-homotopic simple
closed curve bounds a disc; for the subsets with this property, among them tori, spheres, discs
and annuli (`Canon.Lemmas.Surface.ContractibleCurveDisc`), incompressibility says that these
boundary loops are null-homotopic, and it follows from injectivity on fundamental groups (one
half of the equivalence of the two notions for two-sided surfaces).  Retracts are π₁-injective;
a π₁-injective torus gives a subgroup `ℤ × ℤ` of the fundamental group of the ambient space;
both notions are invariant under homeomorphisms.  The torus of radius `1 / 2` together with the
core circle satisfies the loop condition without being π₁-injective: compressing discs may not
cross the subset.
-/

namespace Manifold3

namespace IncompressibleSanity

open Topology unitInterval

section Properties

variable {M : Type*} [TopologicalSpace M]

/-- A 2-sphere is not incompressible. -/
theorem not_isIncompressible_of_homeomorph_sphere {S : Set M}
    (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ¬ IsIncompressible S :=
  not_isIncompressible_of_sphere ⟨e⟩

/-- A projective plane, the quotient of the 2-sphere by the antipodal map, is not
incompressible. -/
theorem not_isIncompressible_of_antipodal_quotient {S : Set M}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S) (hq : IsQuotientMap q)
    (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) : ¬ IsIncompressible S :=
  Manifold3.not_isIncompressible_of_antipodal_quotient ⟨q, hq, hfib⟩

/-- A disc that is isotopic into the boundary is not incompressible. -/
theorem not_isIncompressible_of_isIsotopicIntoBoundary_disc {S : Set M}
    (e : S ≃ₜ Metric.closedBall (0 : ℂ) 1) (hS : IsIsotopicIntoBoundary S) :
    ¬ IsIncompressible S :=
  not_isIncompressible_of_disc_of_isIsotopicIntoBoundary ⟨e⟩ hS

/-- A subset of the boundary of the ambient space is isotopic into the boundary: it stays where
it is. -/
theorem isIsotopicIntoBoundary_of_subset_boundary' {S : Set M}
    (hS : S ⊆ TopManifold.boundary 3 M) : IsIsotopicIntoBoundary S :=
  isIsotopicIntoBoundary_of_subset_boundary hS

/-- A boundary-parallel subset whose boundary points are boundary points of the ambient space
is isotopic into the boundary: the levels of the product region are embeddings. -/
theorem isIsotopicIntoBoundary_of_isBoundaryParallel {S : Set M} (hS : IsBoundaryParallel S)
    (hb : ∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M) :
    IsIsotopicIntoBoundary S :=
  hS.isIsotopicIntoBoundary hb

/-- In a space with empty boundary, such as a closed 3-manifold, no nonempty subset is isotopic
into the boundary. -/
theorem isIsotopicIntoBoundary_iff_eq_empty (hM : TopManifold.boundary 3 M = ∅) {S : Set M} :
    IsIsotopicIntoBoundary S ↔ S = ∅ :=
  isIsotopicIntoBoundary_iff_eq_empty_of_boundary_eq_empty hM

/-- A subset that is isotopic into the boundary is homeomorphic to a subset of the boundary, the
end of the isotopy. -/
theorem exists_homeomorph_subset_boundary_of_isIsotopicIntoBoundary {S : Set M}
    (h : IsIsotopicIntoBoundary S) :
    ∃ T : Set M, T ⊆ TopManifold.boundary 3 M ∧ Nonempty (S ≃ₜ T) :=
  h.exists_homeomorph_subset

/-- The obstruction to pushing a disc into the boundary.  If a subset `S` is isotopic into the
boundary and `G` is a singular disc of `S` whose boundary circle lies in the boundary of `S`,
then that circle, a loop `γ` of the boundary `∂M`, is null-homotopic in `∂M`. -/
theorem nullhomotopic_of_isIsotopicIntoBoundary {S : Set M} (h : IsIsotopicIntoBoundary S)
    (G : C(Metric.closedBall (0 : ℂ) 1, S))
    (hG : ∀ u : Circle, G (Circle.toClosedBall u) ∈ TopManifold.boundary 2 S)
    (γ : C(Circle, TopManifold.boundary 3 M))
    (hγ : ∀ u : Circle, (γ u : M) = G (Circle.toClosedBall u)) : γ.Nullhomotopic :=
  h.nullhomotopic rfl G hG γ hγ

/-- A disc that is parallel to the boundary is not incompressible. -/
theorem not_isIncompressible_of_isBoundaryParallel_disc {S : Set M}
    (e : S ≃ₜ Metric.closedBall (0 : ℂ) 1) (hS : IsBoundaryParallel S) : ¬ IsIncompressible S :=
  not_isIncompressible_of_disc_of_isBoundaryParallel ⟨e⟩ hS

/-- A disc that lies in the boundary of the ambient space is not incompressible: the constant
isotopy keeps it in the boundary. -/
theorem not_isIncompressible_of_subset_boundary_disc {S : Set M}
    (e : S ≃ₜ Metric.closedBall (0 : ℂ) 1) (hS : S ⊆ TopManifold.boundary 3 M) :
    ¬ IsIncompressible S :=
  not_isIncompressible_of_disc_of_subset_boundary ⟨e⟩ hS

/-- An incompressible subset is closed in the ambient space. -/
theorem isClosed_of_isIncompressible {S : Set M} (h : IsIncompressible S) : IsClosed S :=
  h.2.2.2.1

/-- An incompressible subset is not empty. -/
theorem nonempty_of_isIncompressible {S : Set M} (h : IsIncompressible S) : S.Nonempty :=
  h.2.2.2.2.1

/-- The empty subset is not incompressible. -/
theorem not_isIncompressible_empty : ¬ IsIncompressible (∅ : Set M) :=
  fun h => Set.not_nonempty_empty h.2.2.2.2.1

/-- The excluded surfaces are excluded as components: a subset with a component that is a
2-sphere is not incompressible. -/
theorem not_isIncompressible_of_component_sphere {S : Set M} {x : M} (hx : x ∈ S)
    (e : connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsIncompressible S :=
  fun h => h.2.2.2.2.2.1 x hx ⟨e⟩

/-- For a connected subset the definition is the one for a single surface: a closed surface in a
3-manifold with boundary in the boundary, not a 2-sphere, not a projective plane, not a disc
that can be pushed into the boundary, that satisfies the loop condition. -/
theorem isIncompressible_iff_of_connected {S : Set M} (hc : IsConnected S) :
    IsIncompressible S ↔
      (TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsTopologicalManifold 2 S ∧
        (∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M) ∧
        IsClosed S) ∧
      ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
        IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
      ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsIsotopicIntoBoundary S) ∧
      IsLoopIncompressible S :=
  isIncompressible_iff_of_isConnected hc

/-- An incompressible subset `S` of `M` is a surface in a 3-manifold
whose boundary lies in the boundary of the 3-manifold. -/
theorem isTopologicalManifold_of_isIncompressible {S : Set M} (h : IsIncompressible S) :
    TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsTopologicalManifold 2 S ∧
      Subtype.val '' TopManifold.boundary 2 S ⊆ TopManifold.boundary 3 M := by
  obtain ⟨hM, hS, hb, -⟩ := h.isSurfaceIn
  refine ⟨hM, hS, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hb x hx

/-- In a 3-manifold without boundary an incompressible surface has no boundary: every point of
it has a neighbourhood in the surface that is homeomorphic to an open subset of the plane. -/
theorem exists_chart_of_isIncompressible_of_boundary_eq_empty {S : Set M}
    (hM : TopManifold.boundary 3 M = ∅) (h : IsIncompressible S) (x : S) :
    ∃ Ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source := by
  obtain ⟨-, hS, hb, -⟩ := h.isSurfaceIn
  refine (hS.boundary_eq_empty_iff.1 ?_) x
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have := hb y hy
  rw [hM] at this
  exact this

/-- The setting of the source.  A properly embedded surface `S` of a 3-manifold `M` is a closed
subset and a surface whose boundary points are exactly its points on the boundary of `M`; so for
such `S` incompressibility is the rest of the definition: `S` is not empty, no component of it is
a 2-sphere, a projective plane or a disc isotopic into the boundary, and it satisfies the loop
condition. -/
theorem isIncompressible_iff_of_isProperSubmanifold
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    IsIncompressible S ↔ S.Nonempty ∧
      (∀ x ∈ S, ¬ Nonempty
        (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ x ∈ S, ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → connectedComponentIn S x,
        IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
      (∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        IsIsotopicIntoBoundary (connectedComponentIn S x))) ∧
      IsLoopIncompressible S :=
  ⟨fun h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
    fun ⟨hne, hs, hp, hd, hl⟩ => isIncompressible_iff.2
      ⟨IsSurfaceIn.of_isProperSubmanifold hM hS, hne, hs, hp, hd, hl⟩⟩

/-- A properly embedded disc that is parallel into the boundary, by a product region, is not
incompressible; and a properly embedded incompressible surface is never a boundary-parallel
disc. -/
theorem not_isBoundaryParallel_of_isIncompressible_disc {S : Set M} (h : IsIncompressible S)
    (e : S ≃ₜ Metric.closedBall (0 : ℂ) 1) : ¬ IsBoundaryParallel S :=
  fun hp => not_isIncompressible_of_isBoundaryParallel_disc e hp h

/-- A torus in a 3-manifold is incompressible exactly when it satisfies the loop condition: a
torus is a surface without boundary points, and it is none of the excluded surfaces. -/
theorem isIncompressible_iff_isLoopIncompressible_of_torus
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (e : S ≃ₜ Circle × Circle) :
    IsIncompressible S ↔ IsLoopIncompressible S :=
  ⟨fun h => h.isLoopIncompressible, fun h => h.isIncompressible_of_torus hM ⟨e⟩⟩

/-- A retract of the ambient space is π₁-injective. -/
theorem isPi1Injective_of_retraction {S : Set M} (r : M → M) (hr : Continuous r)
    (hrS : ∀ x, r x ∈ S) (hfix : ∀ x ∈ S, r x = x) : IsPi1Injective S := by
  intro x
  exact FundamentalGroup.map_injective_of_leftInverse
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))
    ⟨fun y => ⟨r y, hrS y⟩, hr.subtype_mk _⟩ (fun s => Subtype.ext (hfix _ s.2)) x

/-- For a path-connected subset, such as a connected surface, the base point does not matter:
the subset is π₁-injective as soon as its inclusion is injective on fundamental groups at one
point. -/
theorem isPi1Injective_iff_of_isPathConnected {S : Set M} (hS : IsPathConnected S) (x₀ : S) :
    IsPi1Injective S ↔ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x₀) := by
  refine ⟨fun h => h x₀, fun h x => ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  exact FundamentalGroup.map_injective_of_path _ (PathConnectedSpace.somePath x₀ x) h

/-- A π₁-injective torus gives a subgroup `ℤ × ℤ` of the fundamental group of the ambient space:
if `S` is π₁-injective and `e` is a homeomorphism of `S` with the torus `S¹ × S¹`, then at every
base point of `S`, written `e⁻¹ p` for a point `p` of the torus, there is an injective
homomorphism from `ℤ × ℤ` to the fundamental group of `M`. -/
theorem exists_injective_monoidHom_of_isPi1Injective_torus {S : Set M}
    (e : S ≃ₜ Circle × Circle) (h : IsPi1Injective S) (p : Circle × Circle) :
    ∃ φ : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup M (e.symm p : M),
      Function.Injective φ := by
  let j : C(Circle × Circle, S) := ⟨e.symm, e.symm.continuous⟩
  have hj : Function.Injective (FundamentalGroup.map j p) :=
    FundamentalGroup.map_injective_of_leftInverse j ⟨e, e.continuous⟩
      (fun q => e.apply_symm_apply q) p
  exact ⟨((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) (j p)).comp
      (FundamentalGroup.map j p)).comp (FundamentalGroup.torusEquiv p.1 p.2).symm.toMonoidHom,
    ((h (j p)).comp hj).comp (FundamentalGroup.torusEquiv p.1 p.2).symm.injective⟩

/-- The boundary loop of a compressing disc of an incompressible subset is null-homotopic in the
subset, since a curve that bounds a disc is null-homotopic: if the embedded disc `d` meets `S`
exactly along its boundary circle, every loop `γ` of `S` that parametrises this circle, by
`γ u = d u` for `u` on the unit circle, is homotopic in `S` to a constant map. -/
theorem nullhomotopic_boundary_of_isIncompressible {S : Set M} (h : IsIncompressible S)
    (d : Metric.closedBall (0 : ℂ) 1 → M) (hd : IsEmbedding d)
    (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) (γ : C(Circle, S))
    (hγ : ∀ u : Circle, (γ u : M) = d ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩) :
    γ.Nullhomotopic := by
  obtain ⟨g, hg, hgS, hgd⟩ := h.isLoopContractible d hd hS
  let G : C(Metric.closedBall (0 : ℂ) 1, S) :=
    ⟨fun z => ⟨g z, hgS (Set.mem_range_self z)⟩, hg.subtype_mk _⟩
  have e : γ = G.comp Circle.toClosedBall := by
    ext u
    change (γ u : M) = g (Circle.toClosedBall u)
    rw [hγ u]
    exact (hgd _ (Circle.norm_coe u)).symm
  rw [e]
  exact Circle.nullhomotopic_of_extends_closedBall G

/-- A π₁-injective subset in which every null-homotopic simple closed curve bounds a disc, as on
a surface, satisfies the loop condition: the boundary of a compressing disc is trivial in the
fundamental group of the ambient space, hence in that of the subset, and so it bounds a disc
there. -/
theorem isLoopIncompressible_of_isPi1Injective {S : Set M} (h : IsPi1Injective S)
    (hcurve : ∀ C : Set S, Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    IsLoopIncompressible S :=
  h.isLoopContractible.isLoopIncompressible hcurve

section NotExcluded

/-! The standing assumption of the source: `M` is a 3-manifold and `S` is a surface, not empty and
closed in `M`, whose boundary lies in the boundary of `M`, and no component of it is a 2-sphere,
a projective plane, or a disc that can be pushed into the boundary: a disc that is isotopic into
the boundary of `M` through embeddings that keep its boundary circle there. -/

variable {S : Set M}
  (hM : TopManifold.IsTopologicalManifold 3 M)
  (hsurf : TopManifold.IsTopologicalManifold 2 S)
  (hbd : ∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M)
  (hclosed : IsClosed S)
  (hne : S.Nonempty)
  (hsph : ∀ x ∈ S, ¬ Nonempty
    (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (hproj : ∀ x ∈ S, ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      connectedComponentIn S x,
    IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w)
  (hdisc : ∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
    IsIsotopicIntoBoundary (connectedComponentIn S x)))

include hM hsurf hbd hclosed hne hsph hproj hdisc

/-- The sentence of the source.  Under the standing assumption, `S` is incompressible exactly
when every simple closed curve `C` of `S` that bounds a disc of `M` with interior in `M - S`
bounds a disc in `S`.  The disc of `M` is a topological embedding `f` of the closed disc `D²`
that maps the unit circle onto `C` and the open disc into the complement of `S`. -/
theorem isIncompressible_iff_forall_curve_boundsDisk :
    IsIncompressible S ↔ ∀ C : Set S, Surface.IsSimpleClosedCurve C →
      (∃ f : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding f ∧
        f '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧
        ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → f z ∉ S) →
      Surface.BoundsDisk C := by
  constructor
  · rintro h C - ⟨f, hf, hfC, hfS⟩
    have hpre : f ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      ext z
      constructor
      · intro hz
        by_contra hne
        exact hfS z (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hne) hz
      · intro hz
        have hmem : f z ∈ Subtype.val '' C := hfC ▸ Set.mem_image_of_mem f hz
        obtain ⟨s, -, hs⟩ := hmem
        change f z ∈ S
        rw [← hs]
        exact s.2
    have hb := h.isLoopIncompressible f hf hpre
    rwa [hfC, Set.preimage_image_eq _ Subtype.val_injective] at hb
  · intro h
    refine ⟨hM, hsurf, hbd, hclosed, hne, hsph, hproj, hdisc, fun d hd hS => ?_⟩
    refine h _ ⟨boundaryLoop d hd.continuous hS, isEmbedding_boundaryLoop hd hS,
      range_boundaryLoop_eq_preimage_image d hd.continuous hS⟩ ⟨d, hd, ?_, fun z hz hzS => ?_⟩
    · rw [Subtype.image_preimage_coe]
      refine (Set.inter_eq_right.2 ?_).symm
      rintro _ ⟨z, hz, rfl⟩
      have hzS : z ∈ d ⁻¹' S := by
        rw [hS]
        exact hz
      exact hzS
    · have hz' : z ∈ d ⁻¹' S := hzS
      rw [hS] at hz'
      exact absurd hz' (ne_of_lt hz)

/-- Under the standing assumption, if every null-homotopic simple closed curve of `S` bounds a
disc, as on a surface, then incompressibility says that the boundary loop of every compressing
disc is null-homotopic in the subset: every loop `γ` of `S` that parametrises the boundary
circle of a compressing disc `d`, by `γ u = d u` for `u` on the unit circle, is homotopic in
`S` to a constant map. -/
theorem isIncompressible_iff_boundary_nullhomotopic
    (hcurve : ∀ C : Set S, Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    IsIncompressible S ↔ ∀ d : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding d →
      d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} →
      ∀ γ : C(Circle, S), (∀ u : Circle,
        (γ u : M) = d ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩) →
      γ.Nullhomotopic := by
  constructor
  · intro h d hd hS γ hγ
    exact nullhomotopic_boundary_of_isIncompressible h d hd hS γ hγ
  · intro h
    refine ⟨hM, hsurf, hbd, hclosed, hne, hsph, hproj, hdisc,
      IsLoopContractible.isLoopIncompressible (fun d hd hS => ?_) hcurve⟩
    exact exists_extension_of_nullhomotopic_boundaryLoop d hd.continuous hS
      (h d hd hS (boundaryLoop d hd.continuous hS) fun _ => rfl)

/-- Under the standing assumption, a π₁-injective subset in which every null-homotopic simple
closed curve bounds a disc, as on a surface, is incompressible: one half of the equivalence of
the two definitions for two-sided surfaces. -/
theorem isIncompressible_of_isPi1Injective
    (hcurve : ∀ C : Set S, Surface.IsContractibleCurve C → Surface.BoundsDisk C)
    (h : IsPi1Injective S) : IsIncompressible S :=
  ⟨hM, hsurf, hbd, hclosed, hne, hsph, hproj, hdisc,
    isLoopIncompressible_of_isPi1Injective h hcurve⟩

end NotExcluded

end Properties

section Invariance

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Incompressibility is invariant under homeomorphisms. -/
theorem isIncompressible_image_homeomorph_iff (e : M ≃ₜ N) {S : Set M} :
    IsIncompressible (e '' S) ↔ IsIncompressible S :=
  isIncompressible_image_iff e

/-- The image under a homeomorphism of a π₁-injective subset is π₁-injective. -/
theorem isPi1Injective_image_homeomorph (e : M ≃ₜ N) {S : Set M} (h : IsPi1Injective S) :
    IsPi1Injective (e '' S) :=
  fun x => FundamentalGroup.map_subtypeVal_injective_image e S x (h _)

/-- Injectivity on fundamental groups is invariant under homeomorphisms of the ambient space. -/
theorem isPi1Injective_image_homeomorph_iff (e : M ≃ₜ N) {S : Set M} :
    IsPi1Injective (e '' S) ↔ IsPi1Injective S := by
  refine ⟨fun h => ?_, isPi1Injective_image_homeomorph e⟩
  have h' := isPi1Injective_image_homeomorph e.symm h
  rwa [Transport.symm_image_image] at h'

end Invariance

section Examples

/-- The middle level `T² × {1 / 2}` of the thickened torus `T² × [0, 1]`. -/
def levelTorus : Set ((Circle × Circle) × unitInterval) := {p | (p.2 : ℝ) = 1 / 2}

/-- The bottom torus `T² × {0}` of the thickened torus `T² × [0, 1]`, one of its two boundary
tori. -/
def bottomTorus : Set ((Circle × Circle) × unitInterval) := {p | p.2 = 0}

/-- The boundary `T² × {0, 1}` of the thickened torus `T² × [0, 1]`: its two boundary tori. -/
def thickTorusBoundary : Set ((Circle × Circle) × unitInterval) := {p | p.2 = 0 ∨ p.2 = 1}

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹`. -/
def spanningDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1}

/-- The boundary torus of the solid torus `D² × S¹`. -/
def solidTorusBoundary : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ)‖ = 1}

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹`. -/
def halfTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ)‖ = 1 / 2}

/-- The core circle `{0} × S¹` of the solid torus `D² × S¹`. -/
def coreCircle : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | (p.1 : ℂ) = 0}

/-- The radial annulus `[0, 1] × S¹` of the solid torus `D² × S¹`, spanned between the core
circle and the longitude `{1} × S¹` of the boundary torus. -/
def radialAnnulus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | (p.1 : ℂ).im = 0 ∧ 0 ≤ (p.1 : ℂ).re}

/-- The torus factor `T² × {(1, 1)}` of the 4-torus `T² × T²`. -/
def fourTorusFactor : Set ((Circle × Circle) × (Circle × Circle)) := {p | p.2 = (1, 1)}

/-- The unit sphere of `ℝ³`. -/
def unitSphere : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

/-- The middle disc `D² × {1 / 2}` of the cylinder `D² × [0, 1]`, a 3-ball. -/
def middleDisc : Set (Metric.closedBall (0 : ℂ) 1 × unitInterval) := {p | (p.2 : ℝ) = 1 / 2}

/-- The bottom disc `D² × {0}` of the cylinder `D² × [0, 1]`, a disc in its boundary. -/
def bottomDisc : Set (Metric.closedBall (0 : ℂ) 1 × unitInterval) := {p | p.2 = 0}

/-- The L-shaped disc of the cylinder `D² × [0, 1]`: the half `{im z ≥ 0}` of the bottom disc
together with the vertical rectangle `{im z = 0}` over its diameter. -/
def lShapedDisc : Set (Metric.closedBall (0 : ℂ) 1 × unitInterval) :=
  {p | (p.2 = 0 ∧ 0 ≤ (p.1 : ℂ).im) ∨ (p.1 : ℂ).im = 0}

/-- The collared disc of the solid torus `D² × S¹`: the spanning disc `D² × {1}` together with
the band `∂D² × {w | 0 ≤ re w, 0 ≤ im w}` of the boundary torus. -/
def collaredDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | p.2 = 1 ∨ (‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ (p.2 : ℂ).re ∧ 0 ≤ (p.2 : ℂ).im)}

/-- The closed half-space `x₀ ≥ 0` of `ℝ³` with the point `(1, 0, 0)` removed. -/
def puncturedHalfSpace : Set (EuclideanHalfSpace 3) :=
  {x | x.1 ≠ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)}

/-- The hemisphere of radius `2` about the origin in the punctured half-space, a cap over the
puncture. -/
def puncturedHalfSpaceHemisphere : Set puncturedHalfSpace := {x | ‖x.1.1‖ = 2}

/-- The open middle disc `{|z| < 1} × {1 / 2}` of the cylinder `D² × [0, 1]`. -/
def openDisc : Set (Metric.closedBall (0 : ℂ) 1 × unitInterval) :=
  {p | ‖(p.1 : ℂ)‖ < 1 ∧ (p.2 : ℝ) = 1 / 2}

/-- The open middle disc of the cylinder is homeomorphic to the open unit disc of the plane, by
the first projection. -/
noncomputable def openDiscHomeomorph : openDisc ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun p := ⟨(p.1.1 : ℂ), mem_ball_zero_iff.2 p.2.1⟩
  invFun z := ⟨(⟨z.1, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 z.2).le⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩), mem_ball_zero_iff.1 z.2, rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext p.2.2.symm))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The closed unit disc `D² × {1}` of the open solid torus `ℂ × S¹`. -/
def openSolidTorusDisc : Set (ℂ × Circle) := {p | ‖p.1‖ ≤ 1 ∧ p.2 = 1}

/-- The antipodal relation on the unit sphere of `ℝ³`. -/
def antipodalSetoid : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  r v w := v = w ∨ v = -w
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, neg_neg])
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _) }

/-- The real projective plane: the unit sphere of `ℝ³` modulo the antipodal map. -/
abbrev ProjectivePlane : Type := Quotient antipodalSetoid

/-- The middle level `ℝP² × {1 / 2}` of the thickened projective plane `ℝP² × [0, 1]`. -/
def levelProjectivePlane : Set (ProjectivePlane × unitInterval) := {p | (p.2 : ℝ) = 1 / 2}

/-- The middle level `S² × {1 / 2}` of the thickened sphere `S² × [0, 1]`. -/
def levelSphere : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) :=
  {p | (p.2 : ℝ) = 1 / 2}

/-- Example: the level torus `T² × {1/2}` in the thickened torus `T² × [0, 1]` is
π₁-injective. -/
theorem thickTorus_levelTorus_isPi1Injective : IsPi1Injective levelTorus :=
  isPi1Injective_of_retraction (fun p => (p.1, ⟨1 / 2, by norm_num, by norm_num⟩))
    (by fun_prop) (fun _ => rfl) (fun p hp => Prod.ext rfl (Subtype.ext (Eq.symm hp)))

/-- Example: the level torus `T² × {1/2}` in the thickened torus `T² × [0, 1]` is
incompressible. -/
theorem thickTorus_levelTorus_isIncompressible : IsIncompressible levelTorus := by
  have e : levelTorus ≃ₜ Circle × Circle :=
    { toFun := fun p => p.1.1
      invFun := fun q => ⟨(q, ⟨1 / 2, by norm_num, by norm_num⟩), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (Eq.symm p.2)))
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact thickTorus_levelTorus_isPi1Injective.isLoopContractible.isIncompressible_of_torus
    (TopManifold.isTopologicalManifold_torus.prod_one
      TopManifold.isTopologicalManifold_unitInterval) ⟨e⟩

/-- Example: the bottom torus `T² × {0}` of the thickened torus `T² × [0, 1]` is incompressible.
A surface with `∂S ⊂ ∂M` may lie in the boundary of `M`: it is not asked to meet the boundary
in `∂S` only. -/
theorem thickTorus_bottomTorus_isIncompressible : IsIncompressible bottomTorus := by
  have e : bottomTorus ≃ₜ Circle × Circle :=
    { toFun := fun p => p.1.1
      invFun := fun q => ⟨(q, 0), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2))
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hπ : IsPi1Injective bottomTorus :=
    isPi1Injective_of_retraction (fun p => (p.1, 0)) (by fun_prop) (fun _ => rfl)
      (fun p hp => Prod.ext rfl (Eq.symm hp))
  exact hπ.isLoopContractible.isIncompressible_of_torus
    (TopManifold.isTopologicalManifold_torus.prod_one
      TopManifold.isTopologicalManifold_unitInterval) ⟨e⟩

/-- Example: the spanning disc `D² × {1}` of the solid torus `D² × S¹` is π₁-injective. -/
theorem solidTorus_spanningDisc_isPi1Injective : IsPi1Injective spanningDisc :=
  SolidTorus.isPi1Injective_spanningDisc

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹` is not isotopic into the boundary
torus: its boundary circle, a meridian, is not null-homotopic there. -/
theorem solidTorus_spanningDisc_not_isIsotopicIntoBoundary :
    ¬ IsIsotopicIntoBoundary spanningDisc :=
  SolidTorus.not_isIsotopicIntoBoundary_spanningDisc

/-- Example: the spanning disc `D² × {1}` of the solid torus `D² × S¹` is incompressible.  It is
a disc, but it cannot be pushed into the boundary torus: its boundary circle, a meridian, is not
null-homotopic there. -/
theorem solidTorus_spanningDisc_isIncompressible : IsIncompressible spanningDisc :=
  IsLoopContractible.isIncompressible_of_disc SolidTorus.isLoopContractible_spanningDisc
    (IsSurfaceIn.of_isProperSubmanifold TopManifold.isTopologicalManifold_solidTorus
      (isProperSubmanifold_meridianDisc 1))
    ⟨SolidTorus.spanningDiscHomeomorph⟩ SolidTorus.not_isIsotopicIntoBoundary_spanningDisc

/-- Non-example: the boundary torus `∂D² × S¹` of the solid torus is compressible: the
spanning disc compresses it. -/
theorem solidTorusBoundary_not_isIncompressible : ¬ IsIncompressible solidTorusBoundary :=
  fun h => SolidTorus.not_isLoopContractible_boundary h.isLoopContractible

/-- Non-example: the torus of radius `1 / 2` in the solid torus is compressible: the meridian
disc `z ↦ (z / 2, 1)` meets it in its boundary circle, which is essential in the torus. -/
theorem solidTorus_halfTorus_not_isIncompressible : ¬ IsIncompressible halfTorus :=
  fun h => InnerTorus.not_isLoopContractible h.isLoopContractible

/-- Non-example: the torus of radius `1 / 2` in the solid torus is not π₁-injective: its
meridian is a non-trivial element of the kernel. -/
theorem solidTorus_halfTorus_not_isPi1Injective : ¬ IsPi1Injective halfTorus := fun h =>
  InnerTorus.not_injective_map_fundamentalGroup (h InnerTorus.basePoint)

/-- Non-example: the unit sphere of `ℝ³` is not incompressible, although every loop on it is
null-homotopic: 2-spheres are excluded. -/
theorem unitSphere_not_isIncompressible :
    (∀ γ : C(Circle, unitSphere), γ.Nullhomotopic) ∧ ¬ IsIncompressible unitSphere := by
  have : SimplyConnectedSpace unitSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact ⟨fun γ => Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace γ,
    not_isIncompressible_of_homeomorph_sphere (Homeomorph.refl _)⟩

/-- Non-example: the middle disc `D² × {1 / 2}` of the cylinder `D² × [0, 1]` is not
incompressible, although every loop on it is null-homotopic: it is a disc that can be pushed
into the boundary, to the top end, its rim sliding along the side. -/
theorem cylinder_middleDisc_not_isIncompressible :
    (∀ γ : C(Circle, middleDisc), γ.Nullhomotopic) ∧ ¬ IsIncompressible middleDisc := by
  have e : middleDisc = BoundaryParallelDisc.disc :=
    Set.ext fun p => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [e]
  have := BoundaryParallelDisc.contractibleSpace
  obtain ⟨f⟩ := BoundaryParallelDisc.nonempty_homeomorph_closedBall
  exact ⟨fun γ => Circle.nullhomotopic_of_contractibleSpace γ,
    not_isIncompressible_of_isBoundaryParallel_disc f BoundaryParallelDisc.isBoundaryParallel⟩

/-- Non-example: the level projective plane `ℝP² × {1 / 2}` of `ℝP² × [0, 1]` is not
incompressible, because projective planes are excluded, although it is a retract, hence
π₁-injective, and satisfies the loop condition, since a null-homotopic simple closed curve of a
projective plane bounds a disc; it is neither a sphere nor a disc. -/
theorem thickProjectivePlane_level_not_isIncompressible :
    IsPi1Injective levelProjectivePlane ∧ IsLoopIncompressible levelProjectivePlane ∧
      ¬ Nonempty (levelProjectivePlane ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ Nonempty (levelProjectivePlane ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      ¬ IsIncompressible levelProjectivePlane := by
  have hπ : IsPi1Injective levelProjectivePlane :=
    isPi1Injective_of_retraction (fun p => (p.1, ⟨1 / 2, by norm_num, by norm_num⟩))
      (by fun_prop) (fun _ => rfl) (fun p hp => Prod.ext rfl (Subtype.ext (Eq.symm hp)))
  have e : levelProjectivePlane ≃ₜ ProjectivePlane :=
    { toFun := fun p => p.1.1
      invFun := fun q => ⟨(q, ⟨1 / 2, by norm_num, by norm_num⟩), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (Eq.symm p.2)))
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hq : ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → levelProjectivePlane,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w :=
    (Surface.exists_antipodal_quotient_congr e).2
      ⟨Quotient.mk antipodalSetoid, isQuotientMap_quotient_mk', fun v w => Quotient.eq⟩
  have hloop : IsLoopIncompressible levelProjectivePlane := by
    obtain ⟨q, hq₁, hq₂⟩ := hq
    exact isLoopIncompressible_of_isPi1Injective hπ fun _ hC =>
      hC.boundsDisk_of_antipodal hq₁ hq₂
  refine ⟨hπ, hloop, fun ⟨f⟩ => ?_, fun ⟨f⟩ => ?_, Manifold3.not_isIncompressible_of_antipodal_quotient hq⟩
  · have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere le_rfl
    exact Surface.not_exists_antipodal_quotient_of_simplyConnectedSpace
      ((Surface.exists_antipodal_quotient_congr f).1 hq)
  · exact Surface.not_exists_antipodal_quotient_of_homeomorph_closedBall ⟨f⟩ hq

/-- Non-example: the level sphere `S² × {1 / 2}` of the thickened sphere `S² × [0, 1]` is not
incompressible, because 2-spheres are excluded altogether, and not only those that bound a
ball.  This sphere is a retract, hence π₁-injective; it satisfies the loop condition, since
every simple closed curve of a sphere bounds a disc; and it bounds no ball: it is not the image
of the boundary sphere under a topological embedding of the closed 3-ball. -/
theorem thickSphere_level_not_isIncompressible :
    IsPi1Injective levelSphere ∧ IsLoopIncompressible levelSphere ∧
      (¬ ∃ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval,
        IsEmbedding b ∧ b '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = levelSphere) ∧
      ¬ IsIncompressible levelSphere := by
  have hπ : IsPi1Injective levelSphere :=
    isPi1Injective_of_retraction (fun p => (p.1, ⟨1 / 2, by norm_num, by norm_num⟩))
      (by fun_prop) (fun _ => rfl) (fun p hp => Prod.ext rfl (Subtype.ext (Eq.symm hp)))
  have hloop : IsLoopIncompressible levelSphere :=
    isLoopIncompressible_of_isPi1Injective hπ fun _ hC =>
      hC.boundsDisk_of_homeomorph ThickSphere.levelHomeomorph fun _ hD =>
        hD.isSimpleClosedCurve.boundsDisk_sphere
  exact ⟨hπ, hloop, ThickSphere.not_exists_isEmbedding_closedBall,
    not_isIncompressible_of_homeomorph_sphere ThickSphere.levelHomeomorph⟩

/-- Non-example, in the boundary: the bottom disc `D² × {0}` of the cylinder `D² × [0, 1]` is not
incompressible, because it is a disc that lies in the boundary.  It satisfies the loop
condition, and it is not boundary-parallel, since the boundary, a surface, holds no product
region over it; but it is isotopic into the boundary, where it already lies, and only this
keeps it from being incompressible. -/
theorem cylinder_bottomDisc_not_isIncompressible :
    IsLoopIncompressible bottomDisc ∧ ¬ IsBoundaryParallel bottomDisc ∧
      IsIsotopicIntoBoundary bottomDisc ∧ ¬ IsIncompressible bottomDisc := by
  have e : bottomDisc ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    { toFun := fun p => p.1.1
      invFun := fun z => ⟨(z, 0), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsub : bottomDisc ⊆
      TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × unitInterval) := fun p hp => by
    rw [TopManifold.boundary_closedBall_prod_unitInterval]
    exact Or.inr (Or.inl hp)
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace bottomDisc := e.contractibleSpace
  exact ⟨(isLoopContractible_of_contractibleSpace
      (S := bottomDisc)).isLoopIncompressible_of_disc ⟨e⟩,
    not_isBoundaryParallel_of_subset_boundary
      (TopManifold.isTopologicalManifold_complexClosedBall.of_homeomorph e.symm)
      ⟨(⟨0, by simp⟩, 0), rfl⟩ hsub,
    isIsotopicIntoBoundary_of_subset_boundary hsub,
    not_isIncompressible_of_subset_boundary_disc e hsub⟩

/-- Non-example, a disc that is pushed into the boundary by an isotopy but by no product region:
the L-shaped disc of the cylinder `D² × [0, 1]`, the half `{im z ≥ 0}` of the bottom face
together with the vertical rectangle `{im z = 0}` over its diameter.  It is a disc whose
boundary circle lies in the boundary of the cylinder, it satisfies the loop condition, it does
not lie in the boundary, and it is not boundary-parallel in the sense of
`Manifold3.IsBoundaryParallel`: a product region would keep its half of the bottom face in the
boundary.  But it is isotopic into the boundary: its half of the bottom face spreads over the
whole face while the rectangle moves into the side.  So it is not incompressible. -/
theorem cylinder_lShapedDisc_not_isIncompressible :
    Nonempty (lShapedDisc ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      (∀ x : lShapedDisc, x ∈ TopManifold.boundary 2 lShapedDisc →
        (x : Metric.closedBall (0 : ℂ) 1 × unitInterval) ∈
          TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × unitInterval)) ∧
      IsLoopIncompressible lShapedDisc ∧ ¬ IsBoundaryParallel lShapedDisc ∧
      ¬ lShapedDisc ⊆ TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × unitInterval) ∧
      IsIsotopicIntoBoundary lShapedDisc ∧ ¬ IsIncompressible lShapedDisc := by
  obtain ⟨e⟩ : Nonempty (lShapedDisc ≃ₜ Metric.closedBall (0 : ℂ) 1) :=
    LShapedDisc.nonempty_homeomorph_closedBall
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace lShapedDisc := e.contractibleSpace
  exact ⟨⟨e⟩, LShapedDisc.mem_boundary_of_mem_boundary,
    (isLoopContractible_of_contractibleSpace
      (S := lShapedDisc)).isLoopIncompressible_of_disc ⟨e⟩,
    LShapedDisc.not_isBoundaryParallel, LShapedDisc.not_subset_boundary,
    LShapedDisc.isIsotopicIntoBoundary,
    not_isIncompressible_of_isIsotopicIntoBoundary_disc e LShapedDisc.isIsotopicIntoBoundary⟩

/-- Example, a disc that meets the boundary off its own boundary circle: the collared disc of
the solid torus `D² × S¹`, the spanning disc `D² × {1}` together with the band
`∂D² × {w | 0 ≤ re w, 0 ≤ im w}` of the boundary torus.  It is a disc, its point `(1, 1)` lies
on the boundary torus without being one of its boundary points, and it is incompressible: its
boundary circle, the meridian `∂D² × {i}`, is not null-homotopic in the boundary torus, so no
isotopy moves the disc into the boundary. -/
theorem solidTorus_collaredDisc_isIncompressible :
    Nonempty (collaredDisc ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      (∃ x : collaredDisc, (x : Metric.closedBall (0 : ℂ) 1 × Circle) ∈
          TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle) ∧
        x ∉ TopManifold.boundary 2 collaredDisc) ∧
      ¬ IsIsotopicIntoBoundary collaredDisc ∧ IsIncompressible collaredDisc :=
  ⟨⟨CollaredDisc.homeomorph⟩, CollaredDisc.exists_mem_boundary_notMem_boundary,
    CollaredDisc.not_isIsotopicIntoBoundary, CollaredDisc.isIncompressible⟩

/-- Example, a disc that cannot be pushed into the boundary although its boundary circle bounds
a disc there: the hemisphere of radius `2` about the origin in the closed half-space `x₀ ≥ 0` of
`ℝ³` with the point `(1, 0, 0)` removed.  It is a disc, its boundary circle is the boundary
circle of an embedded disc `f` of the boundary plane, and every loop of the boundary plane is
null-homotopic there; but the hemisphere and the disc in the plane enclose the puncture, so no
isotopy moves the hemisphere into the boundary, and it is incompressible. -/
theorem puncturedHalfSpace_hemisphere_isIncompressible :
    Nonempty (puncturedHalfSpaceHemisphere ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      (∃ f : Metric.closedBall (0 : ℂ) 1 → puncturedHalfSpace, IsEmbedding f ∧
        (∀ z, f z ∈ TopManifold.boundary 3 puncturedHalfSpace) ∧
        f '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
          Subtype.val '' TopManifold.boundary 2 puncturedHalfSpaceHemisphere) ∧
      (∀ γ : C(Circle, TopManifold.boundary 3 puncturedHalfSpace), γ.Nullhomotopic) ∧
      ¬ IsIsotopicIntoBoundary puncturedHalfSpaceHemisphere ∧
      IsIncompressible puncturedHalfSpaceHemisphere := by
  have hnot : ¬ IsIsotopicIntoBoundary PuncturedHalfSpace.hemisphere :=
    fun ⟨h, hc, _, h0, h1, hb⟩ => PuncturedHalfSpace.not_exists_push h hc h0 h1 hb
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace PuncturedHalfSpace.hemisphere :=
    PuncturedHalfSpace.homeomorph.contractibleSpace
  exact ⟨⟨PuncturedHalfSpace.homeomorph⟩,
    ⟨PuncturedHalfSpace.flat, PuncturedHalfSpace.isEmbedding_flat,
      PuncturedHalfSpace.flat_mem_boundary, PuncturedHalfSpace.flat_image_circle⟩,
    fun γ => @Circle.nullhomotopic_of_contractibleSpace _ _
      PuncturedHalfSpace.contractibleSpace_boundary γ, hnot,
    IsLoopContractible.isIncompressible_of_disc
      (isLoopContractible_of_contractibleSpace (S := PuncturedHalfSpace.hemisphere))
      PuncturedHalfSpace.isSurfaceIn_hemisphere ⟨PuncturedHalfSpace.homeomorph⟩ hnot⟩

/-- Example with two components, the incompressible boundary of a 3-manifold: the two boundary
tori `T² × {0, 1}` of the thickened torus `T² × [0, 1]`, taken together, are incompressible,
although their union is not connected: each component is a torus, and the union satisfies the
loop condition, since the boundary circle of a disc lies on one of the two tori, onto which the
thickened torus retracts. -/
theorem thickTorus_boundary_isIncompressible :
    ¬ IsConnected thickTorusBoundary ∧ IsIncompressible thickTorusBoundary := by
  have hM : TopManifold.IsTopologicalManifold 3 ((Circle × Circle) × unitInterval) :=
    TopManifold.isTopologicalManifold_torus.prod_one
      TopManifold.isTopologicalManifold_unitInterval
  have hsurf : TopManifold.IsTopologicalManifold 2 thickTorusBoundary := by
    have h := hM.boundary.1
    rwa [TopManifold.boundary_torus_prod_unitInterval] at h
  -- the level is a continuous function with the two values `0` and `1` on the union
  have hivt : ∀ {X : Type} [TopologicalSpace X] {A : Set X}, IsPreconnected A →
      ∀ f : X → ℝ, Continuous f → (∀ x ∈ A, f x = 0 ∨ f x = 1) →
      ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
    intro X _ A hA f hf h01 x hx y hy
    by_contra hne
    have himg := hA.image f hf.continuousOn
    have key : ∀ a ∈ A, ∀ b ∈ A, f a = 0 → f b = 1 → False := by
      intro a ha b hb h0 h1
      obtain ⟨c, hc, hc2⟩ := himg.Icc_subset ⟨a, ha, h0⟩ ⟨b, hb, h1⟩
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      rcases h01 c hc with h | h <;> rw [h] at hc2 <;> norm_num at hc2
    rcases h01 x hx with h | h <;> rcases h01 y hy with h' | h'
    · exact hne (h.trans h'.symm)
    · exact key x hx y hy h h'
    · exact key y hy x hx h' h
    · exact hne (h.trans h'.symm)
  have hlevel : ∀ p ∈ thickTorusBoundary, ((p.2 : unitInterval) : ℝ) = 0 ∨
      ((p.2 : unitInterval) : ℝ) = 1 := fun p hp =>
    hp.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
  have hnc : ¬ IsConnected thickTorusBoundary := fun hc => by
    have h := hivt hc.isPreconnected (fun p => ((p.2 : unitInterval) : ℝ)) (by fun_prop) hlevel
      ((1, 1), 0) (Or.inl rfl) ((1, 1), 1) (Or.inr rfl)
    norm_num at h
  have hcontr : IsLoopContractible thickTorusBoundary := by
    intro d hd hS
    have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ thickTorusBoundary :=
      fun z hz => by
        have : z ∈ d ⁻¹' thickTorusBoundary := by rw [hS]; exact hz
        exact this
    have hc : ‖(((⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) : ℂ)‖ = 1 := by simp
    refine ⟨fun z => ((d z).1, (d ⟨1, by simp⟩).2), by fun_prop, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact hmem _ hc
    · have h := hivt isPreconnected_unitCircle_closedBall
        (fun z => (((d z).2 : unitInterval) : ℝ)) (by fun_prop)
        (fun z hz => hlevel _ (hmem z hz)) ⟨1, by simp⟩ hc z hz
      exact Prod.ext rfl (Subtype.ext h)
  let f : (Circle × Circle) ⊕ (Circle × Circle) ≃ thickTorusBoundary :=
    { toFun := Sum.elim (fun q => ⟨(q, 0), Or.inl rfl⟩) (fun q => ⟨(q, 1), Or.inr rfl⟩)
      invFun := fun p => if p.1.2 = 0 then Sum.inl p.1.1 else Sum.inr p.1.1
      left_inv := by rintro (q | q) <;> simp
      right_inv := by
        rintro ⟨⟨q, t⟩, ht | ht⟩
        · have ht' : t = 0 := ht
          subst ht'
          simp
        · have ht' : t = 1 := ht
          subst ht'
          simp }
  have hf : Continuous f :=
    Continuous.sumElim (Continuous.subtype_mk (by fun_prop) _)
      (Continuous.subtype_mk (by fun_prop) _)
  have hloop : IsLoopIncompressible thickTorusBoundary :=
    hcontr.isLoopIncompressible fun _ hC =>
      hC.boundsDisk_of_homeomorph hf.homeoOfEquivCompactToT2.symm fun _ hD =>
        hD.boundsDisk_sum (fun _ h => h.boundsDisk_torus) (fun _ h => h.boundsDisk_torus)
  have hR : IsSurfaceIn thickTorusBoundary := ⟨hM, hsurf,
    fun x _ => by rw [TopManifold.boundary_torus_prod_unitInterval]; exact x.2,
    (isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const)⟩
  refine ⟨hnc, isIncompressible_of_forall_component_torus hR ⟨((1, 1), 0), Or.inl rfl⟩
    (fun p hp => ?_) hloop⟩
  -- the component of a point is the level torus through it
  have hC : connectedComponentIn thickTorusBoundary p = {q | q.2 = p.2} := by
    refine subset_antisymm (fun q hq => Subtype.ext ?_) ?_
    · exact hivt isPreconnected_connectedComponentIn (fun p => ((p.2 : unitInterval) : ℝ))
        (by fun_prop) (fun z hz => hlevel z (connectedComponentIn_subset _ _ hz)) q hq p
        (mem_connectedComponentIn hp)
    · have himg : {q : (Circle × Circle) × unitInterval | q.2 = p.2} =
          Set.range fun a : Circle × Circle => (a, p.2) :=
        Set.ext fun q => ⟨fun h => ⟨q.1, Prod.ext rfl (h : q.2 = p.2).symm⟩,
          by rintro ⟨a, rfl⟩; rfl⟩
      have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      refine IsPreconnected.subset_connectedComponentIn ?_ rfl fun q hq => ?_
      · rw [himg]
        exact isPreconnected_range (by fun_prop)
      · exact hp.imp (fun h => (hq : q.2 = p.2).trans h) fun h => (hq : q.2 = p.2).trans h
  rw [hC]
  exact ⟨{ toFun := fun q => q.1.1
           invFun := fun a => ⟨(a, p.2), rfl⟩
           left_inv := fun q => Subtype.ext (Prod.ext rfl (Eq.symm q.2))
           right_inv := fun a => rfl
           continuous_toFun := by fun_prop
           continuous_invFun := by fun_prop }⟩

/-- Example with several components: two tori, one in each of two copies of the 3-torus, are
incompressible taken together. -/
theorem twoTori_isIncompressible :
    IsIncompressible
      ((Set.univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)) :=
  Slice.isIncompressible_torus_sum_torus 1

/-- Non-example, an excluded component: the torus slice of a 3-torus together with the sphere
slice of `S² × S¹` is a surface in a 3-manifold that satisfies the loop condition and is not
connected, so it is itself none of the excluded surfaces; it is not incompressible, because one
of its components is a sphere. -/
theorem torusAndSphere_not_isIncompressible :
    TopManifold.IsProperSubmanifold 3 2
        ((Set.univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
          ({1} : Set Circle)) ∧
      IsLoopIncompressible
        ((Set.univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
          ({1} : Set Circle)) ∧
      ¬ IsConnected
        ((Set.univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
          ({1} : Set Circle)) ∧
      ¬ IsIncompressible
        ((Set.univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
          ({1} : Set Circle)) :=
  have := connectedSpace_sphere_two
  ⟨isProperSubmanifold_slice (exists_chart_sum exists_chart_torus_plane exists_chart_sphere_plane) 1,
    Slice.isLoopIncompressible_sum_prod_singleton _ _ 1 (fun _ h => h.boundsDisk_torus)
      (fun _ h => h.isSimpleClosedCurve.boundsDisk_sphere),
    Slice.not_isConnected_sum_prod_singleton _ _ 1,
    Slice.not_isIncompressible_torus_sum_sphere 1⟩

/-- Non-example, not a closed subset: the open middle disc `{|z| < 1} × {1 / 2}` of the cylinder
`D² × [0, 1]` is connected and satisfies the loop condition, every simple closed curve of an
open disc bounding a disc in it.  It is not incompressible: a surface in a 3-manifold is a
closed subset, and this disc does not contain the point `(1, 1 / 2)` of its closure. -/
theorem cylinder_openDisc_not_isIncompressible :
    IsConnected openDisc ∧ IsLoopIncompressible openDisc ∧ ¬ IsIncompressible openDisc := by
  have e : openDisc ≃ₜ ℂ := openDiscHomeomorph.trans Homeomorph.unitBall.symm
  have : ContractibleSpace openDisc := e.contractibleSpace
  have hball : ConnectedSpace (Metric.ball (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  refine ⟨isConnected_iff_connectedSpace.2
      (openDiscHomeomorph.symm.surjective.connectedSpace openDiscHomeomorph.symm.continuous),
    isLoopContractible_of_contractibleSpace.isLoopIncompressible_of_plane ⟨e⟩, fun h => ?_⟩
  have hc : IsClosed openDisc := isClosed_of_isIncompressible h
  let g : unitInterval → Metric.closedBall (0 : ℂ) 1 × unitInterval := fun t =>
    (⟨((t : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact t.2.2⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hg : Continuous g := by fun_prop
  have hpre : g ⁻¹' openDisc = {1}ᶜ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, -⟩ rfl
      simp [g] at ht
    · intro ht
      refine ⟨?_, rfl⟩
      change ‖((t : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact lt_of_le_of_ne t.2.2 fun h1 => ht (Subtype.ext h1)
  have hopen : IsOpen ({1} : Set unitInterval) := by
    have := (hc.preimage hg).isOpen_compl
    rwa [hpre, compl_compl] at this
  rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h0 | h0
  · exact Set.singleton_ne_empty _ h0
  · have : (0 : unitInterval) ∈ ({1} : Set unitInterval) := h0 ▸ Set.mem_univ _
    exact zero_ne_one (Set.mem_singleton_iff.1 this)

/-- Non-example, not a surface: the whole of `ℝ³`, as a subset of itself, is connected, it
satisfies the loop condition, since no disc meets it in its boundary circle only, and it is none
of the excluded surfaces, which are compact; it is not incompressible, because it is not a
surface. -/
theorem euclideanSpace_univ_not_isIncompressible :
    IsLoopIncompressible (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ TopManifold.IsTopologicalManifold 2 ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ IsIncompressible (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hns : ¬ TopManifold.IsTopologicalManifold 2
      ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := fun h =>
    absurd (TopManifold.isTopologicalManifold_euclideanSpace_iff.1
      (h.of_homeomorph (Homeomorph.Set.univ _))) (by norm_num)
  refine ⟨fun d _ hS => ?_, hns, fun h => hns h.2.1⟩
  have h0 : (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      d ⁻¹' (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := Set.mem_univ _
  rw [hS] at h0
  exact absurd h0 (by simp)

/-- Non-example, off the boundary: the closed unit disc `D² × {1}` of the open solid torus
`ℂ × S¹` is not incompressible, because its boundary circle does not lie in the boundary of the
ambient space, which is empty; yet the open solid torus is a 3-manifold, the disc is a surface,
it satisfies the loop condition, and it is a disc that is not boundary-parallel. -/
theorem openSolidTorus_unitDisc_not_isIncompressible :
    TopManifold.IsTopologicalManifold 3 (ℂ × Circle) ∧
      TopManifold.IsTopologicalManifold 2 openSolidTorusDisc ∧
      IsLoopIncompressible openSolidTorusDisc ∧ ¬ IsBoundaryParallel openSolidTorusDisc ∧
      ¬ IsIncompressible openSolidTorusDisc := by
  have e : openSolidTorusDisc ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    { toFun := fun p => ⟨p.1.1, mem_closedBall_zero_iff.2 p.2.1⟩
      invFun := fun z => ⟨((z : ℂ), 1), mem_closedBall_zero_iff.1 z.2, rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace openSolidTorusDisc := e.contractibleSpace
  refine ⟨⟨inferInstance, inferInstance, fun p => Or.inl
      (TopManifold.exists_chart_prod (k := 2) (m := 1)
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, Set.mem_univ _⟩
        (TopManifold.exists_chart_circle p.2))⟩,
    TopManifold.isTopologicalManifold_complexClosedBall.of_homeomorph e.symm,
    (isLoopContractible_of_contractibleSpace
      (S := openSolidTorusDisc)).isLoopIncompressible_of_disc ⟨e⟩, fun h => ?_, fun h => ?_⟩
  · have h' : IsBoundaryParallelRel (TopManifold.boundary 3 (ℂ × Circle)) openSolidTorusDisc := h
    rw [TorusBoundary.boundary_complex_prod_circle] at h'
    exact Slice.not_isBoundaryParallelRel_empty ⟨(0, 1), by simp [openSolidTorusDisc]⟩ h'
  · have hx : e.symm ⟨1, by simp⟩ ∈ TopManifold.boundary 2 openSolidTorusDisc := by
      rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding,
        e.apply_symm_apply, TopManifold.boundary_complexClosedBall]
      simp
    have hM := h.2.2.1 _ hx
    rw [TorusBoundary.boundary_complex_prod_circle] at hM
    exact hM

/-- Non-example, not a surface: the torus of radius `1 / 2` together with the core circle of
the solid torus satisfies the loop condition, although the torus alone does not (every disc
that spans the meridian of the torus crosses the core, and a compressing disc may meet the
subset only along its boundary); but it is not incompressible, because it is not a surface: the
core circle is an open part of it of dimension `1`. -/
theorem halfTorus_union_coreCircle_not_isIncompressible :
    IsLoopIncompressible (halfTorus ∪ coreCircle) ∧
      ¬ TopManifold.IsTopologicalManifold 2 ↥(halfTorus ∪ coreCircle) ∧
      ¬ IsIncompressible (halfTorus ∪ coreCircle) := by
  suffices hns : ¬ TopManifold.IsTopologicalManifold 2 ↥(halfTorus ∪ coreCircle) from
    ⟨InnerTorus.isLoopIncompressible_union_core, hns, fun h => hns h.2.1⟩
  intro h
  let U : Set ↥(halfTorus ∪ coreCircle) :=
    {p | ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ < 1 / 4}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hzero : ∀ p : U, ((p : ↥(halfTorus ∪ coreCircle)).1.1 : ℂ) = 0 := by
    rintro ⟨⟨p, hp | hp⟩, hpU⟩
    · have h1 : ‖(p.1 : ℂ)‖ = 1 / 2 := hp
      have h2 : ‖(p.1 : ℂ)‖ < 1 / 4 := hpU
      rw [h1] at h2
      norm_num at h2
    · exact hp
  have e : U ≃ₜ Circle :=
    { toFun := fun p => p.1.1.2
      invFun := fun u => ⟨⟨(⟨0, by simp⟩, u), Or.inr rfl⟩, by simp [U]⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (hzero p).symm) rfl))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 : TopManifold.IsTopologicalManifold 2 Circle := (h.of_isOpen hU).of_homeomorph e
  exact absurd (TopManifold.isTopologicalManifold_circle.dim_unique h2) (by norm_num)

/-- Non-example: the torus of radius `1 / 2` together with the core circle is not
π₁-injective, so for subsets that are not surfaces the loop condition is weaker than
injectivity on fundamental groups. -/
theorem halfTorus_union_coreCircle_not_isPi1Injective :
    ¬ IsPi1Injective (halfTorus ∪ coreCircle) := fun h =>
  InnerTorus.not_injective_map_fundamentalGroup_union_core (h _)

/-- Non-example, not in a 3-manifold: the torus factor `T² × {(1, 1)}` of the 4-torus `T² × T²`
is a retract, hence π₁-injective, and it satisfies the loop condition; it is not incompressible,
because the 4-torus is not a 3-manifold. -/
theorem fourTorus_fourTorusFactor_not_isIncompressible :
    IsPi1Injective fourTorusFactor ∧ IsLoopIncompressible fourTorusFactor ∧
      ¬ IsIncompressible fourTorusFactor := by
  have e : fourTorusFactor ≃ₜ Circle × Circle :=
    { toFun := fun p => p.1.1
      invFun := fun q => ⟨(q, (1, 1)), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2))
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hπ : IsPi1Injective fourTorusFactor :=
    isPi1Injective_of_retraction (fun p => (p.1, (1, 1))) (by fun_prop) (fun _ => rfl)
      (fun p hp => Prod.ext rfl (Eq.symm hp))
  refine ⟨hπ, hπ.isLoopContractible.isLoopIncompressible_of_torus ⟨e⟩, fun h => ?_⟩
  obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 2) (m := 2)
    (TopManifold.exists_chart_circle_prod_circle (1, 1))
    (TopManifold.exists_chart_circle_prod_circle (1, 1))
  have := h.1.eq_of_mem_source Θ hΘ
  omega

/-- Non-example, not in a manifold: the torus slice `S¹ × S¹ × {1}` of the disjoint union
`T³ ⊔ {pt}` of the 3-torus and a point is a surface and satisfies the loop condition, as it does
in the 3-torus; it is not incompressible, because the disjoint union is not a 3-manifold: its
isolated point has no chart. -/
theorem torusPointSum_slice_not_isIncompressible :
    ¬ TopManifold.IsTopologicalManifold 3 TorusPointSum ∧
      TopManifold.IsTopologicalManifold 2 TorusPointSum.slice ∧
      IsLoopIncompressible TorusPointSum.slice ∧ ¬ IsIncompressible TorusPointSum.slice :=
  ⟨TorusPointSum.not_isTopologicalManifold, TorusPointSum.slice_clauses.1,
    TorusPointSum.slice_clauses.2.2.2.2.2.2.2, TorusPointSum.not_isIncompressible_slice⟩

/-- Non-example, one boundary circle off the boundary: the radial annulus `[0, 1] × S¹` of the
solid torus, spanned between the core circle and a longitude, is a retract, hence π₁-injective,
and it satisfies the loop condition; it is a surface and none of the excluded ones.  It is not
incompressible: the core circle is a boundary circle of the annulus that lies in the interior of
the solid torus, although the other boundary circle lies in the boundary torus. -/
theorem solidTorus_radialAnnulus_not_isIncompressible :
    IsPi1Injective radialAnnulus ∧ IsLoopIncompressible radialAnnulus ∧
      TopManifold.IsTopologicalManifold 2 radialAnnulus ∧ ¬ IsIncompressible radialAnnulus := by
  have hmem : ∀ t : unitInterval,
      (((t : ℝ) : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2
  have hre : ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ).re ≤ 1 := fun z =>
    (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2)
  let e : radialAnnulus ≃ₜ Circle × unitInterval :=
    { toFun := fun p => (p.1.2, ⟨(p.1.1 : ℂ).re, p.2.2, hre p.1.1⟩)
      invFun := fun q => ⟨(⟨((q.2 : ℝ) : ℂ), hmem q.2⟩, q.1), Complex.ofReal_im _,
        by rw [Complex.ofReal_re]; exact q.2.2.1⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext
        (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans p.2.1.symm))) rfl)
      right_inv := fun q => Prod.ext rfl (Subtype.ext (Complex.ofReal_re _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hπ : IsPi1Injective radialAnnulus := by
    refine isPi1Injective_of_retraction
      (fun p => (⟨((Set.projIcc (0 : ℝ) 1 zero_le_one (p.1 : ℂ).re : ℝ) : ℂ), hmem _⟩, p.2))
      (by fun_prop) (fun p => ⟨Complex.ofReal_im _, ?_⟩) (fun p hp => ?_)
    · change 0 ≤ (((Set.projIcc (0 : ℝ) 1 zero_le_one (p.1 : ℂ).re : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]
      exact (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1
    · refine Prod.ext (Subtype.ext ?_) rfl
      change (((Set.projIcc (0 : ℝ) 1 zero_le_one (p.1 : ℂ).re : ℝ) : ℂ)) = (p.1 : ℂ)
      rw [Set.projIcc_of_mem zero_le_one ⟨hp.2, hre p.1⟩]
      exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hp.1.symm)
  have hS : TopManifold.IsTopologicalManifold 2 radialAnnulus :=
    (TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval).of_homeomorph e.symm
  refine ⟨hπ, hπ.isLoopContractible.isLoopIncompressible_of_circle_prod Set.ordConnected_Icc ⟨e⟩,
    hS, fun h => ?_⟩
  -- the point `(0, 1)` of the core circle is a boundary point of the annulus
  let x : radialAnnulus := e.symm (1, 0)
  have hx : x ∈ TopManifold.boundary 2 radialAnnulus := by
    rw [← TopManifold.preimage_boundary e, Set.mem_preimage, e.apply_symm_apply,
      TopManifold.boundary_circle_prod_unitInterval]
    exact Or.inl rfl
  have hxM := h.2.2.1 x hx
  rw [TopManifold.boundary_solidTorus] at hxM
  have h0 : ‖(((0 : unitInterval) : ℝ) : ℂ)‖ = 1 := hxM
  norm_num at h0

end Examples

section KnotExteriors

/-- Example (a knot exterior). In the exterior of the zero-framed tube of the trefoil knot
`T(2, 3)` of the 3-sphere, the boundary torus is an incompressible surface: no disc of the
exterior compresses it, the knot being knotted. -/
theorem trefoilExterior_boundaryTorus_isIncompressible :
    IsIncompressible
      (TopManifold.boundary 3 ↥(Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).exterior) :=
  Knot.TorusKnotTube.isIncompressible_boundary_exterior_two_three _ _

/-- Example (a knot exterior). The boundary torus of the exterior of the trefoil knot is
injective on fundamental groups. -/
theorem trefoilExterior_boundaryTorus_isPi1Injective :
    IsPi1Injective
      (TopManifold.boundary 3 ↥(Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).exterior) :=
  Knot.TorusKnotTube.isPi1Injective_boundary_exterior_two_three _ _

/-- Non-example (the unknot). The boundary torus of the exterior `x₂² + x₃² ≥ 1/2` of the great
circle of the 3-sphere, a solid torus, is not injective on fundamental groups. -/
theorem unknotExterior_boundaryTorus_not_isPi1Injective :
    ¬ IsPi1Injective (TopManifold.boundary 3
      ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  Surgery.Unknot.not_isPi1Injective_boundary_exterior

end KnotExteriors

end IncompressibleSanity

end Manifold3

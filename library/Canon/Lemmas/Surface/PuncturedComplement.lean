/-
Surfaces with charts in the closed half-plane: the type of the interior, and the torus minus one
point.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.FinitePieces
import Canon.Surface.BoundaryComponents

/-!
# Closed surfaces minus finitely many points, and the once-punctured torus

A closed surface of genus `g` minus a finite set of `n` points is a surface of genus `g` with `n`
punctures.  For a surface `S` with charts in the closed half-plane, the type of the interior and
the number of boundary components depend only on the topology of `S`, and a surface whose
interior has a type is connected.  The torus minus one point, as a surface with charts in the
half-plane, has no boundary, and its interior is a closed surface of genus one minus one point
and of no other genus and number of punctures.

## Main results

* `Surface.IsOfType.compl_of_closed`: a closed surface of genus `g` minus a finite set `P` has
  type `(g, 0, |P|)`.
* `Surface.isOfType_interior_congr`: homeomorphic surfaces have interiors of the same type.
* `Surface.connectedSpace_of_isOfType_interior`: a surface whose interior has a type is connected.
* `Surface.numBoundaryComponents_congr`: homeomorphic spaces have the same number of boundary
  components.
* `Surface.numBoundaryComponents_opens_of_boundary_eq_empty`: an open subset of a surface without
  boundary has no boundary component.
* `Surface.isOfType_interior_torus_compl_singleton`,
  `Surface.eq_one_of_isOfType_interior_torus_compl_singleton`: the interior of the torus minus one
  point has type `(1, 0, 1)`, and a type `(g, n, p)` only for `g = 1` and `p = 1`.
-/

open Set Metric Topology Manifold

open scoped Manifold ContDiff

universe u

namespace Surface

/-- **A closed surface minus finitely many points.**  A closed surface of genus `g` minus a
finite set `P` of points is a surface of genus `g` without boundary and with as many punctures
as `P` has points. -/
theorem IsOfType.compl_of_closed {K : Type*} [TopologicalSpace K] {g : ℕ}
    (h : IsOfType K g 0 0) {P : Set K} (hP : P.Finite) : IsOfType ↥(Pᶜ) g 0 P.ncard := by
  classical
  obtain ⟨D, P₀, -, -, -, hcard, ⟨e⟩⟩ := h
  obtain rfl : P₀ = ∅ := Finset.card_eq_zero.1 hcard
  have huniv : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      univ := by
    simp
  let e' : K ≃ₜ standard g := e.trans ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _))
  refine ⟨D, hP.toFinset.image e', fun j => Fin.elim0 j, fun i => Fin.elim0 i,
    fun j => Fin.elim0 j, ?_, ⟨e'.subtype fun x => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ e'.injective, ← ncard_eq_toFinset_card _ hP]
  · simp [e'.injective.eq_iff]

/-- Homeomorphic surfaces with charts in the closed half-plane have interiors of the same
type. -/
theorem isOfType_interior_congr {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) S']
    (e : S ≃ₜ S') {g n p : ℕ} (h : IsOfType ↥((𝓡∂ 2).interior S) g n p) :
    IsOfType ↥((𝓡∂ 2).interior S') g n p := by
  have e1 : {x : S // IsPlanarAt x} ≃ₜ {x : S' // IsPlanarAt x} :=
    e.subtype fun _ => (isPlanarAt_homeomorph_iff e).symm
  have h1 := h.of_homeomorph
    (Homeomorph.setCongr (interior_eq_setOf_isPlanarAt (𝓡∂ 2) (S := S) (by simp)))
  exact (h1.of_homeomorph e1).of_homeomorph
    (Homeomorph.setCongr (interior_eq_setOf_isPlanarAt (𝓡∂ 2) (S := S') (by simp))).symm

/-- A surface with charts in the closed half-plane whose interior is a surface of some type is
connected: the interior is connected and dense. -/
theorem connectedSpace_of_isOfType_interior {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] {g n p : ℕ}
    (h : IsOfType ↥((𝓡∂ 2).interior S) g n p) : ConnectedSpace S := by
  have h1 : ConnectedSpace ↥((𝓡∂ 2).interior S) := h.connectedSpace
  have h2 : IsConnected ((𝓡∂ 2).interior S) := isConnected_iff_connectedSpace.2 h1
  have h3 : IsConnected (closure ((𝓡∂ 2).interior S)) := h2.closure
  rw [((𝓡∂ 2).dense_interior (M := S)).closure_eq] at h3
  exact connectedSpace_iff_univ.2 h3

/-- Homeomorphic spaces have the same number of boundary components. -/
theorem numBoundaryComponents_congr {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') : numBoundaryComponents S = numBoundaryComponents S' := by
  have h : e '' TopManifold.boundary 2 S = TopManifold.boundary 2 S' :=
    TopManifold.image_boundary e
  unfold numBoundaryComponents
  rw [← h]
  exact FinitePieces.card_connectedComponents_congr (e.image (TopManifold.boundary 2 S))

/-! ### Open subsets -/

section Opens

variable {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- The boundary of an open subset of a surface is the part of the boundary of the surface that
lies in it. -/
theorem boundary_opens (U : TopologicalSpace.Opens K) :
    TopManifold.boundary 2 ↥U = Subtype.val ⁻¹' (𝓡∂ 2).boundary K := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.boundary_subtype_of_isOpen U.isOpen

/-- An open subset of a surface without boundary has no boundary component. -/
theorem numBoundaryComponents_opens_of_boundary_eq_empty (U : TopologicalSpace.Opens K)
    (h : (𝓡∂ 2).boundary K = ∅) : numBoundaryComponents ↥U = 0 := by
  unfold numBoundaryComponents
  rw [boundary_opens, h, preimage_empty]
  have : IsEmpty (ConnectedComponents ↥(∅ : Set ↥U)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.2 inferInstance
  exact Nat.card_of_isEmpty

end Opens

/-! ### The torus minus one point -/

/-- The torus with charts in the half-plane is a closed surface of genus one. -/
theorem isOfType_torusOverHalfSpace : IsOfType TorusOverHalfSpace 1 0 0 :=
  isOfType_torus.of_homeomorph TorusOverHalfSpace.ofProd.toHomeomorph

/-- The interior of the torus minus one point is a closed surface of genus one minus one
point. -/
theorem isOfType_interior_torus_compl_singleton (p : TorusOverHalfSpace)
    (U : TopologicalSpace.Opens TorusOverHalfSpace)
    (hU : (U : Set TorusOverHalfSpace) = {p}ᶜ) :
    IsOfType ↥((𝓡∂ 2).interior ↥U) 1 0 1 := by
  have h1 : IsOfType ↥({p}ᶜ : Set TorusOverHalfSpace) 1 0 1 := by
    simpa using isOfType_torusOverHalfSpace.compl_of_closed (finite_singleton p)
  have h2 : IsOfType ↥U 1 0 1 := h1.of_homeomorph (Homeomorph.setCongr hU).symm
  simpa using h2.interior (𝓡∂ 2) (by simp)

/-- The interior of the torus minus one point is a surface of genus `g` with `q` punctures only
for `g = 1` and `q = 1`: the genus of a surface is determined, and so is the number of punctures,
the number of points that compactify it. -/
theorem eq_one_of_isOfType_interior_torus_compl_singleton (p : TorusOverHalfSpace)
    (U : TopologicalSpace.Opens TorusOverHalfSpace) (hU : (U : Set TorusOverHalfSpace) = {p}ᶜ)
    {g n q : ℕ} (h : IsOfType ↥((𝓡∂ 2).interior ↥U) g n q) : g = 1 ∧ q = 1 := by
  have h₁ := isOfType_interior_torus_compl_singleton p U hU
  refine ⟨h.genus_unique h₁, ?_⟩
  obtain ⟨D, P, hD, -, hDP, hq, ⟨e⟩⟩ := h
  obtain ⟨D', P', hD', -, hDP', hq', ⟨e'⟩⟩ := h₁
  have : CompactSpace (standard g) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  have : CompactSpace (standard 1) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier 1)
  have hcard := ncard_eq_of_homeomorph_compl_discs D (P : Set (standard g)) D'
    (P' : Set (standard 1)) hD hD' P.finite_toSet P'.finite_toSet hDP hDP'
    (fun x _ => StandardModel.exists_chart g x) (fun x _ => StandardModel.exists_chart 1 x)
    (e.symm.trans e')
  rw [ncard_coe_finset, ncard_coe_finset] at hcard
  rw [← hq, ← hq', hcard]

end Surface

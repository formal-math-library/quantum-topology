/-
Relative top classes of a compact manifold with connected interior.
-/
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Ends
import Canon.Lemmas.TopManifold.Boundary

/-!
# Relative top classes at one interior point

A relative class of top degree of a compact manifold with connected interior is detected at any
one interior point.

## Main results

* `Manifold3.GromovThurston.relativeHomology_eq_zero_of_local`: detection at one point.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u v

namespace Manifold3.GromovThurston

variable {M : Type u} [TopologicalSpace M] {n : ℕ}

/-- The restriction of a class modulo the boundary to an interior point. -/
def restrictLocal (R : Type v) [CommRing R] {y : M} (hy : y ∉ manifoldBoundary (n + 1) M) :
    relativeHomology R (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) ⟶
      homologyAlong R ({y} : Set M) (n + 1) :=
  relativeHomology.map R (ContinuousMap.id M) (subset_univ _) (subset_univ ({y}ᶜ : Set M))
    (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val (B := manifoldBoundary (n + 1) M) ⟨y, hy⟩)
    (n + 1)

/-- The half-space charts at interior points avoid the bounding hyperplane. -/
theorem pos_of_notMem_boundary (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    {y : M} (hy : y ∈ Φ.source) (hyY : y ∉ manifoldBoundary (n + 1) M) : 0 < (Φ y).1 0 :=
  lt_of_le_of_ne (Φ y).2 fun h => hyY ⟨Φ, hy, h.symm⟩

/-- **Detection at one point.**  A class modulo the boundary of a compact manifold with connected
interior that vanishes at one interior point is zero. -/
theorem relativeHomology_eq_zero_of_local [CompactSpace M] {R : Type v} [CommRing R]
    (hM : IsTopologicalManifold (n + 1) M)
    (hconn : IsPreconnected (manifoldBoundary (n + 1) M)ᶜ) {x : M}
    (hx : x ∉ manifoldBoundary (n + 1) M)
    (w : relativeHomology R (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1))
    (hw : (restrictLocal R hx).hom w = 0) : w = 0 := by
  have := hM.t2Space
  let Y : Set M := manifoldBoundary (n + 1) M
  have hYc : IsClosed Y :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  let Z : Set M := {y | ∃ hy : y ∉ Y, (restrictLocal R hy).hom w = 0}
  have hloc : ∀ y ∉ Y, ∃ A ∈ 𝓝 y, A ⊆ Yᶜ ∧ ∀ y' ∈ A, y' ∈ Z ↔ y ∈ Z := by
    intro y hy
    obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
    let φ : Φ.source → EuclideanHalfSpace (n + 1) := fun z => Φ z
    have hφ : IsOpenEmbedding φ := Φ.isOpenEmbedding_restrict
    obtain ⟨A, hA, hAy, hAY⟩ :=
      exists_mem_chartConvexPieces_mem_nhds Φ.open_source hφ ⟨y, hΦ⟩ hYc.isOpen_compl hy
    obtain ⟨K, hK', hKc, hKU, rfl⟩ := hA
    have hpos : ∀ p ∈ K, 0 < p.1 0 := fun p hp => by
      obtain ⟨u, rfl⟩ := hKU hp
      exact pos_of_notMem_boundary Φ u.2 (hAY ⟨u, hp, rfl⟩)
    have hm : MapsTo (ContinuousMap.id M) Y (Subtype.val '' (φ ⁻¹' K))ᶜ :=
      fun z hz h => hAY h hz
    have key : ∀ p (hp : p ∈ Subtype.val '' (φ ⁻¹' K)), p ∈ Z ↔
        (relativeHomology.map R (ContinuousMap.id M) (subset_univ Y)
          (subset_univ (Subtype.val '' (φ ⁻¹' K))ᶜ) (mapsTo_univ _ _) hm (n + 1)).hom w = 0 := by
      intro p hp
      have hiso : IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hp) (n + 1)) :=
        homologyAlong.isIso_restrict_singleton_of_convex_of_interior R Φ.open_source φ hφ hK' hKc
          hKU hpos hp (n + 1)
      have hmap : ∀ hpY : p ∉ Y, (homologyAlong.restrict R (singleton_subset_iff.2 hp) (n + 1)).hom
          ((relativeHomology.map R (ContinuousMap.id M) (subset_univ Y)
            (subset_univ (Subtype.val '' (φ ⁻¹' K))ᶜ) (mapsTo_univ _ _) hm (n + 1)).hom w) =
            (restrictLocal R hpY).hom w := fun hpY =>
        congrArg (fun f => f.hom w) (relativeHomology.map_id_comp_map_id R (subset_univ Y)
          (subset_univ (Subtype.val '' (φ ⁻¹' K))ᶜ) (subset_univ ({p}ᶜ : Set M)) (mapsTo_univ _ _)
          hm (mapsTo_univ _ _) _ (mapsTo_univ _ _) _ (n + 1))
      constructor
      · rintro ⟨hpY, h0⟩
        exact (ConcreteCategory.bijective_of_isIso
          (homologyAlong.restrict R (singleton_subset_iff.2 hp) (n + 1))).1
            (((hmap hpY).trans h0).trans (map_zero _).symm)
      · intro h0
        exact ⟨hAY hp, (hmap (hAY hp)).symm.trans ((congrArg _ h0).trans (map_zero _))⟩
    exact ⟨_, hAy, hAY, fun y' hy' => (key y' hy').trans (key y (mem_of_mem_nhds hAy)).symm⟩
  have hopen : IsOpen Z ∧ IsOpen (Yᶜ \ Z) := by
    constructor <;> refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    · obtain ⟨A, hA, -, h⟩ := hloc y hy.1
      exact Filter.mem_of_superset hA fun y' hy' => (h y' hy').2 hy
    · obtain ⟨A, hA, hAY, h⟩ := hloc y hy.1
      exact Filter.mem_of_superset hA fun y' hy' =>
        ⟨hAY hy', fun h' => hy.2 ((h y' hy').1 h')⟩
  have hall : Yᶜ ⊆ Z := hconn.subset_left_of_subset_union hopen.1 hopen.2 disjoint_sdiff_right
    (fun y hy => (em (y ∈ Z)).imp id fun h => ⟨hy, h⟩) ⟨x, hx, hx, hw⟩
  -- detection along the complement of a neighbourhood of the boundary
  obtain ⟨D⟩ := exists_end_deformations hM isCompact_empty (empty_disjoint _)
  have hYD : MapsTo (ContinuousMap.id M) Y D.Vᶜᶜ := fun z hz h => h (D.boundary_subset hz)
  have hdet := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun z => by
    obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart z
    exact ⟨Φ.source, fun p => Φ p, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩)
      D.isOpen.isClosed_compl.isCompact).2
  have h0 : (relativeHomology.map R (ContinuousMap.id M) (subset_univ Y) (subset_univ D.Vᶜᶜ)
      (mapsTo_univ _ _) hYD (n + 1)).hom w = 0 := by
    refine hdet _ fun y hy => ?_
    have hyY : y ∉ Y := fun h => hy (D.boundary_subset h)
    obtain ⟨_, hy0⟩ := hall hyY
    exact (congrArg (fun f => f.hom w) (relativeHomology.map_id_comp_map_id R (subset_univ Y)
      (subset_univ D.Vᶜᶜ) (subset_univ ({y}ᶜ : Set M)) (mapsTo_univ _ _) hYD (mapsTo_univ _ _)
      _ (mapsTo_univ _ _) _ (n + 1))).trans hy0
  -- the collapse brings the class back
  have hcol : MapsTo D.collapse D.Vᶜᶜ Y := fun z hz => D.collapse_mapsTo (compl_compl D.V ▸ hz)
  have hcolY : MapsTo D.collapse Y Y := fun z hz => D.collapse_mapsTo (D.boundary_subset hz)
  have hhom : relativeHomology.map R (ContinuousMap.id M) (subset_univ Y) (subset_univ Y)
      (mapsTo_univ _ _) (mapsTo_id Y) (n + 1) = relativeHomology.map R D.collapse (subset_univ Y)
        (subset_univ Y) (mapsTo_univ _ _) hcolY (n + 1) := by
    refine map_eq_of_pairHomotopy R _ _ D.collapseHomotopy ?_ ?_ ?_ (n + 1)
    · exact D.collapseHomotopy_zero
    · exact D.collapseHomotopy_one
    · exact D.collapseHomotopy_boundary
  have hcomp := relativeHomology.map_comp R (ContinuousMap.id M) D.collapse (subset_univ Y)
    (subset_univ D.Vᶜᶜ) (subset_univ Y) (mapsTo_univ _ _) hYD (mapsTo_univ _ _) hcol (n + 1)
  calc w = (relativeHomology.map R (ContinuousMap.id M) (subset_univ Y) (subset_univ Y)
        (mapsTo_univ _ _) (mapsTo_id Y) (n + 1)).hom w := by
          exact (congrArg (fun f => f.hom w)
            (relativeHomology.map_id R (subset_univ Y) (mapsTo_univ _ _) (mapsTo_id Y) (n + 1))).symm
    _ = (relativeHomology.map R D.collapse (subset_univ D.Vᶜᶜ) (subset_univ Y) (mapsTo_univ _ _)
        hcol (n + 1)).hom ((relativeHomology.map R (ContinuousMap.id M) (subset_univ Y)
          (subset_univ D.Vᶜᶜ) (mapsTo_univ _ _) hYD (n + 1)).hom w) :=
        (congrArg (fun f => f.hom w) (hhom.trans hcomp))
    _ = 0 := by rw [h0, map_zero]

end Manifold3.GromovThurston

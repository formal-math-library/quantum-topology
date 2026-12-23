import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regions
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Data.Prod.Lex

/-!
# Deleting spheres that bound balls and components parallel to the boundary

Labelled surfaces are ordered by the weight of their components, then by their number. A component
that is a sphere bounding a ball, or that is parallel to the boundary, can be deleted with what
lies in the ball or the product, which leaves a labelled surface that is smaller in this order.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- A proper clopen part of a compact surface has no more weight and fewer components. -/
theorem surfaceWeight_le_and_natCard_lt_of_isClopen {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (h : IsTopologicalManifoldWithBoundary 2 X) {A : Set X} (hA : IsClopen A)
    (hne : A ≠ univ) :
    surfaceWeight A ≤ surfaceWeight X ∧
      Nat.card (ConnectedComponents A) < Nat.card (ConnectedComponents X) := by
  refine ⟨by rw [surfaceWeight_eq_add_of_isClopen h hA]; exact Nat.le_add_right _ _, ?_⟩
  have := h.finite_connectedComponents
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem A).1 hne
  let φ : ConnectedComponents A → ConnectedComponents X :=
    continuous_subtype_val.connectedComponentsMap
  have hφ : ∀ a : A, φ a = ((a : X) : ConnectedComponents X) := fun a => rfl
  have hinj : Function.Injective φ := by
    intro c d hcd
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
    rw [hφ, hφ, ConnectedComponents.coe_eq_coe', ← hA.connectedComponentIn_eq b.2,
      connectedComponentIn_eq_image b.2] at hcd
    obtain ⟨w, hw, hwa⟩ := hcd
    rw [Subtype.ext hwa] at hw
    exact ConnectedComponents.coe_eq_coe'.2 hw
  have : Finite (ConnectedComponents A) := Finite.of_injective φ hinj
  refine (Nat.card_le_card_of_injective φ hinj).lt_of_ne fun hcard => ?_
  obtain ⟨c, hc⟩ :=
    ((Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩).2 (x : ConnectedComponents X)
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [hφ, eq_comm, ConnectedComponents.coe_eq_coe'] at hc
  exact hx (hA.connectedComponent_subset a.2 hc)

variable {M : Type*} [TopologicalSpace M]

/-- The order by which surfaces are simplified: the weight, then the number of components. -/
def surfaceMeasure (S : Set M) : ℕ ×ₗ ℕ :=
  toLex (surfaceWeight S, Nat.card (ConnectedComponents S))

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A smooth two-sided surface with a labelling of its complement and one of itself. -/
structure IsLabelledSurface {x₀ : M} {V E : Type*} (actV : FundamentalGroup M x₀ → V → V)
    (actE : FundamentalGroup M x₀ → E → E) (S : Set M) : Prop where
  smooth : IsSmoothTwoSidedSurface S
  complement : Nonempty (Labelling actV Sᶜ)
  surface : Nonempty (Labelling actE S)

/-- Deleting a non-empty part of a surface that is closed with closed rest leaves a smaller
surface. -/
theorem IsSmoothTwoSidedSurface.surfaceMeasure_diff_lt_of_isClosed [T2Space M] [CompactSpace M]
    {S D : Set M} (hS : IsSmoothTwoSidedSurface S) (hD : IsClosed D)
    (hrest : IsClosed (S \ D)) (hne : (S ∩ D).Nonempty) :
    IsSmoothTwoSidedSurface (S \ D) ∧ surfaceMeasure (S \ D) < surfaceMeasure S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hT : IsClosed (S \ (S \ D)) := by
    rw [sdiff_sdiff_right_self]
    exact hS.1.inter hD
  refine ⟨hS.of_isClosed sdiff_subset hrest hT, ?_⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  set A : Set S := Subtype.val ⁻¹' (S \ D) with hA
  have hAclopen : IsClopen A := by
    refine ⟨hrest.preimage continuous_subtype_val, ?_⟩
    have : A = (Subtype.val ⁻¹' D)ᶜ := by ext y; simp [hA]
    rw [this]
    exact (hD.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨x, hx, hxD⟩ := hne
  have hAne : A ≠ univ := fun h => ((h ▸ mem_univ _ : (⟨x, hx⟩ : S) ∈ A)).2 hxD
  let e : A ≃ₜ (S \ D : Set M) := (IsEmbedding.subtypeVal.homeomorphImage A).trans
    (Homeomorph.setCongr (by rw [hA, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 sdiff_subset]))
  obtain ⟨hw, hn⟩ := surfaceWeight_le_and_natCard_lt_of_isClopen
    hS.isTopologicalManifoldWithBoundary hAclopen hAne
  rw [surfaceWeight_congr e] at hw
  rw [natCard_connectedComponents_congr e] at hn
  rw [surfaceMeasure, surfaceMeasure, Prod.Lex.toLex_lt_toLex]
  exact hw.lt_or_eq.imp id fun h => ⟨h, hn⟩

/-- A closed region whose part off a component is open may be deleted with that component, leaving a
smaller surface. -/
theorem IsSmoothTwoSidedSurface.surfaceMeasure_diff_lt [T2Space M] [CompactSpace M] {S K : Set M}
    (hS : IsSmoothTwoSidedSurface S) {x : M} (hx : x ∈ S) (hK : IsClosed K)
    (hKC : IsOpen (K \ connectedComponentIn S x)) (hCK : connectedComponentIn S x ⊆ K) :
    IsSmoothTwoSidedSurface (S \ K) ∧ surfaceMeasure (S \ K) < surfaceMeasure S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S x with hC
  obtain ⟨hCcl, hrest⟩ := hS.isClosed_component x
  have hcl : IsClosed (S \ K) := by
    have : S \ K = (S \ C) \ (K \ C) := by
      ext y
      exact ⟨fun ⟨hy, hyK⟩ => ⟨⟨hy, fun h => hyK (hCK h)⟩, fun h => hyK h.1⟩,
        fun ⟨⟨hy, hyC⟩, hyK⟩ => ⟨hy, fun h => hyK ⟨h, hyC⟩⟩⟩
    rw [this]
    exact hrest.sdiff hKC
  exact hS.surfaceMeasure_diff_lt_of_isClosed hK hcl ⟨x, hx, hCK (mem_connectedComponentIn hx)⟩

/-- A component that is a sphere bounding a ball or is parallel to the boundary can be deleted,
leaving a smaller labelled surface. -/
theorem IsLabelledSurface.exists_lt_of_removable [T2Space M] [CompactSpace M] {x₀ : M}
    {V E : Type*} {actV : FundamentalGroup M x₀ → V → V} {actE : FundamentalGroup M x₀ → E → E}
    {S : Set M} (hL : IsLabelledSurface actV actE S) {x : M} (hx : x ∈ S)
    (h : Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        BoundsBall (connectedComponentIn S x) ∨
      IsBoundaryParallel (connectedComponentIn S x)) :
    ∃ S', IsLabelledSurface actV actE S' ∧ S' ⊆ S ∧ surfaceMeasure S' < surfaceMeasure S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨hS, ⟨Lc⟩, ⟨Ls⟩⟩ := hL
  set C := connectedComponentIn S x with hC
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  obtain ⟨hCcl, hrest⟩ := hS.isClosed_component x
  have hCo : IsOpen (Subtype.val ⁻¹' C : Set S) := by
    have : (Subtype.val ⁻¹' C : Set S) = (Subtype.val ⁻¹' (S \ C))ᶜ := by
      ext y; simp
    rw [this]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨c, hc, hc₀, hcS⟩ := hS.isTwoSided.exists_collar hCS hCo
  obtain ⟨K, hK, hKC, hCK, ⟨L'⟩⟩ : ∃ K : Set M, IsClosed K ∧ IsOpen (K \ C) ∧ C ⊆ K ∧
      Nonempty (Labelling actV (S \ K)ᶜ) := by
    rcases h with ⟨hsphere, f, hf, hfC⟩ | ⟨k, hk, h0, h1, hbd⟩
    · obtain ⟨h₁, h₂, h₃, -, L', -⟩ := exists_labelling_of_ball hM hS.1 hc hc₀ hcS hsphere hf hfC Lc
      exact ⟨_, h₁, h₂, h₃, ⟨L'⟩⟩
    · exact ⟨_, nonempty_labelling_of_product hM hS.1 hc hc₀ hcS
        (hS.component x).isTopologicalManifoldWithBoundary
        (isConnected_connectedComponentIn_iff.2 hx) hk h0 h1 hbd Lc⟩
  obtain ⟨hS', hlt⟩ := hS.surfaceMeasure_diff_lt hx hK hKC hCK
  exact ⟨S \ K, ⟨hS', ⟨L'⟩, ⟨Ls.restrict sdiff_subset⟩⟩, sdiff_subset, hlt⟩

end Canon

/-
Collared domains of closed surfaces inside given open sets.
-/
import Canon.HomologyTheories.Proofs.Surface.Domain
import Canon.Lemmas.Links3.Knot.TopologicalFramedLink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain
import Canon.Lemmas.Surface.ArcGraph
import Canon.Lemmas.Surface.KernelCovering

/-!
# Collared domains inside open sets

## Main results

* `Surface.exists_isCollaredDomain_between`: between a connected compact set and an open set around
  it lies a collared domain.
* `Surface.exists_isCollaredDomain_disc`: small discs are collared domains.
-/

open Set Function Topology HomologyTheories Metric

noncomputable section

namespace Surface

open FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] {g : ℕ}

/-- The frontier of the image of a compact set under an open embedding. -/
theorem frontier_image_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : IsOpenEmbedding f) {A : Set X} (hA : IsCompact A) :
    frontier (f '' A) = f '' frontier A := by
  rw [← image_preimage_eq_of_subset ((hA.image hf.continuous).isClosed.frontier_subset.trans
    (image_subset_range f A)), hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
    preimage_image_eq _ hf.injective]

/-- **Small discs** are collared domains with one band. -/
theorem exists_isCollaredDomain_disc (hS : IsOfType S g 0 0) {x : S} {O : Set S} (hO : IsOpen O)
    (hx : x ∈ O) : ∃ (D : Set S) (β : Unit → Circle × ℝ → S),
      x ∈ D ∧ D ⊆ O ∧ IsCollaredDomain D β := by
  have := hS.t2Space
  choose χ hχ using isPlanarAt_of_isOfType hS
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range χ
      chartAt := χ
      mem_chart_source := hχ
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  obtain ⟨e, he, rfl, heO⟩ := exists_planeChart hO hx
  have hc : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hpol := Published3.isOpenEmbedding_exp_mul_circle
  refine ⟨e '' closedBall 0 1, fun _ p => e (Real.exp p.2 * p.1),
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩, (image_subset_range e _).trans heO,
    hc.image he.continuous, (isConnected_closedBall zero_le_one).image _ he.continuous.continuousOn,
    fun _ => he.comp hpol, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ z t => ?_, ?_⟩
  · rw [he.injective.mem_set_image, mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, Real.exp_le_one_iff]
  · rw [frontier_image_of_isCompact he hc, frontier_closedBall _ one_ne_zero, iUnion_const]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(⟨z, hz⟩, 0), ⟨trivial, rfl⟩, by simp⟩
    · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨z, z.2, by simp⟩

/-- **Collared domains between a connected compact set and an open set.** -/
theorem exists_isCollaredDomain_between (hS : IsOfType S g 0 0) {K V : Set S} (hK : IsCompact K)
    (hKc : IsConnected K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (D : Set S) (κ : Type) (_ : Finite κ) (β : κ → Circle × ℝ → S),
      K ⊆ D ∧ D ⊆ V ∧ IsCollaredDomain D β := by
  have := hS.t2Space
  have := hS.locallyPathConnectedSpace
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  have := e.secondCountableTopology
  obtain ⟨x₀, hx₀⟩ := hKc.nonempty
  let U := connectedComponentIn V x₀
  have hU : IsOpen U := hV.connectedComponentIn
  have hKU : K ⊆ U := hKc.isPreconnected.subset_connectedComponentIn hx₀ hKV
  have hUV : U ⊆ V := connectedComponentIn_subset V x₀
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1
    (isConnected_connectedComponentIn_iff.2 (hKV hx₀))
  have hv : IsOpenEmbedding ((↑) : U → S) := hU.isOpenEmbedding_subtypeVal
  have hch : Canon.HasPlaneCharts U := fun x => by
    obtain ⟨e, he⟩ := (isPlanarAt_of_isOfType hS (x : S)).comap hv
    exact ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm, he⟩
  obtain ⟨D, κ, hκ, β, hKD, hD⟩ := exists_isCollaredDomain hch
    (hv.isInducing.isCompact_preimage' hK fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  have hint : interior (Subtype.val '' D) = Subtype.val '' interior D := by
    refine Subset.antisymm (fun y hy => ?_) (hv.isOpenMap.image_interior_subset D)
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    refine ⟨x, mem_interior.2 ⟨Subtype.val ⁻¹' interior (Subtype.val '' D), fun z hz => ?_,
      isOpen_interior.preimage continuous_subtype_val, hy⟩, rfl⟩
    obtain ⟨w, hw, hwz⟩ := interior_subset hz
    exact Subtype.val_injective hwz ▸ hw
  have hDc := hD.isCompact.image continuous_subtype_val
  refine ⟨Subtype.val '' D, κ, hκ, fun i p => β i p, fun x hx => ⟨⟨x, hKU hx⟩, hKD hx, rfl⟩, ?_,
    hDc, hD.isConnected.image _ continuous_subtype_val.continuousOn,
    fun i => hv.comp (hD.isOpenEmbedding i), fun i j hij => ?_, fun i z t => ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact hUV x.2
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hD.pairwise_disjoint hij) (mem_range_self p)
      (Subtype.val_injective hq ▸ mem_range_self q)
  · rw [Subtype.val_injective.mem_set_image, hD.mem_iff]
  · rw [hDc.isClosed.frontier_eq, hint, ← image_sdiff Subtype.val_injective,
      ← hD.isCompact.isClosed.frontier_eq, hD.frontier_eq, image_iUnion]
    exact iUnion_congr fun i => image_image _ _ _

end Surface

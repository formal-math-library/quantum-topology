/-
The fibre of a chamber lies in all its boundary groups.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberTori
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FibredVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.OffSeamTorus

/-!
# The fibre in the boundary groups of a chamber

The fibre of a vertex fixes all its neighbours, being in every boundary subgroup of the vertex and
kept or inverted by conjugation.  In a chamber the fibre is in the group of every region.  A
boundary torus off the seam is the wall to a neighbour, fixed by the group of the torus alone, so
the fibre is in that group too.

## Main results

* `LowDimensionalTopology.Chambers.IsVertexFibre.smul_adj`
* `LowDimensionalTopology.Chambers.IsVertexFibre.smul_image_adj`
* `LowDimensionalTopology.Chambers.ChamberTree.exists_mem_boundaryGroups`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective IsOrientableManifold IsIrreducible)
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.TorusUniqueness (cutSet)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

section Fibre

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M} (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
  (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
  {F : FibrationChoice M} {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
  (ht : IsVertexFibre C F v t)
include hM hirr hbdM h hne hC ht

/-- **The fibre of a vertex fixes its neighbours.** -/
theorem IsVertexFibre.smul_adj {z : Piece x₀ C.surfaceᶜ} (hz : (C.graph x₀).Adj v z) :
    t • z = z := by
  obtain ⟨ε, g, r, n, α, β, e, a, -, -, -, -, htv, hte, -, hfix, -, hcov⟩ :=
    exists_fibredVertex hM hirr hbdM h hne hC ht
  obtain ⟨j, k, rfl⟩ := hcov z hz
  set t' : stabilizer (FundamentalGroup M x₀) v := ⟨t, htv⟩
  have hmem : e (k⁻¹ * t' * k) ∈ peripheralSubgroup j := by
    have hf : (fibre : BorderedGroup ε g n α β) ∈ peripheralSubgroup j :=
      Subgroup.subset_closure (by simp)
    have hc := conj_fibre_bordered (e k)⁻¹
    rw [inv_inv] at hc
    rw [map_mul, map_mul, map_inv]
    rcases hte t' rfl with h' | h' <;> rw [h']
    · rw [hc]
      exact zpow_mem hf _
    · rw [show (e k)⁻¹ * fibre⁻¹ * e k = ((e k)⁻¹ * fibre * e k)⁻¹ by group, hc]
      exact inv_mem (zpow_mem hf _)
  have h1 := (hfix j _).2 hmem
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul,
    inv_smul_eq_iff] at h1
  exact h1

/-- The image of the fibre fixes the neighbours of the image of the vertex. -/
theorem IsVertexFibre.smul_image_adj {O W : Type} [Group O] [MulAction O W] {T : SimpleGraph W}
    {ι ν : Piece x₀ C.surfaceᶜ → W} (i : FundamentalGroup M x₀ →* O)
    (hνsurj : ∀ z, T.Adj (ι v) z → ∃ a, (C.graph x₀).Adj v a ∧ ν a = z)
    (hνsmul : ∀ g a, g • v = v → i g • ν a = ν (g • a)) {z : W} (hz : T.Adj (ι v) z) :
    i t • z = z := by
  obtain ⟨a, ha, rfl⟩ := hνsurj z hz
  rw [hνsmul t a (ht.smul_self hM hirr hbdM h hne hC),
    IsVertexFibre.smul_adj hM hirr hbdM h hne hC ht ha]

end Fibre

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]
  {D : Doubling X M} {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}

omit [PathConnectedSpace X] in
/-- **A core in the region groups that fixes the neighbours of a chamber is in all its boundary
groups.** -/
theorem ChamberTree.exists_mem_boundaryGroups (R : ChamberTree D a₀ T) {C₀ : TwoSidedCut M}
    (hC₀ : D.IsFlipCut a₀ C₀) (hseam : D.seam = manifoldBoundary 3 X)
    (hbinj : IsPi1Injective (manifoldBoundary 3 X)) (hor : IsOrientableManifold 3 X)
    (hirr : IsIrreducible X) {x : X} (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x)
    {J : Type*} (a : J → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
    (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
    (hinj : Injective (chamberMap hx γ a δ))
    (hfix : ∀ z, chamberMap hx γ a δ z • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))))
    {c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)} (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hreg : ∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
      ∃ d : Path (s : ↥(piece R.cut x)) (pieceBase hx),
        c ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) s d)
    (hnb : ∀ w, T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))) w →
      chamberMap hx γ a δ (MirrorGroup.incl _ c) • w = w) :
    ∀ z : manifoldBoundary 3 ↥(piece R.cut x), ∃ b ∈ connectedComponent z,
      ∃ d : Path (b : ↥(piece R.cut x)) (pieceBase hx),
        c ∈ peripheralSubgroupB (manifoldBoundary 3 ↥(piece R.cut x)) b d := by
  set B := manifoldBoundary 3 ↥(piece R.cut x)
  intro z
  have hB := R.manifoldBoundary_chamber hseam hx
  have hsub : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)) ⊆ B := fun s hs =>
    hB.ge (.inr hs)
  have hcomp : ∀ {y : ↥(piece R.cut x)} (hy : y ∈ connectedComponentIn B z),
      (⟨y, connectedComponentIn_subset _ _ hy⟩ : B) ∈ connectedComponent z := fun {y} hy => by
    rw [connectedComponentIn_eq_image z.2] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    exact hb
  by_cases hmeet : ∃ y ∈ connectedComponentIn B z, (y : X) ∈ D.seam
  · -- at the seam the fibre is in the group of the region
    obtain ⟨y, hy, hys⟩ := hmeet
    obtain ⟨d, hd⟩ := hreg ⟨y, hys⟩
    refine ⟨⟨y, connectedComponentIn_subset _ _ hy⟩, hcomp hy, d, ?_⟩
    obtain ⟨l, hl⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 hd
    exact (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2
      ⟨l.map (f := inclusion hsub) (continuous_inclusion hsub), hl⟩
  push Not at hmeet
  -- off the seam it fixes the wall behind the torus
  obtain ⟨τ⟩ := R.nonempty_homeomorph_boundaryComponent hseam hx hbinj hor hirr hinf hn hreg z.2
  let φ : C(Circle × Circle, ↥(piece R.cut x)) :=
    ⟨fun v => (τ.symm v : ↥(piece R.cut x)), continuous_subtype_val.comp τ.symm.continuous⟩
  have hφ : IsEmbedding φ := IsEmbedding.subtypeVal.comp τ.symm.isEmbedding
  have hr : range φ = connectedComponentIn B z :=
    (range_comp Subtype.val τ.symm).trans (by rw [τ.symm.surjective.range_eq, image_univ,
      Subtype.range_coe])
  obtain ⟨-, hconn, horQ, -⟩ := R.chamber_facts hirr hor hx
  have := horQ.1.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(piece R.cut x) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let p : Path (φ (1, 1)) (pieceBase hx) := PathConnectedSpace.somePath _ _
  obtain ⟨u, sg, hsg, π, -, -, hadj, hiff⟩ := R.exists_offSeamTorus hC₀ hseam hx γ a δ hinj hfix φ
    hφ (hr.trans_subset (connectedComponentIn_subset _ _))
    (fun A hA hAB ⟨q, hqA, hqφ⟩ => by
      rw [hr] at hqφ ⊢
      rw [connectedComponentIn_eq hqφ]
      exact hA.subset_connectedComponentIn hqA hAB)
    (fun q => hmeet _ (hr.le (mem_range_self q))) p
  obtain ⟨g, hg, hcg⟩ := (hiff _).1 (hnb _ hadj)
  obtain rfl : c = g := MirrorGroup.injective_incl _ hcg
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hg
  let φB : C(Circle × Circle, B) :=
    ⟨fun v => ⟨φ v, connectedComponentIn_subset _ _ (hr.le (mem_range_self v))⟩,
      φ.continuous.subtype_mk _⟩
  refine ⟨φB (1, 1), hcomp (y := φ (1, 1)) (hr.le (mem_range_self _)), p,
    FundamentalGroup.mem_peripheralSubgroup_iff.2 ⟨FundamentalGroup.map φB (1, 1) w, ?_⟩⟩
  refine Eq.trans ?_ hw
  show fundamentalGroupMulEquivOfPath p _ = fundamentalGroupMulEquivOfPath p _
  rw [← Canon.fundamentalGroup_map_comp_apply]
  rfl

end LowDimensionalTopology.Chambers

end

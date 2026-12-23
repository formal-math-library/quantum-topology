/-
A minimal decomposition of a manifold with a group that is not solvable gives a rigid splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.CommutativePiece
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolRecognition
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Line
import Mathlib.GroupTheory.Solvable

/-!
# Small sides and solvable groups

In a minimal decomposition of a closed manifold either some torus has pieces that are virtually
boundary on both sides, or no vertex group is commutative and no two small vertices are
adjacent.  In the first case the tree is a line, so the group is an extension of the integers or
of the infinite dihedral group by the group of the torus and is solvable.  So for a group that is
not solvable the hypotheses of the rigid splitting hold.

## Main results

* `LowDimensionalTopology.Chambers.exists_small_sides_or_noncommutative`
* `LowDimensionalTopology.Chambers.isSolvable_of_small_sides`
* `LowDimensionalTopology.Chambers.noncommutative_of_not_isSolvable`
-/

noncomputable section

open Set Function Topology Multiplicative
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary cutSet mem_cutSet_end)
open LowDimensionalTopology.Sol (exists_quotientHom_of_line)

namespace LowDimensionalTopology.Chambers

/-- The dihedral groups are solvable: the rotations are a commutative subgroup of index two. -/
theorem isSolvable_dihedralGroup (n : ℕ) : Group.IsSolvable (DihedralGroup n) :=
  Group.isSolvable_of_ker_le_range
    (MonoidHom.mk' (fun i : Multiplicative (ZMod n) => DihedralGroup.r i.toAdd) fun i j => by simp)
    (MonoidHom.mk' (fun g : DihedralGroup n => Multiplicative.ofAdd (match g with
      | .r _ => (0 : ZMod 2)
      | .sr _ => 1)) (by rintro (i | i) (j | j) <;> simp [← ofAdd_add]; rfl))
    (by
      rintro (i | i) hg
      · exact ⟨ofAdd i, rfl⟩
      · simp at hg)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
include hM hirr hbdM h hne hC

/-- The piece of a small vertex is virtually boundary. -/
theorem isVirtuallyBoundary_of_mem_smallVertices {x : M} (hx : x ∈ cutSet C.collar)
    {γ : Path x₀ x}
    (hs : Piece.of (cutSet_subset_compl C hx) (qmk γ) ∈ smallVertices C x₀) :
    IsVirtuallyBoundary ↥(piece C x) := by
  by_contra hvb
  obtain ⟨a, b, hab⟩ := exists_not_commute_sq_piece hM hirr hbdM h hne hC hx hvb
  refine hab (pieceHom_injective hM hirr hbdM h hne hC hx γ ?_)
  simpa only [map_mul] using (hs _ _ (pieceHom_smul hx γ a) (pieceHom_smul hx γ b)).eq

/-- **A torus between two small pieces, or the hypotheses of the rigid splitting.** -/
theorem exists_small_sides_or_noncommutative
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) :
    (∃ y : C.surface, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        IsVirtuallyBoundary ↥(piece C (C.collar (y, s)))) ∨
      ((∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
          g • v = v ∧ k • v = v ∧ ¬ Commute g k) ∧
        ∀ v w, (C.graph x₀).Adj v w → v ∈ smallVertices C x₀ → w ∉ smallVertices C x₀) := by
  refine or_iff_not_imp_left.2 fun hno => ⟨fun v => ?_, fun v w hvw hv hw => ?_⟩
  · by_contra! hab
    obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
    have hvb := isVirtuallyBoundary_of_mem_smallVertices hM hirr hbdM h hne hC hx (γ := γ)
      fun g k hg hk => hab _ _ (by rw [mul_smul, hg, hg]) (by rw [mul_smul, hk, hk])
    obtain ⟨e⟩ := nonempty_homeomorph_torus_prod_of_commute
      (piece_facts hM hirr hbdM h hne hC hx).1 hvb (x := pieceBase hx) fun a b =>
        pieceHom_injective hM hirr hbdM h hne hC hx γ (by
          rw [map_mul, map_mul]
          exact hab _ _ (pieceHom_smul hx γ a) (pieceHom_smul hx γ b))
    exact hno (exists_small_sides_of_product hM hirr hbdM h hne hC hleast hx e)
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨d, hd⟩ : ∃ d : Piece x₀ C.surface, ∀ (r : ℝ) (hr0 : r ≠ 0), (r = 1 ∨ r = -1) →
        C.side hr0 d ∈ smallVertices C x₀ := by
      rcases (C.graph_adj_iff exists_nhds_loops_null).1 hvw with ⟨d, h1, h2⟩ | ⟨d, h1, h2⟩
      all_goals
        refine ⟨d, fun r hr0 hr => ?_⟩
        rcases hr with rfl | rfl
      exacts [show C.plus d ∈ _ by rw [h2]; exact hw, show C.minus d ∈ _ by rw [h1]; exact hv,
        show C.plus d ∈ _ by rw [h2]; exact hv, show C.minus d ∈ _ by rw [h1]; exact hw]
    obtain ⟨y, hy, p, rfl⟩ := d.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    refine hno ⟨⟨y, hy⟩, fun r hr => ?_⟩
    have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
    have hs := hd r hr0 hr
    rw [C.side_of, C.out_eq, ← Path.Homotopic.Quotient.mk_trans] at hs
    exact isVirtuallyBoundary_of_mem_smallVertices hM hirr hbdM h hne hC
      (mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ hr) hs

/-- **A torus between two small pieces makes the group solvable.** -/
theorem isSolvable_of_small_sides
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) {y : C.surface}
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s)))) :
    Group.IsSolvable (FundamentalGroup M x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let γ : Path x₀ (y : M) := PathConnectedSpace.somePath _ _
  set d := Piece.of (W := C.surface) y.2 (qmk γ)
  obtain ⟨ι, -, hιd⟩ := exists_lattice hM hirr hbdM h hne hC exists_nhds_loops_null γ
  have hall := exists_smul_eq_end hM hirr hbdM h hne hC hleast exists_nhds_loops_null γ hy
  have key : ∀ {Q : Type} [Group Q] [Group.IsSolvable Q] (π : FundamentalGroup M x₀ →* Q),
      (∀ g, π g = 1 ↔ g • C.minus d = C.minus d ∧ g • C.plus d = C.plus d) →
      Group.IsSolvable (FundamentalGroup M x₀) := fun π hex =>
    Group.isSolvable_of_ker_le_range ι π fun g hg => by
      obtain ⟨v, hv⟩ := (hιd g).1 ((hex g).1 hg)
      exact ⟨ofAdd v, hv⟩
  rcases exists_quotientHom_of_line (G := FundamentalGroup M x₀)
      (C.isTree_graph exists_nhds_loops_null) C.preservesAdj
      (exists_two_neighbours_all hM hirr hbdM h hne hC hleast exists_nhds_loops_null γ hy)
      (C.adj_ends exists_nhds_loops_null d) (R := {C.minus d, C.plus d}) (toFinite _)
      (fun v => by
        obtain ⟨g, hg⟩ := hall v
        exact ⟨g⁻¹, hg.elim (fun e => .inl (by rw [← e, inv_smul_smul]))
          fun e => .inr (by rw [← e, inv_smul_smul]; rfl)⟩) with
    ⟨π, -, hex⟩ | ⟨π, -, hex⟩
  · exact key π hex
  · have := isSolvable_dihedralGroup 0
    exact key π hex

/-- **A minimal decomposition of a manifold with a group that is not solvable** has no
commutative vertex group and no two adjacent small vertices. -/
theorem noncommutative_of_not_isSolvable
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hsolv : ¬ Group.IsSolvable (FundamentalGroup M x₀)) :
    (∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
        g • v = v ∧ k • v = v ∧ ¬ Commute g k) ∧
      ∀ v w, (C.graph x₀).Adj v w → v ∈ smallVertices C x₀ → w ∉ smallVertices C x₀ :=
  (exists_small_sides_or_noncommutative hM hirr hbdM h hne hC hleast).resolve_left
    fun ⟨_, hy⟩ => hsolv (isSolvable_of_small_sides hM hirr hbdM h hne hC hleast hy)

end LowDimensionalTopology.Chambers

end

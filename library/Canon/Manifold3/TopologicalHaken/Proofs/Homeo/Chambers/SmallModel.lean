/-
Models of the small vertices of a tree of chambers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberStabiliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallChamber

/-!
# Small vertices of a tree of chambers

A chamber lies beside a component of the surface.  A torus gives two independent elements of the
group of the chamber, an annulus a reflection that fixes an edge at its vertex.  So at a small
vertex with a toral edge and odd elements the group of the chamber has rank two, one region meets
the seam and the edge group lies below: the small vertex has a model with the data of its kind.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.exists_pair_or_reflection`: what lies beside a chamber.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_smallModel`: the model of a small vertex.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut Torus manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.Refuter LowDimensionalTopology.Splitting
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

/-- An end in a subgroup is an end of the subgroup. -/
theorem MarkedEnd.exists_codRestrict {O : Type} [Group O] {S : Subgroup O} (m : MarkedEnd O)
    (hm : m.range ≤ S) : ∃ m' : MarkedEnd S, m'.map S.subtype = m := by
  rcases m with m | m <;>
  [exact ⟨.inl (m.codRestrict S fun z => hm ⟨z, rfl⟩), rfl⟩;
   exact ⟨.inr (m.codRestrict S fun z => hm ⟨z, rfl⟩), rfl⟩]

namespace Chambers

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [PathConnectedSpace M]
  {D : Doubling X M} {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}
  (R : ChamberTree D a₀ T)

omit [CompactSpace X] in
/-- **Beside a chamber lies a torus or a reflection fixing an edge at its vertex**: its group has
rank two or an odd element fixes the vertex and a neighbour. -/
theorem ChamberTree.exists_pair_or_reflection {x : X} (hx : x ∈ cutSet R.cut.collar)
    (γ : Path (a₀ : X) x) :
    (∃ u v : FundamentalGroup ↥(piece R.cut x) (pieceBase hx),
      ∀ i j : ℤ, u ^ i * v ^ j = 1 → i = 0 ∧ j = 0) ∨
    ∃ (w : W) (r : D.FlipGroup a₀),
      T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))) w ∧
      SemidirectProduct.rightHom r ≠ 1 ∧
      r • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) =
          R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) ∧ r • w = w := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hlocM : ∀ z : M, ∃ N ∈ 𝓝 z, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
  have hlocX : ∀ z : X, ∃ N ∈ 𝓝 z, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
  set P : Piece (a₀ : X) R.cut.surfaceᶜ := Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)
  -- a wall at the chamber
  obtain ⟨Q, hQ⟩ : ∃ Q, (R.cut.graph (a₀ : X)).Adj P Q := by
    obtain ⟨y, hy⟩ := R.surface_nonempty
    let e := Piece.of hy (qmk (PathConnectedSpace.somePath (a₀ : X) y))
    obtain ⟨z, hz⟩ : ∃ z, z ≠ P := by
      by_contra! hall
      exact R.cut.minus_ne_plus_self hlocX e ((hall _).trans (hall _).symm)
    obtain ⟨p⟩ := (R.cut.isTree_graph hlocX).connected P z
    cases p with
    | nil => exact absurd rfl hz
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨e, sg, hsg, he⟩ : ∃ (e : Piece (a₀ : X) R.cut.surface) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1),
      R.cut.side (show sg ≠ 0 by rcases hsg with rfl | rfl <;> norm_num) e = P := by
    rcases (R.cut.graph_adj_iff hlocX).1 hQ with ⟨e, h1, -⟩ | ⟨e, -, h2⟩
    exacts [⟨e, -1, .inr rfl, h1⟩, ⟨e, 1, .inl rfl, h2⟩]
  obtain ⟨y, hy, p, rfl⟩ := e.exists_of
  rcases R.annulus_or_torus y hy with ⟨j, -, hr, hrim⟩ | ⟨-, ⟨τ⟩⟩
  · -- an annulus reaches the seam
    refine Or.inr ?_
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    obtain ⟨q₀, hq₀⟩ : y ∈ range j := hr ▸ mem_connectedComponentIn hy
    let q₁ : Circle × I := (q₀.1, 0)
    have hseam : j q₁ ∈ D.seam := (hrim q₁).2 (.inl rfl)
    have hsurf : ∀ q, j q ∈ R.cut.surface := fun q =>
      connectedComponentIn_subset _ _ (hr ▸ mem_range_self q)
    have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
    let η : Path y (j q₁) :=
      (((PathConnectedSpace.somePath q₀.1 q₁.1).prod (PathConnectedSpace.somePath q₀.2 q₁.2)).map
        j.continuous).cast hq₀.symm rfl
    rw [← Piece.of_trans hy (hsurf q₁) p η fun t => hsurf _] at he
    set p' := p.trans (qmk η)
    set f : Piece (a₀ : X) R.cut.surface := Piece.of (hsurf q₁) p'
    set r : D.FlipGroup a₀ := SemidirectProduct.inl
      (D.crossing a₀ (a := ⟨j q₁, hseam⟩) (p'.map (D.copy false))) * D.flipElem a₀ with hr'
    have hflip := D.flipPiece_copy_seam a₀ ⟨j q₁, hseam⟩ (hsurf q₁) p'
    have key : ∀ {c : ℝ} (hc : c ≠ 0),
        r • R.region (D.copyPiece a₀ (R.cut.side hc f) :
            Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) =
          R.region (D.copyPiece a₀ (R.cut.side hc f) :
            Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) := fun hc => by
      rw [← D.side_copyPiece a₀ R.collar_mem_seam hc, hr', mul_smul]
      refine (congrArg _ (R.region_flip _).symm).trans ?_
      rw [← D.side_flipPiece a₀ R.collar_mem_seam hc, ← R.region_smul,
        ← TwoSidedCut.smul_side]
      exact congrArg (fun z => R.region ((D.doubledCut R.collar_mem_seam).side hc z)) hflip
    have hadj := (R.adj_iff _ _).1 ((D.doubledCut R.collar_mem_seam).adj_ends hlocM
      (D.copyPiece a₀ f : Piece (D.base a₀) (D.doubledCut R.collar_mem_seam).surface))
    rw [TwoSidedCut.minus, TwoSidedCut.plus, D.side_copyPiece a₀ R.collar_mem_seam,
      D.side_copyPiece a₀ R.collar_mem_seam] at hadj
    have hodd : SemidirectProduct.rightHom r ≠ 1 := by
      rw [hr', map_mul, SemidirectProduct.rightHom_inl, one_mul]
      show SemidirectProduct.rightHom (SemidirectProduct.inr _) ≠ 1
      rw [SemidirectProduct.rightHom_inr]
      decide
    rcases hsg with rfl | rfl
    · exact ⟨_, r, he ▸ hadj.symm, hodd, he ▸ key _, key _⟩
    · exact ⟨_, r, he ▸ hadj, hodd, he ▸ key _, key _⟩
  · -- a torus has rank two
    refine Or.inl ?_
    set A := connectedComponentIn R.cut.surface y
    have hAS : A ⊆ R.cut.surface := connectedComponentIn_subset _ _
    let ν : Torus ≃ₜ A :=
      (Homeomorph.mulLeft (τ ⟨y, mem_connectedComponentIn hy⟩ : Torus)).trans τ.symm
    let h : C(Torus, X) := ⟨fun z => (ν z : X), by fun_prop⟩
    let κ : Torus → R.cut.surface := fun z => ⟨ν z, hAS (ν z).2⟩
    have hh : IsEmbedding h := IsEmbedding.subtypeVal.comp ν.isEmbedding
    obtain ⟨hAcl, hrest⟩ := R.isSurface.isClosed_component y
    have hκ : IsOpenEmbedding κ := by
      refine ⟨hh.codRestrict _ fun z => hAS (ν z).2, ?_⟩
      convert (hrest.preimage (continuous_subtype_val
        (p := (· ∈ R.cut.surface)))).isOpen_compl using 1
      ext z
      refine ⟨fun ⟨w, hw⟩ h' => h'.2 (congrArg Subtype.val hw ▸ (ν w).2), fun hz => ?_⟩
      obtain ⟨w, hw⟩ := ν.surjective ⟨z, by_contra fun h' => hz ⟨z.2, h'⟩⟩
      exact ⟨w, Subtype.ext (congrArg (fun q : A => (q : X)) hw)⟩
    have hinj := injective_map_torus R.isPi1Injective hκ (h := h) fun _ => rfl
    obtain ⟨π, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have h1 : h 1 = y := by
      show (τ.symm (τ ⟨y, _⟩ * 1) : X) = y
      rw [mul_one, τ.symm_apply_apply]
    have hmem : ∀ p q : ℤ, torusLoop h h1 π p q ∈ (pieceHom hx γ).range := fun p q => by
      rw [range_pieceHom hx γ, mem_stabilizer_iff,
        show Piece.of _ (qmk γ) = R.cut.side _ (Piece.of hy (qmk π)) from he.symm,
        ← TwoSidedCut.smul_side, (smul_torus_piece_iff hκ (isCompact_range hκ.continuous).isClosed
          (fun _ => rfl) hy _).2 ⟨p, q, rfl⟩]
    obtain ⟨u, hu⟩ := hmem 1 0
    obtain ⟨v, hv⟩ := hmem 0 1
    refine ⟨u, v, fun i j e => ?_⟩
    have e' := congrArg (pieceHom hx γ) e
    rw [map_mul, map_zpow, map_zpow, hu, hv, torusLoop_zpow, torusLoop_zpow, torusLoop_mul,
      map_one, torusLoop_eq_one_iff hinj] at e'
    simpa using e'

include R in
/-- **A small vertex of a tree of chambers has a small model**: one glued end at the neighbour,
standard, of Klein type exactly without odd elements, and else with an outside element that acts
on the translations of the end as an element of it. -/
theorem ChamberTree.exists_smallModel {C₀ : TwoSidedCut M}
    (hC₀ : D.IsFlipCut a₀ C₀) (hseam : D.seam = manifoldBoundary 3 X)
    (hbinj : IsPi1Injective (manifoldBoundary 3 X)) {small : Set W}
    {fibre : W → D.FlipGroup a₀}
    (h : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
      T small fibre) {s a : W} (hs : s ∈ small) (hsa : T.Adj s a)
    (hnc : (∃ g : stabilizer (D.FlipGroup a₀) s,
        SemidirectProduct.rightHom (g : D.FlipGroup a₀) = 1 ∧ (g : D.FlipGroup a₀) • a ≠ a) →
      ∃ g k : stabilizer (D.FlipGroup a₀) s,
        SemidirectProduct.rightHom (g : D.FlipGroup a₀) = 1 ∧
          SemidirectProduct.rightHom (k : D.FlipGroup a₀) = 1 ∧ ¬ Commute g k) :
    ∃ M : VertexModel T (SemidirectProduct.rightHom : D.FlipGroup a₀ →* _) s,
      M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 = a ∧ M.vertex.fibre = 1 ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      IsSmallVertexKind M.vertex (∀ g : stabilizer (D.FlipGroup a₀) s,
        SemidirectProduct.rightHom (g : D.FlipGroup a₀) = 1) ∧
      ((∀ g : stabilizer (D.FlipGroup a₀) s,
          SemidirectProduct.rightHom (g : D.FlipGroup a₀) = 1) →
        ∀ e ∈ M.vertex.ends, ∀ g, g ∉ (M.vertex.mark e).range → ∀ i j,
          g * coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
      (((∀ g : stabilizer (D.FlipGroup a₀) s,
          SemidirectProduct.rightHom (g : D.FlipGroup a₀) = 1) ∧
            (M.vertex.mark 0).isLeft = true) ∨
        ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
          ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 →
            k * z * k⁻¹ = c * z * c⁻¹) := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom] at h
  obtain ⟨x, hx, γ, g, ι, pt, δ, e, hg, -, he, -, -⟩ := R.exists_chamber_at hC₀ hseam hbinj s
  -- the mark of the edge
  obtain ⟨m₀, hm₀, hm₀r, hm₀e⟩ := R.exists_markedEnd s a hsa
  obtain ⟨m, rfl⟩ := MarkedEnd.exists_codRestrict m₀ (S := stabilizer _ s) (hm₀r ▸ inf_le_left)
  have hinj : m.Injective := by
    rcases m with m | m <;> exact fun y z hyz => hm₀ (congrArg Subtype.val hyz :)
  have hev : IsEvenEnd
      (SemidirectProduct.rightHom.comp (stabilizer (D.FlipGroup a₀) s).subtype) m := by
    rcases m with m | m <;> exact hm₀e
  have hmr : ∀ z : stabilizer (D.FlipGroup a₀) s, z ∈ m.range ↔ (z : D.FlipGroup a₀) • a = a :=
    fun z => by
    rw [MarkedEnd.range_map] at hm₀r
    rw [← Subgroup.mem_map_iff_mem (f := (stabilizer (D.FlipGroup a₀) s).subtype)
      Subtype.val_injective, hm₀r, Subgroup.mem_inf]
    exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
  refine exists_vertexModel_small h hs hsa e he hinj hev hmr (fun hleft => ?_) hnc
  -- an edge without odd elements lies in the chamber
  rcases m with m | m
  swap; · simp at hleft
  rcases R.exists_pair_or_reflection hx γ with hrank | ⟨w, r, hw, hr, hr₀, hrw⟩
  · refine ⟨1, fun z hz => ?_⟩
    rw [inv_one, one_mul, mul_one]
    refine MirrorGroup.mem_range_incl_of_lattice (m := e.symm.toMonoidHom.comp m) ?_ hrank ?_
    · intro o ho y' hy'
      obtain ⟨v, hv⟩ := (mem_range_iff_even h hs hsa hev hmr (x := e o)
        (by rw [he]; exact ho) (e y')).1 (by rw [he]; exact hy')
      exact ⟨v, e.symm_apply_eq.2 hv⟩
    · obtain ⟨v, rfl⟩ := hz
      rw [← he, e.apply_symm_apply]
      exact hev v
  · exfalso
    have hgw : T.Adj s (g • w) := hg ▸ h.preservesAdj g hw
    obtain ⟨-, -, hcover⟩ := smallVertex_edge h hs hsa (E := m.range) hmr
    obtain ⟨k, hk⟩ := hcover _ hgw
    have hrs : (g * r * g⁻¹) • s = s := by rw [← hg, mul_smul, mul_smul, inv_smul_smul, hr₀]
    let r' : stabilizer (D.FlipGroup a₀) s := k⁻¹ * ⟨_, hrs⟩ * k
    have hra : (r' : D.FlipGroup a₀) • a = a := by
      simp only [r', Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_smul, mul_smul, mul_smul, mul_smul, hk, inv_smul_smul, hrw, ← hk, inv_smul_smul]
    obtain ⟨v, hv⟩ := (hmr r').2 hra
    have h1 := hev v
    rw [hv] at h1
    simp only [r', MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv,
      inv_mul_cancel_comm, mul_inv_cancel_comm] at h1
    exact hr h1

end Chambers

end LowDimensionalTopology

end

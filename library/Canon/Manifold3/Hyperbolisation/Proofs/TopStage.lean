/-
The stage without faces at the top of a tower of cuts.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Bridge.Proofs.TorusTheorem.Homology.Groups
import Canon.Bridge.Proofs.TorusTheorem.Malnormal.Main
import Canon.Manifold3.Hyperbolisation.Proofs.FibredKernel
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.UniversalCover

/-!
# The stage at the top of a tower

A manifold with the whole boundary in the cusps and no sides starts the induction as a stage
without faces: each component of the lifted boundary is a non-compact cusp component whose
stabiliser is a peripheral subgroup, so every free abelian subgroup of rank two keeps one.  Outside
the virtually-boundary case the boundary planes are then malnormal: a nontrivial element keeps at
most one.

## Main results

* `Manifold3.exists_forall_smul_eq_of_le`: a subgroup of a peripheral subgroup fixes a boundary
  plane.
* `Manifold3.exists_topStage`: the stage.
-/

open Set Function Topology TopManifold
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)
open scoped Manifold ContDiff Pointwise
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace Canon.IsUniversalCover

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {p : W → X}
  (hp : IsUniversalCover p) (w₀ : W) {B : Set X} [LocallyPathConnectedSpace ↥(p ⁻¹' B)]

/-- Over a subset with locally path connected preimage the pieces are the components. -/
theorem connectedComponentIn_eq_pieceSet {z : W} (hz : p z ∈ B) :
    connectedComponentIn (p ⁻¹' B) z = hp.pieceSet w₀ (hp.pieceAt w₀ B z hz) := by
  refine Subset.antisymm (fun y hy => ?_)
    ((hp.isPathConnected_pieceSet w₀ _).isConnected.isPreconnected.subset_connectedComponentIn
      ⟨hz, rfl⟩ fun y hy => hy.1)
  rw [connectedComponentIn_eq_image (F := p ⁻¹' B) hz] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [← pathComponent_eq_connectedComponent] at hy
  obtain ⟨Γ⟩ := hy
  exact ⟨y.2, ((hp.pieceAt_eq_iff w₀ hz y.2).2
    ⟨Γ.map continuous_subtype_val, fun t => (Γ t).2⟩).symm⟩

/-- A homeomorphism over the base keeps a component exactly when its loop fixes the piece. -/
theorem smul_connectedComponentIn_eq_iff (δ : deckTransformations p) {z : W} (hz : p z ∈ B) :
    δ • connectedComponentIn (p ⁻¹' B) z = connectedComponentIn (p ⁻¹' B) z ↔
      hp.deckLoop w₀ δ • hp.pieceAt w₀ B z hz = hp.pieceAt w₀ B z hz := by
  have hδ : p (δ • z) ∈ B := (δ.2 z).symm ▸ hz
  rw [← hp.pieceAt_deck w₀ δ z hz hδ,
    deckTransformations.smul_connectedComponentIn (A := B) δ hz]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : δ • z ∈ connectedComponentIn (p ⁻¹' B) z :=
      h ▸ mem_connectedComponentIn (F := p ⁻¹' B) hδ
    rw [hp.connectedComponentIn_eq_pieceSet w₀ hz] at hmem
    exact hmem.2
  · rw [hp.connectedComponentIn_eq_pieceSet w₀ hδ, hp.connectedComponentIn_eq_pieceSet w₀ hz, h]

include hp in
omit [LocallyPathConnectedSpace ↥(p ⁻¹' B)] in
/-- A component kept by infinitely many homeomorphisms over the base is not compact. -/
theorem not_isCompact_connectedComponentIn [T1Space X] [LocallyPathConnectedSpace W] {z : W}
    (hz : p z ∈ B)
    (h : {δ : deckTransformations p | δ • connectedComponentIn (p ⁻¹' B) z =
      connectedComponentIn (p ⁻¹' B) z}.Infinite) :
    ¬ IsCompact (connectedComponentIn (p ⁻¹' B) z) := fun hc => by
  have := hp.simplyConnectedSpace
  have := (isQuotientCoveringMap_deckTransformations hp.isCoveringMap hp.surjective).isCancelSMul
  have hdisc : DiscreteTopology (p ⁻¹' {p z}) := (hp.isCoveringMap (p z)).1
  refine (h.image (f := fun δ : deckTransformations p => δ • z)
    fun δ _ ε _ he => IsCancelSMul.right_cancel _ _ _ he).mono ?_
      ((hc.inter_right (isClosed_singleton.preimage hp.isCoveringMap.continuous)).finite
        ((isDiscrete_iff_discreteTopology.2 hdisc).mono inter_subset_right))
  rintro _ ⟨δ, hδ, rfl⟩
  exact ⟨hδ ▸ smul_mem_smul_set (mem_connectedComponentIn (F := p ⁻¹' B) hz), δ.2 z⟩

end Canon.IsUniversalCover

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
  [ConnectedSpace N]

omit [T2Space N] [SecondCountableTopology N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
  [ConnectedSpace N] in
/-- **A subgroup of a peripheral subgroup fixes a boundary plane.** -/
theorem exists_forall_smul_eq_of_le {x : N} {B : Set N} (hB : TopManifold.boundary 3 N = B)
    {H : Subgroup (FundamentalGroup N x)}
    (hH : ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) :
    ∃ v : Canon.Piece x B, ∀ h ∈ H, h • v = v := by
  subst hB
  obtain ⟨S, ⟨a, γ, rfl⟩, K, ⟨g, rfl⟩, hK⟩ := hH
  refine ⟨g • Canon.Piece.of a.2 (qmk γ.symm), fun h hh => ?_⟩
  obtain ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, rfl⟩ := hK hh
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
  rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  show FundamentalGroup.fromPath (qmk (γ.symm.trans ((l.map continuous_subtype_val).trans γ))) •
    Canon.Piece.of a.2 (qmk γ.symm) = _
  rw [Canon.Piece.smul_of]
  refine ((Canon.Piece.of_trans a.2 a.2 (qmk γ.symm) (l.map continuous_subtype_val).symm
    fun t => (l _).2).symm.trans ?_).symm.trans rfl
  congr 1
  show _ = (Path.Homotopic.Quotient.symm (qmk (γ.symm.trans ((l.map _).trans γ)))).trans _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  generalize qmk (l.map continuous_subtype_val) = B
  generalize qmk γ = A
  have h : (A.symm.trans (B.trans A)).trans (A.symm.trans B.symm) = A.symm := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc A, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  generalize A.symm.trans (B.trans A) = C at h ⊢
  conv_rhs => rw [← h]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

variable (hor : Manifold.IsOrientableB (𝓡∂ 3) N) (hirr : IsIrreducible N)
  (htori : HasToroidalBoundary N) (hne : (TopManifold.boundary 3 N).Nonempty)
  (hinj : IsPi1Injective (TopManifold.boundary 3 N))

include hor hirr htori hne hinj

/-- **The stage at the top.**  If each free abelian subgroup of rank two is peripheral and the
manifold is not virtually boundary, then with the whole boundary in the cusps and no sides the
fundamental group acts as a stage without faces. -/
theorem exists_topStage (x : N)
    (hperiph : ∀ H : Subgroup (FundamentalGroup N x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K)
    (hvb : ¬ IsVirtuallyBoundary N)
    (m : Pattern.Marking N) (hcusp : m.cusp = TopManifold.boundary 3 N) (hsides : m.sides = ∅) :
    ∃ (F : Type) (_ : MulAction (FundamentalGroup N x) F) (D : SimpleGraph F) (W : Type)
      (_ : TopologicalSpace W) (p : W → N), Canon.IsUniversalCover p ∧
        Nonempty (Pattern.Stage m p (FundamentalGroup N x) D) := by
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have hb : TopManifold.boundary 3 N = Canon.manifoldBoundary 3 N := hM.boundary_eq_other
  obtain ⟨W, _, p, hp⟩ := hX.isOrientableManifold.1.exists_isUniversalCover
  obtain ⟨w₀, rfl⟩ := hp.surjective x
  have := hM.toOther.locallyPathConnectedSpace
  have := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
    hp.isCoveringMap.isLocalHomeomorph
  have hpat : m.patterned = ∅ := by simp [Pattern.Marking.patterned, hcusp]
  have hloc : LocallyPathConnectedSpace ↥(p ⁻¹' Canon.manifoldBoundary 3 N) := by
    rw [← hb]
    have := hM.isTopologicalManifold_boundary.locallyPathConnectedSpace
    exact Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
      (hp.isCoveringMap.restrictPreimage (TopManifold.boundary 3 N)).isLocalHomeomorph
  let e := TorusTheorem.deckLoopEquiv hp w₀
  have he : ∀ g, hp.deckLoop w₀ (e.symm g) = g := fun g => e.apply_symm_apply g
  let : MulAction (FundamentalGroup N (p w₀)) Empty :=
    { smul := fun _ u => u, one_smul := fun u => u.elim, mul_smul := fun _ _ u => u.elim }
  have hweb : ∀ (pl : Empty → Set W) (ln : Empty → Empty → Set W) (s : Set Empty),
      Pattern.web (⊥ : SimpleGraph Empty) pl ln s = ∅ := fun pl ln s => by
    rw [Pattern.web, eq_empty_of_isEmpty s]
    simp
  refine ⟨Empty, inferInstance, ⊥, W, inferInstance, p, hp, ⟨
    { deck := e.symm
      place := fun u => u.elim
      link := fun u => u.elim
      sign := fun u => u.elim
      isSurfacePattern :=
        { invariant := fun _ u => u.elim
          finite_faces := ⟨∅, fun u => u.elim⟩
          finite_adj := ⟨∅, fun u => u.elim⟩
          exists_colouring := ⟨0, fun u => u.elim, fun u => u.elim, fun _ u => u.elim⟩
          cliqueFree := SimpleGraph.cliqueFree_bot (by norm_num)
          two_cells := fun u => u.elim
          eq_or_eq_of_adj := fun u => u.elim
          link_connected := fun u => u.elim }
      sign_oriented := ⟨fun u => u.elim, ⟨fun u => u.elim, fun u => u.elim, fun u => u.elim,
        fun u => u.elim⟩, fun u => u.elim⟩
      sign_smul := fun _ u => u.elim
      sides_traces := by simp [hsides]
      torsionFree := fun g k hk h => eq_one_of_pow_eq_one_of_hasToroidalBoundary hor hirr htori
        hne hinj g k (Nat.pos_of_ne_zero hk) h
      peripheral := ?_
      place_smul := fun _ u => u.elim
      place_cases := fun u => u.elim
      place_subset := fun u => u.elim
      disjoint_place := fun u => u.elim
      adj_point := fun u => u.elim
      adj_vertices := fun u => u.elim
      malnormal := ?_
      fixed_le_two := fun _ _ u => u.elim
      exists_side := by simp [hsides]
      link_smul := fun _ u => u.elim
      link_comm := fun u => u.elim
      link_arc := fun u => u.elim
      disjoint_link_place := fun u => u.elim
      disjoint_link := fun u => u.elim
      link_subset := fun u => u.elim
      link_trace := fun u => u.elim
      link_trace_full := fun u => u.elim
      link_vertices := fun u => u.elim
      vertices_cover := by simp [hpat]
      trace_cover := by simp [hpat]
      reachable := fun u => u.elim
      spare := by simp [hpat]
      square_cases := fun u => u.elim
      region_cases := ?_
      cell_region := ?_ }⟩⟩
  · intro H hH
    obtain ⟨v, hv⟩ := exists_forall_smul_eq_of_le hb (hperiph H hH)
    obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ v
    rw [hcusp, hsides, hb, preimage_empty]
    refine ⟨z, hz, disjoint_empty _, fun h hh => ?_⟩
    rw [hp.smul_connectedComponentIn_eq_iff (B := Canon.manifoldBoundary 3 N) w₀ _ hz, he]
    exact hv h hh
  · rw [hcusp, hb]
    intro g hg v hv w hw hgv hgw
    rw [hp.smul_connectedComponentIn_eq_iff (B := Canon.manifoldBoundary 3 N) w₀ _ hv, he] at hgv
    rw [hp.smul_connectedComponentIn_eq_iff (B := Canon.manifoldBoundary 3 N) w₀ _ hw, he] at hgw
    rw [hp.connectedComponentIn_eq_pieceSet (B := Canon.manifoldBoundary 3 N) w₀ hv,
      hp.connectedComponentIn_eq_pieceSet (B := Canon.manifoldBoundary 3 N) w₀ hw,
      TorusTheorem.eq_of_smul_eq_of_toral hX hvb
        (fun H hH => exists_forall_smul_eq_of_le hb (hperiph H hH)) hg hgv hgw]
  · rintro c ⟨v, hv, rfl⟩
    simp only [hweb, sdiff_empty] at hv ⊢
    rw [hcusp]
    refine .inr ⟨v, hv, ?_, rfl⟩
    rw [hb] at hv ⊢
    refine hp.not_isCompact_connectedComponentIn hv ?_
    obtain ⟨f⟩ := TorusTheorem.nonempty_stabilizer_equiv hX (hp.pieceAt w₀ _ v hv)
    have : Infinite (MulAction.stabilizer (FundamentalGroup N (p w₀))
        (hp.pieceAt w₀ (Canon.manifoldBoundary 3 N) v hv)) :=
      Infinite.of_injective _ f.symm.injective
    refine (Set.infinite_range_of_injective (e.symm.injective.comp Subtype.val_injective)).mono
      (range_subset_iff.2 fun g : MulAction.stabilizer (FundamentalGroup N (p w₀))
        (hp.pieceAt w₀ (Canon.manifoldBoundary 3 N) v hv) => ?_)
    show e.symm g.1 • _ = _
    rw [hp.smul_connectedComponentIn_eq_iff (B := Canon.manifoldBoundary 3 N) w₀ _ hv, he]
    exact g.2
  · rintro s (⟨a, -⟩ | ⟨a, -⟩) <;> exact a.elim

end Manifold3

end

/-
Signed homeomorphisms of pieces and good maps of their mirror groups.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Sign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedExistence

/-!
# Signed homeomorphisms and good maps

Every isomorphism of the mirror groups of two pieces is followed by a homeomorphism, and every
homeomorphism follows an isomorphism of the same parity.  A followed map is good exactly when the
homeomorphism keeps the colours and has the sign.  So there is a signed homeomorphism exactly when
there is a good isomorphism of the mirror groups.

## Main results

* `LowDimensionalTopology.exists_homeomorph_followsMap`, `LowDimensionalTopology.exists_mulEquiv_followsMap`.
* `LowDimensionalTopology.exists_isGoodMap_of_signedHomeo`, `LowDimensionalTopology.signedHomeo_of_isGoodMap`.
* `LowDimensionalTopology.signedHomeo_iff_nonempty_mulEquiv`: the closed pieces.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.Refuter
open Manifold3 (tetrahedraSpace)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

variable {x y : PieceInput} {hx : IsPiece x} {hy : IsPiece y} {a b : ℕ}
  {P Q : List (List ℕ)} {hP : treeTest x.1 a P = true} {hQ : treeTest y.1 b Q = true}

namespace BoundaryModel

/-- The parity that is odd at the mirrors is the parity of the model. -/
theorem eq_parity (B : BoundaryModel hx hP) {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    (hπ : IsMirrorParity x P π) : π = (MirrorGroup.parity _).comp B.equiv.toMonoidHom := by
  refine mirrorHom_ext hP (PresentedGroup.ext fun i => ?_) fun v hv => ?_
  · change π (mirrorIncl hP _ (listedVal _ [(i, true)])) =
      MirrorGroup.parity _ (B.equiv (mirrorIncl hP _ (listedVal _ [(i, true)])))
    rw [B.equiv_incl, MirrorGroup.parity_incl]
    rcases lt_or_ge i (pairBound x.1) with hi | hi
    · rw [mirrorIncl_pair hP hi]
      refine (hπ i (Nat.lt_add_right _ hi)).trans ?_
      rw [getD_mirrorBits (Nat.lt_add_right _ hi), decide_eq_false (not_le.2 hi)]
      rfl
    · rw [listedVal_of_le (P := listPresentation x.1 P) hi, map_one]
      exact map_one π
  · have hk : mirrorGen x.1 v < pairBound x.1 + (x.1.1 + 1) :=
      Nat.add_lt_add_left (Nat.lt_succ_of_le hv) _
    refine (hπ (mirrorGen x.1 v) hk).trans ?_
    rw [getD_mirrorBits hk]
    by_cases hm : SameMember (x.1.1, sideList x.1) v v
    · obtain ⟨j, ⟨l, hl⟩, -⟩ := B.exists_walk v hm
      simp [mirrorGen, hm, MonoidHom.comp_apply, mirrorVal_eq_conj_of_walk hP hl,
        B.equiv_mirror, MirrorGroup.parity_mirror, parityVal]
    · simp [mirrorGen, hm, MonoidHom.comp_apply, mirrorVal_eq_one hv hm, parityVal]

/-- An isomorphism of mirror groups leaves no side unpartnered. -/
theorem num_pos_of_mulEquiv (B : BoundaryModel hx hP) (B' : BoundaryModel hy hQ)
    (Ψ : pieceGroup x P ≃* pieceGroup y Q) (hB : 0 < B.num) : 0 < B'.num := by
  by_contra h0
  have : IsEmpty (Fin B'.num) := by
    rw [Nat.eq_zero_of_not_pos h0]
    infer_instance
  let Φ : MirrorGroup (boundaryGroups B.point B.path) ≃*
      MirrorGroup (boundaryGroups B'.point B'.path) := B.equiv.symm.trans (Ψ.trans B'.equiv)
  have hpar : MirrorGroup.parity _ (Φ (MirrorGroup.mirror _ ⟨0, hB⟩)) = 1 :=
    DFunLike.congr_fun (MirrorGroup.hom_ext (H := boundaryGroups B'.point B'.path)
      (g := (1 : _ →* Multiplicative (ZMod 2))) (MonoidHom.ext fun u => by simp) isEmptyElim) _
  have hfin : IsOfFinOrder (Φ (MirrorGroup.mirror _ ⟨0, hB⟩)) := isOfFinOrder_iff_pow_eq_one.2
    ⟨2, two_pos, by rw [pow_two, ← map_mul, MirrorGroup.mirror_mul_self, map_one]⟩
  have h1 := MirrorGroup.eq_one_of_isOfFinOrder_of_parity
    (fun _ => eq_one_of_isOfFinOrder_of_isTopologicalHaken hy.isHaken hy.noSphere _) hfin hpar
  rw [map_eq_one_iff _ Φ.injective] at h1
  have h2 := congrArg (MirrorGroup.parity _) h1
  rw [map_one, MirrorGroup.parity_mirror] at h2
  exact absurd h2 (by decide)

/-- Without sides the presented mirror group is the group of loops. -/
theorem nonempty_loops_mulEquiv (B : BoundaryModel hx hP) [IsEmpty (Fin B.num)] :
    Nonempty (FundamentalGroup x.space (labelVertex (treeTest_iff.1 hP).2.1) ≃* pieceGroup x P) :=
  ⟨(MonoidHom.toMulEquiv (MirrorGroup.incl (boundaryGroups B.point B.path))
    (MirrorGroup.toBase (boundaryGroups B.point B.path))
    (MonoidHom.ext fun g => MirrorGroup.toBase_incl (boundaryGroups B.point B.path) g)
    (MirrorGroup.hom_ext (MonoidHom.ext fun g => by simp) isEmptyElim)).trans B.equiv.symm⟩

/-- Without chosen labels the boundary is empty. -/
theorem manifoldBoundary_eq_empty (B : BoundaryModel hx hP) [IsEmpty (Fin B.num)] :
    manifoldBoundary 3 x.space = ∅ :=
  eq_empty_of_forall_notMem fun p hp =>
    isEmptyElim (B.bijective_mk.2 (ConnectedComponents.mk ⟨p, hp⟩)).choose

end BoundaryModel

variable (hx hy hP hQ)

include hx hy hP hQ

/-- **Every isomorphism of the mirror groups of two pieces is followed by a homeomorphism.** -/
theorem exists_homeomorph_followsMap (Ψ : pieceGroup x P ≃* pieceGroup y Q) :
    ∃ h : x.space ≃ₜ y.space, FollowsMap hx hy hP hQ Ψ.toMonoidHom h := by
  obtain ⟨B⟩ := hx.exists_boundaryModel hP
  obtain ⟨B'⟩ := hy.exists_boundaryModel hQ
  have := hx.compactSpace
  have := hy.compactSpace
  have := hx.connectedSpace
  have := hy.connectedSpace
  rcases Nat.eq_zero_or_pos B.num with h0 | hpos
  · have h0' : B'.num = 0 :=
      Nat.eq_zero_of_not_pos fun h' => (h0 ▸ B'.num_pos_of_mulEquiv B Ψ.symm h').false
    have : IsEmpty (Fin B.num) := by
      rw [h0]
      infer_instance
    have : IsEmpty (Fin B'.num) := by
      rw [h0']
      infer_instance
    obtain ⟨φ⟩ := B.nonempty_loops_mulEquiv
    obtain ⟨φ'⟩ := B'.nonempty_loops_mulEquiv
    obtain ⟨h, -⟩ := Canon.exists_homeomorph_inducing_of_isHaken_closed
      (hx.isHaken_of_boundary_eq_empty B.manifoldBoundary_eq_empty)
      (hy.isHaken_of_boundary_eq_empty B'.manifoldBoundary_eq_empty)
      B.manifoldBoundary_eq_empty B'.manifoldBoundary_eq_empty (φ.trans (Ψ.trans φ'.symm))
    exact ⟨h, fun v hv => isEmptyElim (B.exists_walk v hv).choose⟩
  · have : Nonempty (Fin B.num) := ⟨⟨0, hpos⟩⟩
    have : Nonempty (Fin B'.num) := ⟨⟨0, B.num_pos_of_mulEquiv B' Ψ hpos⟩⟩
    obtain ⟨σ, h, e, p, hr⟩ := exists_homeomorph_of_mulEquiv_mirrorGroup
      hx.isOrientableManifold hy.isOrientableManifold hx.isIrreducible hy.isIrreducible
      hx.isPi1Injective hy.isPi1Injective hx.isEmpty_sphere hy.isEmpty_sphere
      B.bijective_mk B'.bijective_mk (B.equiv.symm.trans (Ψ.trans B'.equiv))
    exact ⟨h, followsMap_of_isRealisedBy B B' Ψ hr⟩

/-- **Every homeomorphism of pieces follows an isomorphism of their mirror groups**, which keeps
the parities of the mirrors. -/
theorem exists_mulEquiv_followsMap (h : x.space ≃ₜ y.space) :
    ∃ Ψ : pieceGroup x P ≃* pieceGroup y Q, FollowsMap hx hy hP hQ Ψ.toMonoidHom h ∧
      ∀ (π : pieceGroup x P →* Multiplicative (ZMod 2))
        (π' : pieceGroup y Q →* Multiplicative (ZMod 2)),
        IsMirrorParity x P π → IsMirrorParity y Q π' → π'.comp Ψ.toMonoidHom = π := by
  obtain ⟨B⟩ := hx.exists_boundaryModel hP
  obtain ⟨B'⟩ := hy.exists_boundaryModel hQ
  have := hy.pathConnectedSpace
  obtain ⟨σ, hσ⟩ := exists_equiv_of_joined (hx.sideMap hy h) B.exists_joined B'.exists_joined
  let e : manifoldBoundary 3 x.space ≃ₜ manifoldBoundary 3 y.space :=
    (h.image _).trans (Homeomorph.setCongr (Canon.image_manifoldBoundary h))
  have p : Path (h (labelVertex (treeTest_iff.1 hP).2.1))
      (labelVertex (treeTest_iff.1 hQ).2.1) := PathConnectedSpace.somePath _ _
  obtain ⟨Θ, hr, hpar⟩ := exists_mulEquiv_mirrorGroup_of_homeomorph
    (a := B.point) (γ := B.path) (a' := B'.point) (γ' := B'.path) h e (fun _ => rfl) σ
    (fun j => by
      have hj := (hσ j).map hy.boundaryEquiv.symm.continuous
      rw [coe_sideMap_boundary h e (fun _ => rfl), Homeomorph.symm_apply_apply] at hj
      exact hj)
    p
  refine ⟨B.equiv.trans (Θ.trans B'.equiv.symm), ?_, fun π π' hπ hπ' => ?_⟩
  · refine followsMap_of_isRealisedBy B B' (B.equiv.trans (Θ.trans B'.equiv.symm))
      (σ := σ) (e := e) (p := p) ?_
    convert hr using 1
    ext u
    simp
  · rw [B.eq_parity hπ, B'.eq_parity hπ']
    refine MonoidHom.ext fun u => ?_
    show MirrorGroup.parity _ (B'.equiv (B'.equiv.symm (Θ (B.equiv u)))) = _
    rw [B'.equiv.apply_symm_apply]
    exact hpar (B.equiv u)

/-- **A signed homeomorphism gives a good isomorphism of mirror groups**, of the same parity. -/
theorem exists_isGoodMap_of_signedHomeo {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    (hπ : IsMirrorParity x P π) {π' : pieceGroup y Q →* Multiplicative (ZMod 2)}
    (hπ' : IsMirrorParity y Q π') {e : Bool} (h : SignedHomeo x y e) :
    ∃ Ψ : pieceGroup x P ≃* pieceGroup y Q,
      IsGoodMap ((x, y), e) P Q Ψ.toMonoidHom ∧ π'.comp Ψ.toMonoidHom = π := by
  obtain ⟨h, hc, hs⟩ := h
  obtain ⟨Ψ, F, hΨ⟩ := exists_mulEquiv_followsMap hx hy hP hQ h
  exact ⟨Ψ, ⟨F.mirrorKeepsColours_iff.2 hc, F.mirrorHasSign_of_hasSign hs⟩, hΨ π π' hπ hπ'⟩

/-- **A good isomorphism of mirror groups gives a signed homeomorphism.** -/
theorem signedHomeo_of_isGoodMap {Ψ : pieceGroup x P ≃* pieceGroup y Q} {e : Bool}
    (hg : IsGoodMap ((x, y), e) P Q Ψ.toMonoidHom) : SignedHomeo x y e := by
  obtain ⟨h, F⟩ := exists_homeomorph_followsMap hx hy hP hQ Ψ
  exact ⟨h, F.mirrorKeepsColours_iff.1 hg.1, F.hasSign_of_mirrorHasSign hg.2⟩

/-- **Closed pieces**: a signed homeomorphism is an isomorphism of the groups. -/
theorem signedHomeo_iff_nonempty_mulEquiv (h₀ : sideList x.1 = []) (h₀' : sideList y.1 = [])
    {e : Bool} :
    SignedHomeo x y e ↔ Nonempty (pieceGroup x P ≃* pieceGroup y Q) := by
  constructor
  · rintro ⟨h, -, -⟩
    exact ⟨(exists_mulEquiv_followsMap hx hy hP hQ h).choose⟩
  · rintro ⟨Ψ⟩
    obtain ⟨h, -⟩ := exists_homeomorph_followsMap hx hy hP hQ Ψ
    refine ⟨h, fun p u hu => by simp [h₀] at hu, fun g _ σ τ σ' τ' _ _ => ?_⟩
    simp [PieceInput.sidePairing, pairing, chainEval, h₀, h₀']

end LowDimensionalTopology

end

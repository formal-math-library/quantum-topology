import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Components
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscSurface
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.FrameDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SurfaceGroups

/-!
# Disc systems of sides without surface groups

A compact side in which spheres bound balls, each component of which meets the edge and whose
group holds no infinite group of a closed surface, is cut into balls by slabs: disc cuts end in
sides with injective edge, whose edges are then spheres, and the discs of the cuts give the slabs.

## Main definitions

* `Canon.Chartwise.HasBallSlabs`

## Main results

* `Canon.Chartwise.IsCompactSide.hasBallSlabs`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- A closed curve in a component that is null in the space is null in the component. -/
theorem nullhomotopic_of_connectedComponent {X : Type*} [TopologicalSpace X] {x : X}
    (γ : C(Circle, connectedComponent x))
    (h : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(connectedComponent x, X)).comp γ).Nullhomotopic) :
    γ.Nullhomotopic := by
  obtain ⟨y, ⟨H⟩⟩ := h
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hH : ∀ q, H q ∈ connectedComponent x := fun q => (connectedComponent_eq (γ 1).2).ge
    ((isPreconnected_range H.continuous).subset_connectedComponent
      ⟨(0, 1), H.apply_zero 1⟩ (mem_range_self q))
  exact ⟨⟨y, (H.apply_one 1).subst (motive := fun v => v ∈ connectedComponent x) (hH (1, 1))⟩, ⟨{
    toFun := fun q => ⟨H q, hH q⟩
    continuous_toFun := H.continuous.subtype_mk hH
    map_zero_left := fun z => Subtype.ext (H.apply_zero z)
    map_one_left := fun z => Subtype.ext (H.apply_one z) }⟩⟩

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] {h k h₁ : N → ℝ}

/-- Slabs cut the side into balls. -/
def HasBallSlabs (h : N → ℝ) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Slab → N), SlabsInBody e {x | 0 ≤ h x} {x | h x = 0} ∧
    ∀ z ∈ slabComplement e {x | 0 ≤ h x},
      Nonempty (connectedComponentIn (slabComplement e {x | 0 ≤ h x}) z ≃ₜ closedBall (0 : E3) 1)

omit [ChartedSpace E3 N] in
/-- A homeomorphism of the manifold that carries side and edge carries slabs that cut into balls. -/
theorem HasBallSlabs.of_homeomorph (hk : HasBallSlabs k) (f : N ≃ₜ N)
    (hside : f '' {x | 0 ≤ k x} = {x | 0 ≤ h x}) (hedge : f '' {x | k x = 0} = {x | h x = 0}) :
    HasBallSlabs h := by
  obtain ⟨m, e, he, hball⟩ := hk
  refine ⟨m, fun i => f ∘ e i,
    hside ▸ hedge ▸ he.transport f.continuous.continuousOn f.injective.injOn, fun z hz => ?_⟩
  rw [← hside] at hz ⊢
  exact he.nonempty_homeomorph_component_transport f.continuous.continuousOn f.injective.injOn
    hball hz

variable [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A compact side is a manifold with the edge as boundary. -/
theorem IsCompactSide.slabsInBody_elim0 (hh : IsCompactSide h) :
    SlabsInBody (Fin.elim0 : Fin 0 → Slab → N) {x | 0 ≤ h x} {x | h x = 0} := by
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  let := cs
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  refine ⟨(isTopologicalManifoldWithBoundary_of_chartedSpace :
      IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x}), hh.isCompact, ?_, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  show Subtype.val '' manifoldBoundary 3 {x // 0 ≤ h x} = _
  rw [hbd]
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, (show h x = 0 from hx).ge⟩, hx, rfl⟩⟩

/-- The open side includes injectively on fundamental groups in the side, and there is a push of
the side into it that is so as well. -/
theorem IsCompactSide.exists_push_openSide (hh : IsCompactSide h) :
    (∀ x, Injective (FundamentalGroup.map (⟨fun y => ⟨y.1, le_of_lt y.2⟩, by fun_prop⟩ :
      C({y // 0 < h y}, {y // 0 ≤ h y})) x)) ∧
    ∃ p : C({y // 0 ≤ h y}, {y // 0 < h y}), ∀ x, Injective (FundamentalGroup.map p x) := by
  obtain ⟨δ, hδ, hs⟩ := hh.exists_shrink
  obtain ⟨e, F, hF, he, -⟩ := hs δ hδ.le le_rfl
  let i : C({y // 0 < h y}, {y // 0 ≤ h y}) := ⟨fun y => ⟨y.1, le_of_lt y.2⟩, by fun_prop⟩
  let p : C({y // 0 ≤ h y}, {y // 0 < h y}) :=
    ⟨fun y => ⟨e y, hδ.trans_le ((he y).2 y.2)⟩, by fun_prop⟩
  have h1 : (ContinuousMap.id _).Homotopic (i.comp p) := ⟨{
    toFun := fun q => ⟨F (q.1, q.2.1), q.2.2.trans (hF _ _)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun y => Subtype.ext (F.apply_zero _)
    map_one_left := fun y => Subtype.ext (F.apply_one _) }⟩
  have h2 : (ContinuousMap.id _).Homotopic (p.comp i) := ⟨{
    toFun := fun q => ⟨F (q.1, q.2.1), q.2.2.trans_le (hF _ _)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun y => Subtype.ext (F.apply_zero _)
    map_one_left := fun y => Subtype.ext (F.apply_one _) }⟩
  exact ⟨fun x =>
    fundamentalGroup_map_injective_of_comp (fundamentalGroup_map_injective_of_homotopic
      h2 (fundamentalGroup_map_id_injective x)), p, fun x => fundamentalGroup_map_injective_of_comp
      (fundamentalGroup_map_injective_of_homotopic h1 (fundamentalGroup_map_id_injective x))⟩

/-- The group of the cut side embeds in that of the side. -/
theorem IsHandleCut.exists_injective_map_side {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}
    (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e) (hk : IsCompactSide k)
    (hh₁ : IsCompactSide h₁) :
    ∃ c : C({y // 0 ≤ h₁ y}, {y // 0 ≤ k y}), ∀ x, Injective (FundamentalGroup.map c x) := by
  obtain ⟨-, p, hp⟩ := hh₁.exists_push_openSide
  obtain ⟨hi, -⟩ := hk.exists_push_openSide
  let j : C({y // 0 < h₁ y}, {y // 0 < k y}) := ⟨fun y => ⟨y, hc.pos_of_pos he y.2⟩, by fun_prop⟩
  let i : C({y // 0 < k y}, {y // 0 ≤ k y}) := ⟨fun y => ⟨y.1, le_of_lt y.2⟩, by fun_prop⟩
  refine ⟨(i.comp j).comp p, fun x => ?_⟩
  have heq : ⇑(FundamentalGroup.map ((i.comp j).comp p) x) = FundamentalGroup.map i (j (p x)) ∘
      FundamentalGroup.map j (p x) ∘ FundamentalGroup.map p x := funext fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk q => rfl
  rw [heq]
  exact (hi _).comp ((hc.fundamentalGroup_map_injective he _).comp (hp x))

/-- When the edge is injective and the groups hold no surface groups, the edge consists of spheres
and the side of balls. -/
theorem IsCompactSide.hasBallSlabs_of_hasInjectiveEdge (o : ManifoldOrientation (𝓡 3) N)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hi : HasInjectiveEdge h)
    (hcl : ∀ C, IsClopen C → C ⊆ {x | 0 ≤ h x} → C = ∅)
    (hG : ∀ x, HasNoSurfaceSubgroup (FundamentalGroup {y // 0 ≤ h y} x)) : HasBallSlabs h := by
  refine ⟨0, Fin.elim0, hh.slabsInBody_elim0, ?_⟩
  rw [slabComplement, iUnion_of_empty, sdiff_empty]
  intro z hz
  obtain ⟨x, hxz, hx⟩ : ∃ x ∈ connectedComponentIn {y | 0 ≤ h y} z, h x = 0 := by
    by_contra! hno
    exact Set.Nonempty.ne_empty ⟨z, mem_connectedComponentIn hz⟩
      (hcl _ (hh.isClopen_component hz hno) (connectedComponentIn_subset _ _))
  rw [connectedComponentIn_eq hxz]
  refine hh.nonempty_homeomorph_closedBall hb hx ?_
  by_contra hns
  rw [not_nonempty_iff] at hns
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  let := cs
  have := hM
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  have : CompactSpace {y // 0 ≤ h y} := isCompact_iff_compactSpace.1 hh.isCompact
  have hor := hh.isOrientableManifold (isOrientableManifold_of_manifoldOrientation o)
  let w : manifoldBoundary 3 {y // 0 ≤ h y} := ⟨⟨x, hx.ge⟩, hbd.ge hx⟩
  let eB : manifoldBoundary 3 {y // 0 ≤ h y} ≃ₜ {y | h y = 0} :=
    { toFun := fun p => ⟨p.1.1, hbd.le p.2⟩
      invFun := fun p => ⟨⟨p.1, (show h p.1 = 0 from p.2).ge⟩, hbd.ge p.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomp : eB '' connectedComponent w = connectedComponent (⟨x, hx⟩ : {y | h y = 0}) :=
    (eB.continuous.image_connectedComponent_subset w).antisymm fun y hy => ⟨eB.symm y, by
      exact eB.symm.continuous.mapsTo_connectedComponent _ hy, eB.apply_symm_apply y⟩
  have hA := hor.isClosedTopologicalManifold_boundaryComponent w
  have := hA.compactSpace
  have : ConnectedSpace (connectedComponent w) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hnsA : IsEmpty (connectedComponent w ≃ₜ sphere (0 : E3) 1) := ⟨fun q => hns.false
    (((Homeomorph.setCongr (show connectedComponentIn {y | h y = 0} x =
        Subtype.val '' (eB '' connectedComponent w) by
          rw [hcomp, connectedComponentIn_eq_image (show x ∈ {y | h y = 0} from hx)])).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
      ((eB.image _).symm.trans q))⟩
  let a : connectedComponent w := ⟨w, mem_connectedComponent⟩
  have := (hor.isOrientableManifold_boundaryComponent w).infinite_fundamentalGroup
    hA.interior_eq_univ
    hnsA a
  let ι : C(connectedComponent w, {y // 0 ≤ h y}) := ⟨fun p => p.1.1, by fun_prop⟩
  refine hG _ (connectedComponent w) hA a (FundamentalGroup.map ι a) ?_
  by_contra hni
  obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective ι hni
  refine hγ (nullhomotopic_of_connectedComponent γ ?_)
  let γE : C(Circle, {y | h y = 0}) := ⟨fun z => eB (γ z).1, by fun_prop⟩
  obtain ⟨y, hy⟩ := hi.discsRetreat.nullhomotopic γE (ι.comp γ) (fun z => rfl) hnull
  exact (show γE.Nullhomotopic from ⟨y, hy⟩).comp_right ⟨eB.symm, eB.symm.continuous⟩

/-- Compact sides in which spheres bound balls, whose components meet the edge and whose groups
hold no surface groups, are cut into balls by slabs. -/
theorem IsCompactSide.hasBallSlabs (o : ManifoldOrientation (𝓡 3) N) (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x})
    (hcl : ∀ C, IsClopen C → C ⊆ {x | 0 ≤ h x} → C = ∅)
    (hG : ∀ x, HasNoSurfaceSubgroup (FundamentalGroup {y // 0 ≤ h y} x)) : HasBallSlabs h := by
  refine IsCompactSide.induction_disc (Q := fun h =>
    (∀ C, IsClopen C → C ⊆ {x | 0 ≤ h x} → C = ∅) →
      (∀ x, HasNoSurfaceSubgroup (FundamentalGroup {y // 0 ≤ h y} x)) → HasBallSlabs h)
    (R := IsShrinkHeight) (fun h hh => hh.exists_shrink)
    (fun h hh hb hi => hh.hasBallSlabs_of_hasInjectiveEdge o hb hi)
    (fun h ε e τ h₁ _ _ hε hs hk _ he _ hc _ ih hcl hG => ?_) hh hb hcl hG
  set k : N → ℝ := fun x => h x - ε
  have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hk
  have hsub : {x | 0 ≤ h₁ x} ⊆ {x | 0 ≤ h x} := fun x hx =>
    hε.le.trans (sub_nonneg.1 (hc.nonneg_of_nonneg he hx))
  obtain ⟨f, F, hF, hf, hf'⟩ := hs
  -- the groups of the cut side
  have hG₁ : ∀ x, HasNoSurfaceSubgroup (FundamentalGroup {y // 0 ≤ h₁ y} x) := fun x => by
    obtain ⟨c, hci⟩ := hc.exists_injective_map_side he hk hh₁
    let g : C({y // 0 ≤ k y}, {y // 0 ≤ h y}) :=
      ⟨fun y => ⟨f.symm y.1, (hf _).1 (by rw [f.apply_symm_apply]; exact sub_nonneg.1 y.2)⟩,
        by fun_prop⟩
    let g' : C({y // 0 ≤ h y}, {y // 0 ≤ k y}) :=
      ⟨fun y => ⟨f y.1, sub_nonneg.2 ((hf _).2 y.2)⟩, by fun_prop⟩
    have hg : ∀ z, Injective (FundamentalGroup.map g z) := fun z => by
      refine fundamentalGroup_map_injective_of_comp (g := g') ?_
      rw [show g'.comp g = ContinuousMap.id _ from
        ContinuousMap.ext fun y => Subtype.ext (f.apply_symm_apply _)]
      exact fundamentalGroup_map_id_injective z
    exact (hG (g (c x))).of_injective
      (f := (FundamentalGroup.map g (c x)).comp (FundamentalGroup.map c x)) ((hg _).comp (hci x))
  obtain ⟨m, es, hes, hball⟩ := ih (fun C hC hCs => hcl C hC (hCs.trans hsub)) hG₁
  suffices hk' : HasBallSlabs k by
    refine hk'.of_homeomorph f.symm ?_ ?_
    · ext x
      rw [f.image_symm, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, sub_nonneg, hf]
    · ext x
      rw [f.image_symm, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, sub_eq_zero]
      constructor
      · exact fun hx => le_antisymm (not_lt.1 fun hlt => ((hf' x).2 hlt).ne' hx) ((hf x).1 hx.ge)
      · exact fun hx => le_antisymm (not_lt.1 fun hlt => ((hf' x).1 hlt).ne' hx) ((hf x).2 hx.ge)
  -- the disc of the cut
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hk.exists_sideManifold
  obtain ⟨S, D, hS, -, -, ⟨Φ⟩, ⟨ψ⟩⟩ := hc.exists_cutFrame_disc he hk hval hbd hinv
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have : Nonempty {x // 0 ≤ k x} := ⟨(ψ ⟨0, mem_closedBall_self zero_le_one⟩).1⟩
  obtain ⟨e₁, he₁, hball₁⟩ := D.exists_slabsInBody_cutCore hk hbd hS.1 hh₁ Φ hes
  have hcl0 : IsClosed (S \ ∅) := by simpa using hS.1
  set D' := D.restrict (empty_subset S) isClosed_empty hcl0
  have hcore : D'.cutCore = univ :=
    compl_univ_iff.2 (image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => p.1.2.elim))
  have hedge : D'.coreEdge = manifoldBoundary 3 {x // 0 ≤ k x} := by
    rw [CutFrame.coreEdge, hcore, inter_univ]
    exact union_eq_left.2 (by rintro _ ⟨p, -, rfl⟩; exact p.1.2.elim)
  have hU : SlabsInBody (Fin.elim0 : Fin 0 → Slab → {x // 0 ≤ k x}) D'.cutCore D'.coreEdge := by
    rw [hcore, hedge]
    have := ChartedSpace.secondCountable_of_sigmaCompact E3 N
    have : SecondCountableTopology {x // 0 ≤ k x} := IsEmbedding.subtypeVal.secondCountableTopology
    refine ⟨isTopologicalManifoldWithBoundary_of_chartedSpace.of_homeomorph
      (Homeomorph.Set.univ _).symm, isCompact_univ, ?_, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
    rw [← image_manifoldBoundary (Homeomorph.Set.univ {x // 0 ≤ k x}).symm, image_image]
    exact image_id' _
  let L : closedBall (0 : E2) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.subtype fun z => by
      show z ∈ closedBall (0 : E2) 1 ↔ Complex.orthonormalBasisOneI.repr.symm z ∈ closedBall 0 1
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  obtain ⟨n, e₂, he₂, hball₂⟩ := D.exists_slabs_of_discs (empty_subset S) isClosed_empty hcl0
    (k := 1) (fun _ => L.trans ψ) (fun _ => (L.trans ψ).continuous)
    (fun p q hpq => Prod.ext (Subsingleton.elim _ _) ((L.trans ψ).injective hpq))
    (eq_univ_of_forall (fun s => mem_iUnion.2 ⟨0, (L.trans ψ).surjective s⟩) |>.trans
      (eq_univ_of_forall fun s => notMem_empty _).symm)
    (fun _ => CutFrame.mem_boundary_iff_norm_eq_one hS (L.trans ψ)) hU he₁ (hball₁ hball)
  -- back in the manifold
  rw [hcore] at he₂ hball₂
  rw [hedge] at he₂
  have hside : Subtype.val '' (univ : Set {x // 0 ≤ k x}) = {x | 0 ≤ k x} := by simp
  have hedge' : Subtype.val '' manifoldBoundary 3 {x // 0 ≤ k x} = {x | k x = 0} := by
    rw [hbd]
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, (show k x = 0 from hx).ge⟩, hx, rfl⟩⟩
  refine ⟨n, fun i => Subtype.val ∘ e₂ i, hside ▸ hedge' ▸
    he₂.transport continuous_subtype_val.continuousOn Subtype.val_injective.injOn, fun z hz => ?_⟩
  rw [← hside] at hz ⊢
  exact he₂.nonempty_homeomorph_component_transport continuous_subtype_val.continuousOn
    Subtype.val_injective.injOn hball₂ hz

end Chartwise

end Canon

end

import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.CoverBoundary
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.RegionBoundary
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Sheets
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.Topology.CoveringPreimage
import Canon.Other.Proofs.Lemmas.Topology.Retract
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCover
import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverPaths

/-!
# A region between commensurable sheets

Let a 3-manifold without boundary and with trivial second homotopy group be cut by a π₁-injective
surface whose pieces have infinite stabilisers. If two edges at a vertex of the tree of the surface
have commensurable stabilisers, they are the only edges there: in the covering of the closed
region by the common stabiliser both are compact boundary surfaces, and one carries the group.

## Main results

* `Canon.TwoSidedCut.eq_or_eq_of_relIndex_ne_zero`
-/

noncomputable section

open Set Topology Filter MulAction
open scoped Topology.Homotopy

namespace Canon

namespace IsUniversalCover

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (hp : IsUniversalCover p) (w₀ : W) {A : Set M}

theorem deckLoop_one_smul (v : Piece (p w₀) A) : hp.deckLoop w₀ 1 • v = v := by
  obtain ⟨w, hw, rfl⟩ := hp.exists_pieceAt_eq w₀ v
  exact (hp.pieceAt_deck w₀ 1 w hw hw).symm.trans rfl

theorem deckLoop_mul_smul (δ ε : deckTransformations p) (v : Piece (p w₀) A) :
    hp.deckLoop w₀ (δ * ε) • v = hp.deckLoop w₀ δ • hp.deckLoop w₀ ε • v := by
  obtain ⟨w, hw, rfl⟩ := hp.exists_pieceAt_eq w₀ v
  have h : ∀ η : deckTransformations p, p (η • w) ∈ A := fun η => (η.2 w).symm ▸ hw
  have h' : p (δ • ε • w) ∈ A := (δ.2 _).symm ▸ h ε
  rw [← hp.pieceAt_deck w₀ ε w hw (h ε), ← hp.pieceAt_deck w₀ δ _ (h ε) h',
    ← hp.pieceAt_deck w₀ (δ * ε) w hw (h _)]
  rfl

/-- The homeomorphisms over the base whose loops fix two given pieces. -/
def deckStabilizer (u v : Piece (p w₀) A) : Subgroup (deckTransformations p) where
  carrier := {δ | hp.deckLoop w₀ δ • u = u ∧ hp.deckLoop w₀ δ • v = v}
  mul_mem' {a b} ha hb := by
    constructor
    · rw [hp.deckLoop_mul_smul w₀, hb.1, ha.1]
    · rw [hp.deckLoop_mul_smul w₀, hb.2, ha.2]
  one_mem' := ⟨hp.deckLoop_one_smul w₀ u, hp.deckLoop_one_smul w₀ v⟩
  inv_mem' {a} ha := by
    constructor
    · conv_lhs => rw [← ha.1, ← hp.deckLoop_mul_smul w₀, inv_mul_cancel, hp.deckLoop_one_smul w₀]
    · conv_lhs => rw [← ha.2, ← hp.deckLoop_mul_smul w₀, inv_mul_cancel, hp.deckLoop_one_smul w₀]

theorem mem_deckStabilizer_iff {u v : Piece (p w₀) A} {δ : deckTransformations p} :
    δ ∈ hp.deckStabilizer w₀ u v ↔
      hp.deckLoop w₀ δ • u = u ∧ hp.deckLoop w₀ δ • v = v :=
  Iff.rfl

theorem smul_mem_pieceSet_iff {v : Piece (p w₀) A} {δ : deckTransformations p}
    (h : hp.deckLoop w₀ δ • v = v) {w : W} :
    δ • w ∈ hp.pieceSet w₀ v ↔ w ∈ hp.pieceSet w₀ v := by
  constructor
  · rintro ⟨hw, he⟩
    have hw' : p w ∈ A := δ.2 w ▸ hw
    refine ⟨hw', smul_left_cancel (hp.deckLoop w₀ δ) ?_⟩
    rw [← hp.pieceAt_deck w₀ δ w hw' hw, he, h]
  · rintro ⟨hw, he⟩
    exact ⟨(δ.2 w).symm ▸ hw, by rw [hp.pieceAt_deck w₀ δ w hw, he, h]⟩

end IsUniversalCover

namespace TwoSidedCut

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W)

theorem smul_mem_region_iff {r : Piece (p w₀) C.surfaceᶜ} {δ : deckTransformations p}
    (h : hp.deckLoop w₀ δ • r = r) {w : W} :
    δ • w ∈ C.region hp w₀ r ↔ w ∈ C.region hp w₀ r := by
  refine or_congr (hp.smul_mem_pieceSet_iff w₀ h) ?_
  constructor <;> rintro ⟨hw, he⟩
  · have hw' : p w ∈ C.surface := δ.2 w ▸ hw
    rw [hp.pieceAt_deck w₀ δ w hw' hw, C.minus_smul, C.plus_smul] at he
    exact ⟨hw', he.imp (fun e => smul_left_cancel _ (e.trans h.symm))
      fun e => smul_left_cancel _ (e.trans h.symm)⟩
  · refine ⟨(δ.2 w).symm ▸ hw, ?_⟩
    rw [hp.pieceAt_deck w₀ δ w hw, C.minus_smul, C.plus_smul]
    exact he.imp (fun e => by rw [e, h]) fun e => by rw [e, h]

variable [LocallyPathConnectedSpace W] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] [LocallyCompactSpace W]

omit [PathConnectedSpace M] in
/-- A piece whose stabiliser has a subgroup of finite index fixing another piece is covered by
the translates of a compact set by the common stabiliser. -/
theorem exists_isCompact_pieceSet_subset_iUnion (e₁ e₂ : Piece (p w₀) C.surface)
    (hfin : (stabilizer (FundamentalGroup M (p w₀)) e₁ ⊓ stabilizer _ e₂).relIndex
      (stabilizer (FundamentalGroup M (p w₀)) e₂) ≠ 0) :
    ∃ K ⊆ hp.pieceSet w₀ e₂, IsCompact K ∧ ∀ w ∈ hp.pieceSet w₀ e₂,
      ∃ δ ∈ hp.deckStabilizer w₀ e₁ e₂, δ • w ∈ K := by
  have := hp.simplyConnectedSpace
  have := C.locallyPathConnectedSpace_surface
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  obtain ⟨w₂, hw₂⟩ := (hp.isPathConnected_pieceSet w₀ e₂).nonempty
  set c := hp.pieceSet w₀ e₂
  let f : c → C.surface := fun z => ⟨p z, z.2.1⟩
  have hf := C.isLocalHomeomorph_pieceSet hp w₀ e₂
  -- a compact piece of the sheet onto the component
  have : LocallyCompactSpace c :=
    (C.isClosed_pieceSet hp w₀ e₂).isClosedEmbedding_subtypeVal.locallyCompactSpace
  choose N hNc hN using fun z : c => exists_compact_mem_nhds z
  have hsurj : connectedComponent (⟨p w₂, hw₂.1⟩ : C.surface) ⊆
      ⋃ z, f '' interior (N z) := fun y hy => by
    rw [← pathComponent_eq_connectedComponent] at hy
    obtain ⟨η⟩ := hy
    have hq : IsCoveringMap (C.surface.restrictPreimage p) :=
      hp.isCoveringMap.restrictPreimage C.surface
    set Γ := hq.liftPath η.toContinuousMap ⟨w₂, hw₂.1⟩ η.source
    have h0 : (Γ 0 : W) = w₂ := congrArg Subtype.val (hq.liftPath_zero ..)
    have hmem : (Γ 1 : W) ∈ c := ⟨(Γ 1).2, ((hp.pieceAt_eq_iff w₀ hw₂.1 (Γ 1).2).2
      ⟨((⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)).map continuous_subtype_val).cast h0.symm rfl,
        fun t => (Γ t).2⟩).symm.trans hw₂.2⟩
    refine mem_iUnion.2 ⟨⟨_, hmem⟩, _, mem_interior_iff_mem_nhds.2 (hN _), ?_⟩
    exact (congrFun (hq.liftPath_lifts ..) 1).trans η.target
  obtain ⟨t, ht⟩ := isClosed_connectedComponent.isCompact.elim_finite_subcover
    (fun z => f '' interior (N z)) (fun z => hf.isOpenMap _ isOpen_interior) hsurj
  set K₀ := ⋃ z ∈ t, Subtype.val '' N z
  have hK₀ : IsCompact K₀ :=
    t.finite_toSet.isCompact_biUnion fun z _ => (hNc z).image continuous_subtype_val
  have hK₀c : K₀ ⊆ c := iUnion₂_subset fun z _ => Subtype.coe_image_subset _ _
  -- finitely many cosets
  set S₂ := stabilizer (FundamentalGroup M (p w₀)) e₂
  set S := stabilizer (FundamentalGroup M (p w₀)) e₁ ⊓ S₂
  have : (S.subgroupOf S₂).FiniteIndex := ⟨hfin⟩
  choose lift hlift using fun x : S₂ ⧸ S.subgroupOf S₂ => QuotientGroup.mk_surjective x
  choose dk hdk using hp.deckLoop_surjective w₀
  let ε : S₂ ⧸ S.subgroupOf S₂ → deckTransformations p := fun x =>
    dk (lift x : FundamentalGroup M _)⁻¹
  have hε : ∀ x, hp.deckLoop w₀ (ε x) • e₂ = e₂ := fun x => by
    rw [hdk]; exact (lift x)⁻¹.2
  refine ⟨⋃ x, (ε x • ·) '' K₀, iUnion_subset fun x => ?_,
    isCompact_iUnion fun x => hK₀.image (ε x).1.continuous, fun w hw => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hp.smul_mem_pieceSet_iff w₀ (hε x)).2 (hK₀c hz)
  -- a point of the compact piece over the same point, moved by a homeomorphism over the base
  obtain ⟨Γ, hΓ⟩ := (hp.pieceAt_eq_iff w₀ hw₂.1 hw.1).1 (hw₂.2.trans hw.2.symm)
  have hcomp : (⟨p w, hw.1⟩ : C.surface) ∈ connectedComponent (⟨p w₂, hw₂.1⟩ : C.surface) := by
    rw [← pathComponent_eq_connectedComponent]
    exact ⟨⟨⟨fun s => ⟨p (Γ s), hΓ s⟩, (hp.isCoveringMap.continuous.comp
      Γ.continuous).subtype_mk _⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩⟩
  obtain ⟨z, hzt, z', hz', he⟩ := mem_iUnion₂.1 (ht hcomp)
  have he' : p (z' : W) = p w := congrArg Subtype.val he
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap he'
  have hgfix : hp.deckLoop w₀ δ • e₂ = e₂ := by
    have := hp.pieceAt_deck w₀ δ w hw.1 (by rw [hδ]; exact z'.2.1)
    rw [hw.2] at this
    rw [← this]
    exact (by simp [hδ, z'.2.2] : hp.pieceAt w₀ C.surface (δ • w) _ = e₂)
  -- the coset of the inverse of its loop
  let g : S₂ := ⟨hp.deckLoop w₀ δ, hgfix⟩
  set x : S₂ ⧸ S.subgroupOf S₂ := QuotientGroup.mk g
  have hx : (lift x)⁻¹ * g ∈ S.subgroupOf S₂ :=
    QuotientGroup.eq.1 (hlift x)
  refine ⟨ε x * δ, ?_, mem_iUnion.2 ⟨x, z', mem_biUnion hzt ⟨z', interior_subset hz', rfl⟩,
    by rw [mul_smul, hδ]⟩⟩
  rw [hp.mem_deckStabilizer_iff w₀, hp.deckLoop_mul_smul w₀, hp.deckLoop_mul_smul w₀, hdk,
    ← mul_smul, ← mul_smul]
  exact ⟨hx.1, hx.2⟩

end TwoSidedCut

namespace TwoSidedCut

/-- In a 3-manifold without boundary and with trivial second homotopy group cut by a π₁-injective
surface with infinite stabilisers at a vertex, two edges at the vertex with commensurable
stabilisers are all the edges there. -/
theorem eq_or_eq_of_relIndex_ne_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] (hM : manifoldInterior 3 M = univ)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) (C : TwoSidedCut M)
    (hS : manifoldInterior 2 C.surface = univ) (hinj : IsPi1Injective C.surface) {x₀ : M}
    {r : Piece x₀ C.surfaceᶜ} {e₁ e₂ : Piece x₀ C.surface} (h₁ : C.minus e₁ = r ∨ C.plus e₁ = r)
    (h₂ : C.minus e₂ = r ∨ C.plus e₂ = r) (hne : e₁ ≠ e₂)
    (hinf : ∀ e, C.minus e = r ∨ C.plus e = r →
      Infinite (stabilizer (FundamentalGroup M x₀) e))
    (hfin : (stabilizer (FundamentalGroup M x₀) e₁ ⊓ stabilizer _ e₂).relIndex
      (stabilizer (FundamentalGroup M x₀) e₂) ≠ 0)
    (e : Piece x₀ C.surface) (he : C.minus e = r ∨ C.plus e = r) : e = e₁ ∨ e = e₂ := by
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, p, hp⟩ := hMm.exists_isUniversalCover
  obtain ⟨w₀, rfl⟩ := hp.surjective x₀
  have := hp.simplyConnectedSpace
  have : LocallyPathConnectedSpace W :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have : T2Space W := t2Space_of_isCoveringMap hp.isCoveringMap
  have : SecondCountableTopology W := secondCountableTopology_of_isCoveringMap hp.isCoveringMap
  have : LocallyCompactSpace W := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    (n := 3) (eq_univ_of_forall fun w => by
      obtain ⟨φ, hw, -⟩ := hp.isCoveringMap.isLocalHomeomorph w
      exact (OpenPartialHomeomorph.mem_manifoldInterior_iff φ hw).2
        (hM ▸ mem_univ _))).locallyCompactSpace
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    let ⟨V, hV, hxV, h⟩ := hp.exists_isOpen_paths_homotopic x
    ⟨V, hV.mem_nhds hxV, fun a l hl => h a a l _ (fun t => hl (mem_range_self t))
      fun _ => l.source ▸ hl (mem_range_self 0)⟩
  -- the closed region is simply connected with trivial second homotopy group
  set R := C.region hp w₀ r
  obtain ⟨ρ, hρ⟩ := C.exists_retraction_region hp w₀ hloc r fun e he =>
    have := hinf e he
    C.tietzeExtension_pieceSet hp w₀ hS hinj e
  let ι : C(R, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hRs : SimplyConnectedSpace R := simplyConnectedSpace_of_retraction ι ρ fun z => hρ z z.2
  have hRπ : ∀ z : R, Subsingleton (π_ 2 R z) := fun z => by
    have := hπ₂ (p z)
    have : Subsingleton (π_ 2 W (ι z)) :=
      hp.isCoveringMap.subsingleton_homotopyGroup_total one_le_two (z : W)
    exact subsingleton_homotopyGroup_of_retraction ι ρ (fun z => hρ z z.2) z
  obtain ⟨hRm, hRb⟩ := C.isTopologicalManifoldWithBoundary_region hM hS hp w₀ hloc r
  -- its quotient by the common stabiliser
  set H := hp.deckStabilizer w₀ e₁ e₂
  have hr : ∀ δ ∈ H, hp.deckLoop w₀ δ • r = r := fun δ hδ => by
    rcases h₁ with h | h
    · rw [← h, ← C.minus_smul, hδ.1]
    · rw [← h, ← C.plus_smul, hδ.1]
  obtain ⟨π, hq, hπ, hY, hπq⟩ :=
    (isQuotientCoveringMap_deckTransformations hp.isCoveringMap
      hp.surjective).exists_subgroupCover H
  set q := Quotient.mk (orbitRel H W)
  have hqe : ∀ {a b : W}, q a = q b → ∃ δ ∈ H, δ • b = a := fun h => by
    obtain ⟨δ, hδ⟩ := hq.apply_eq_iff_mem_orbit.1 h
    exact ⟨δ.1, δ.2, hδ⟩
  have hsat : q ⁻¹' (q '' R) = R := Subset.antisymm (fun w ⟨z, hz, h⟩ => by
    obtain ⟨δ, hδ, rfl⟩ := hqe h.symm
    exact (C.smul_mem_region_iff hp w₀ (hr δ hδ)).2 hz) (subset_preimage_image q R)
  set X := q '' R
  let qX : R → X := fun z => ⟨q z, mem_image_of_mem q z.2⟩
  have hqX : IsUniversalCover qX := by
    have hc := (hq.isCoveringMap.restrictPreimage X).comp_homeomorph (Homeomorph.setCongr hsat).symm
    refine ⟨hc, ?_, hRs⟩
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hopen : IsOpenMap qX := hqX.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hbd : manifoldBoundary 3 X = {x : X | π x ∈ C.surface} := by
    ext x
    obtain ⟨z, rfl⟩ := hqX.surjective x
    obtain ⟨φ, hz, hφ⟩ := hqX.isCoveringMap.isLocalHomeomorph z
    rw [hφ, ← OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hz, hRb, ← hφ]
    change p z ∈ C.surface ↔ π (q z) ∈ C.surface
    rw [hπq]
  have hXm : IsTopologicalManifoldWithBoundary 3 X := by
    have := hY
    have := hRm.secondCountable
    refine ⟨inferInstance, (hopen.isQuotientMap hqX.isCoveringMap.continuous
      hqX.surjective).secondCountableTopology hopen, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := hqX.surjective x
    obtain ⟨φ, hz, hφ⟩ := hqX.isCoveringMap.isLocalHomeomorph z
    obtain ⟨c, hc⟩ := hRm.exists_chart z
    refine ⟨φ.symm.trans c, ?_⟩
    rw [hφ]
    exact ⟨φ.map_source hz, show φ.symm (φ z) ∈ c.source from (φ.left_inv hz).symm ▸ hc⟩
  have hXc : ConnectedSpace X := by
    have : PathConnectedSpace X := hqX.surjective.pathConnectedSpace hqX.isCoveringMap.continuous
    infer_instance
  have hXπ : ∀ x : X, Subsingleton (π_ 2 X x) := fun x => by
    obtain ⟨z, rfl⟩ := hqX.surjective x
    have := hRπ z
    exact hqX.isCoveringMap.subsingleton_homotopyGroup le_rfl z
  -- the images of the pieces of the surface at the vertex
  have hcR : ∀ e, C.minus e = r ∨ C.plus e = r → hp.pieceSet w₀ e ⊆ R :=
    fun e he z ⟨hz, hze⟩ => .inr ⟨hz, hze.symm ▸ he⟩
  let img : Piece (p w₀) C.surface → Set X := fun e => qX '' (Subtype.val ⁻¹' hp.pieceSet w₀ e)
  have hfix : ∀ δ ∈ H, ∀ i, i = e₁ ∨ i = e₂ → hp.deckLoop w₀ δ • i = i := by
    rintro δ hδ i (rfl | rfl)
    exacts [hδ.1, hδ.2]
  have himg : ∀ i, i = e₁ ∨ i = e₂ → ∀ z : R, qX z ∈ img i → (z : W) ∈ hp.pieceSet w₀ i := by
    rintro i hi z ⟨z', hz', h⟩
    obtain ⟨δ, hδ, hδz⟩ := hqe (congrArg Subtype.val h).symm
    rw [← hδz]
    exact (hp.smul_mem_pieceSet_iff w₀ (hfix δ hδ i hi)).2 hz'
  have hdisj : ∀ {i j : Piece (p w₀) C.surface} {w : W},
      w ∈ hp.pieceSet w₀ i → w ∈ hp.pieceSet w₀ j → i = j :=
    fun ⟨_, hi⟩ ⟨_, hj⟩ => hi.symm.trans hj
  obtain ⟨w₂, hw₂⟩ := (hp.isPathConnected_pieceSet w₀ e₂).nonempty
  set y : X := qX ⟨w₂, hcR e₂ h₂ hw₂⟩
  have hy : y ∈ manifoldBoundary 3 X := by
    rw [hbd]; change π (q w₂) ∈ C.surface; rw [hπq]; exact hw₂.1
  have himgb : ∀ i, img i ⊆ manifoldBoundary 3 X := by
    rintro i _ ⟨z, hz, rfl⟩
    rw [hbd]; change π (q z) ∈ C.surface; rw [hπq]; exact hz.1
  have hconn : ∀ i, (C.minus i = r ∨ C.plus i = r) → IsPathConnected (img i) := fun i hi =>
    (IsInducing.subtypeVal.isPathConnected_iff.2 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (hcR i hi)]
      exact hp.isPathConnected_pieceSet w₀ i)).image hqX.isCoveringMap.continuous
  -- the second image is a component of the boundary
  have hcomp : connectedComponentIn (manifoldBoundary 3 X) y = img e₂ := by
    refine Subset.antisymm ?_ ((hconn e₂ h₂).isConnected.isPreconnected.subset_connectedComponentIn
      ⟨_, hw₂, rfl⟩ (himgb e₂))
    -- slabs give open sets that separate it
    let O : Piece (p w₀) C.surface → Set X := fun i => qX '' (Subtype.val ⁻¹' C.slab hp w₀ i)
    have hO : ∀ i, IsOpen (O i) := fun i =>
      hopen _ ((C.isOpen_slab hp w₀ i).preimage continuous_subtype_val)
    have hOb : ∀ i, O i ∩ manifoldBoundary 3 X ⊆ img i := by
      rintro i _ ⟨⟨z, ⟨hz, hzi⟩, rfl⟩, hb⟩
      rw [hbd] at hb
      have hzS : p (z : W) ∈ C.surface := hπq z ▸ hb
      exact ⟨z, ⟨hzS, (C.edgeOver_of_mem hp w₀ hzS).symm.trans hzi⟩, rfl⟩
    have hcl : ∀ x ∈ manifoldBoundary 3 X, ∃ i, x ∈ O i ∧ (x ∈ img e₂ ↔ O i ∩
        manifoldBoundary 3 X ⊆ img e₂) := by
      intro x hx
      obtain ⟨z, rfl⟩ := hqX.surjective x
      rw [hbd] at hx
      have hzS : p (z : W) ∈ C.surface := hπq z ▸ hx
      set i := hp.pieceAt w₀ C.surface z hzS
      have hzi : qX z ∈ O i :=
        ⟨z, ⟨C.surface_subset_range hzS, C.edgeOver_of_mem hp w₀ hzS⟩, rfl⟩
      refine ⟨i, hzi, fun h => ?_, fun h => h ⟨hzi, hbd ▸ hx⟩⟩
      rw [show i = e₂ from hdisj ⟨hzS, rfl⟩ (himg e₂ (.inr rfl) z h)]
      exact hOb e₂
    choose i hi hiff using hcl
    let B := manifoldBoundary 3 X
    let U := ⋃ (x) (hx : x ∈ B) (_ : x ∈ img e₂), O (i x hx)
    let V := ⋃ (x) (hx : x ∈ B) (_ : x ∉ img e₂), O (i x hx)
    intro x hx
    have hxB := connectedComponentIn_subset _ _ hx
    by_contra hxn
    have hU : ∀ x ∈ B, x ∈ U → x ∈ img e₂ := fun x hx hxU => by
      simp only [U, mem_iUnion] at hxU
      obtain ⟨x', hx', h', hxO⟩ := hxU
      exact (hiff x' hx').1 h' ⟨hxO, hx⟩
    have hV : ∀ x ∈ B, x ∈ V → x ∉ img e₂ := fun x hx hxV hxe => by
      simp only [V, mem_iUnion] at hxV
      obtain ⟨x', hx', h', hxO⟩ := hxV
      obtain ⟨z, hz, rfl⟩ := hxe
      obtain ⟨z', hz', hzz⟩ := hOb _ ⟨hxO, hx⟩
      have : i x' hx' = e₂ := hdisj hz' (himg e₂ (.inr rfl) z' (hzz ▸ ⟨z, hz, rfl⟩))
      exact h' ((hiff x' hx').2 (this ▸ hOb e₂))
    obtain ⟨x', hx', hU', hV'⟩ := isPreconnected_connectedComponentIn U V
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => hO _)
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => hO _)
      (fun x hx => by
        have hxB := connectedComponentIn_subset _ _ hx
        by_cases h : x ∈ img e₂
        · exact .inl (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hxB, mem_iUnion.2 ⟨h, hi x hxB⟩⟩⟩)
        · exact .inr (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hxB, mem_iUnion.2 ⟨h, hi x hxB⟩⟩⟩))
      ⟨y, mem_connectedComponentIn hy, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hy, mem_iUnion.2
        ⟨⟨_, hw₂, rfl⟩, hi y hy⟩⟩⟩⟩
      ⟨x, hx, mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hxB, mem_iUnion.2 ⟨hxn, hi x hxB⟩⟩⟩⟩
    exact hV x' (connectedComponentIn_subset _ _ hx') hV'
      (hU x' (connectedComponentIn_subset _ _ hx') hU')
  have hcompact : IsCompact (connectedComponentIn (manifoldBoundary 3 X) y) := by
    obtain ⟨K, hKc, hK, hcov⟩ :=
      C.exists_isCompact_pieceSet_subset_iUnion hp w₀ e₁ e₂ hfin
    have hKR : IsCompact (Subtype.val ⁻¹' K : Set R) := by
      refine IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 (hKc.trans (hcR e₂ h₂))]
    have hset : img e₂ = qX '' (Subtype.val ⁻¹' K) := by
      refine Subset.antisymm ?_ (image_mono (preimage_mono hKc))
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨δ, hδ, hδK⟩ := hcov z hz
      refine ⟨⟨δ • (z : W), (C.smul_mem_region_iff hp w₀ (hr δ hδ)).2 z.2⟩, hδK, Subtype.ext ?_⟩
      exact hq.apply_eq_iff_mem_orbit.2 ⟨⟨δ, hδ⟩, rfl⟩
    rw [hcomp, hset]
    exact hKR.image hqX.isCoveringMap.continuous
  -- the first carries the group
  obtain ⟨w₁, hw₁⟩ := (hp.isPathConnected_pieceSet w₀ e₁).nonempty
  let a : img e₁ := ⟨qX ⟨w₁, hcR e₁ h₁ hw₁⟩, _, hw₁, rfl⟩
  have hpre : qX ⁻¹' img e₁ = Subtype.val ⁻¹' hp.pieceSet w₀ e₁ :=
    Subset.antisymm (fun z hz => himg e₁ (.inl rfl) z hz) (subset_preimage_image _ _)
  have : SimplyConnectedSpace (qX ⁻¹' img e₁) := by
    have := C.simplyConnectedSpace_pieceSet hp w₀ hinj e₁
    rw [hpre]
    exact (IsEmbedding.subtypeVal.homeomorphImage _ |>.trans (Homeomorph.setCongr (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (hcR e₁ h₁)]))).toHomotopyEquiv
        |>.simplyConnectedSpace
  obtain ⟨-, hall⟩ := compactSpace_and_manifoldBoundary_eq_union hXm hXπ (himgb e₁)
    (hqX.bijective_map_of_simplyConnectedSpace_preimage a) hy hcompact
    fun h1 => hne (hdisj (himg e₁ (.inl rfl) ⟨w₂, hcR e₂ h₂ hw₂⟩ h1) hw₂)
  obtain ⟨w, hw⟩ := (hp.isPathConnected_pieceSet w₀ e).nonempty
  have hx : qX ⟨w, hcR e he hw⟩ ∈ manifoldBoundary 3 X := himgb e ⟨_, hw, rfl⟩
  rw [hall, hcomp] at hx
  exact hx.imp (fun h => hdisj hw (himg e₁ (.inl rfl) _ h))
    fun h => hdisj hw (himg e₂ (.inr rfl) _ h)

end TwoSidedCut

end Canon

end

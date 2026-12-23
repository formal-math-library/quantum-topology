import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideSpheres
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DualData
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.EdgeBands
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SideSigns
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SideSurfaces
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.StepSides
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup

/-!
# Rigidity passes back along a cut

A connected proper compact side in an oriented manifold cut along a π₁-injective two-sided
surface each component of which meets the edge is peripherally rigid when the cut side is.
A second side with the same peripheral path structure gets a surface dual to the first; the
surfaces are matched, the map of the edges is normalised on the bands round the trace, and the
homeomorphism of the cores given by rigidity is extended over the slabs; it induces the given
correspondence of classes, as each normalisation conjugates both by the same tracks.

## Main results

* `Canon.Chartwise.isPeripherallyRigid_of_cutCore`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ x₁ : M} {V : Type*} {W S : Set M}

/-- A labelling read from another base point, along a class to it. -/
private def Labelling.alongClass {act : FundamentalGroup M x₀ → V → V} (L : Labelling act W)
    (κ : Quotient x₀ x₁) :
    Labelling (fun (g : FundamentalGroup M x₁) v =>
      act (FundamentalGroup.fromPath (κ.trans ((g⁻¹).toPath.trans κ.symm)))⁻¹ v) W where
  toFun y hy q := L.toFun y hy (κ.trans q)
  map_loop y hy g q := by
    have h : κ.trans (g.toPath.trans q) =
        (FundamentalGroup.fromPath (κ.trans (g.toPath.trans κ.symm))).toPath.trans (κ.trans q) := by
      show _ = (κ.trans (g.toPath.trans κ.symm)).trans (κ.trans q)
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc κ.symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    rw [h, L.map_loop, inv_inv]
  map_path y z hy hz q η hη := by
    rw [← Path.Homotopic.Quotient.trans_assoc, L.map_path y z hy hz _ η hη]

/-- Conjugation by constant classes with other names of their ends. -/
private theorem refl_cast_conj {x y x' y' : M} (hx : x' = x) (hy : y' = y) (γ : Quotient x' y') :
    ((Quotient.refl x).cast rfl hx).symm.trans
      ((γ.cast hx.symm hy.symm).trans ((Quotient.refl y).cast rfl hy)) = γ := by
  subst hx hy
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

/-- Sides are kept on reading labels from another base point. -/
private theorem Labelling.HasSides.alongClass {actV : FundamentalGroup M x₀ → V → V}
    {actE : FundamentalGroup M x₀ → V × V → V × V} {Lc : Labelling actV Sᶜ}
    {Ls : Labelling actE S} (h : Lc.HasSides Ls) (κ : Quotient x₀ x₁) :
    (Lc.alongClass κ).HasSides (Ls.alongClass κ) := by
  intro x hx
  obtain ⟨O, h1, h2, h3, h4, h5, A, B, hAB, ⟨hA, hA', hxA, hlA⟩, ⟨hB, hB', hxB, hlB⟩⟩ := h x hx
  refine ⟨O, h1, h2, h3, h4, h5, A, B, hAB, ⟨hA, hA', hxA, fun y hy hy' η hη q => ?_⟩,
    ⟨hB, hB', hxB, fun y hy hy' η hη q => ?_⟩⟩
  · show Lc.toFun y hy' (κ.trans (q.trans (.mk η))) = (Ls.toFun x hx (κ.trans q)).1
    rw [← Path.Homotopic.Quotient.trans_assoc]
    exact hlA y hy hy' η hη _
  · show Lc.toFun y hy' (κ.trans (q.trans (.mk η))) = (Ls.toFun x hx (κ.trans q)).2
    rw [← Path.Homotopic.Quotient.trans_assoc]
    exact hlB y hy hy' η hη _

namespace Chartwise

open PolygonScheme

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] [ConnectedSpace N] {k k' : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]

/-- Rigidity passes back from the core of a π₁-injective two-sided surface, each component of
which meets the edge, to a connected side. -/
theorem isPeripherallyRigid_of_cutCore (oM : ManifoldOrientation (𝓡 3) M)
    (oN : ManifoldOrientation (𝓡 3) N)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x})
    (hk : IsCompactSide k) (hkne : {x | 0 ≤ k x} ≠ univ) (hkc : IsConnected {x | 0 ≤ k x})
    {S' : Set {x // 0 ≤ k x}} (hS' : IsSmoothTwoSidedSurface S') (hinj' : IsPi1Injective S')
    (hmeet' : ∀ x ∈ S', (connectedComponentIn S' x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty)
    (D' : CutFrame S') (hk' : IsCompactSide k') (e : Nonempty (D'.cutCore ≃ₜ {x // 0 ≤ k' x}))
    (hr : IsPeripherallyRigid M k') :
    IsPeripherallyRigid M k := by
  classical
  obtain ⟨e⟩ := e
  refine .of_smoothEdgeMap oM oN hk fun h hh hb hne b hbs _ Θ => ?_
  obtain ⟨cs, hM, hvalh, hbdh, hinvh⟩ := hh.exists_sideManifold
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have : LocallyPathConnectedSpace {x // 0 ≤ h x} :=
    locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : LocallyPathConnectedSpace {x // 0 ≤ k x} :=
    locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) {x // 0 ≤ h x}
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) {x // 0 ≤ k x}
  have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hkc
  have : PathConnectedSpace {x // 0 ≤ k x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y, hy⟩ := hkc.nonempty
  obtain ⟨z, -, hz⟩ := hk.exists_zero_mem_component hkne hy
  have hconn : IsConnected {x | 0 ≤ h x} :=
    ⟨⟨_, (b.symm ⟨z, hz⟩).2.ge⟩, hh.isPreconnected_of_boundaryPathIso hne Θ⟩
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace {x // 0 ≤ h x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the edges as boundaries of the manifolds
  let ι : C(manifoldBoundary 3 {x // 0 ≤ h x}, {x // 0 ≤ h x}) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let ι' : C(manifoldBoundary 3 {x // 0 ≤ k x}, {x // 0 ≤ k x}) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let r : (manifoldBoundary 3 {x // 0 ≤ h x}) ≃ₜ {x // h x = 0} :=
    { toFun := fun a => ⟨a.1.1, hbdh.le a.2⟩
      invFun := fun x => ⟨edgeIncl h x, hbdh.ge x.2⟩
      left_inv := fun a => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (edgeIncl h).continuous.subtype_mk _ }
  let r' : {x // k x = 0} ≃ₜ (manifoldBoundary 3 {x // 0 ≤ k x}) :=
    { toFun := fun x => ⟨edgeIncl k x, hbd.ge x.2⟩
      invFun := fun a => ⟨a.1.1, hbd.le a.2⟩
      left_inv := fun x => rfl
      right_inv := fun a => rfl
      continuous_toFun := (edgeIncl k).continuous.subtype_mk _
      continuous_invFun := by fun_prop }
  let c : manifoldBoundary 3 {x // 0 ≤ h x} ≃ₜ manifoldBoundary 3 {x // 0 ≤ k x} :=
    (r.trans b).trans r'
  let Θc : BoundaryPathIso ι ι' (c : C(_, _)) :=
    (Θ.precompHomeomorph (i'' := ι) (Homeomorph.refl _)
      (r : C(manifoldBoundary 3 {x // 0 ≤ h x}, {x // h x = 0}))
      fun _ => rfl).compHomeomorph (i'' := ι') (Homeomorph.refl _)
        (r' : C({x // k x = 0}, manifoldBoundary 3 {x // 0 ≤ k x})) fun _ => rfl
  -- the map near the boundary
  obtain ⟨O, B, -, hzO, hBs, hBz, hBb⟩ := hbs
  let R : N → {x // 0 ≤ k x} := fun x =>
    if hx : 0 ≤ k x then ⟨x, hx⟩ else ⟨y, hy⟩
  have hR : ∀ x : {x // 0 ≤ k x}, R x = x := fun x => dif_pos x.2
  have hbM : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x : {x // 0 ≤ h x} => R (B x))
      (Subtype.val ⁻¹' O) :=
    (hinv R hR).comp (hBs.comp hvalh.contMDiffOn fun x hx => hx) fun x hx =>
      (hBz hx : k (B x) = 0).ge
  have hbMc : ∀ a : manifoldBoundary 3 {x // 0 ≤ h x}, R (B a.1.1) = c a := fun a => by
    rw [show B a.1.1 = (b (r a) : N) from hBb (r a)]
    exact hR ⟨_, (b (r a)).2.ge⟩
  -- the dual surface
  obtain ⟨a₀, hfar⟩ := D'.exists_notMem_slab (i' := ι') Subtype.range_coe c
    (r.symm (b.symm ⟨z, hz⟩))
  obtain ⟨G, b₂, Θ₂, S, Lc, Ls, hG, hΘ₂, hS, hinj, hmeet, htrace, hsides, hadj, hLs, hLc⟩ :=
    D'.exists_dualData hS'.1.isCompact hinj' (hS'.isFreeGroup_fundamentalGroup hmeet')
      (fun T hT x _ hx => hb.boundsBall hh.isOpen_pos hvalh hbdh hinvh hT hx)
      (i := ι) IsEmbedding.subtypeVal Subtype.range_coe (i' := ι') IsEmbedding.subtypeVal
      Subtype.range_coe c (fun x hx => hzO (hbdh.le hx)) hbM hbMc Θc a₀ hfar
  let C := D'.twoSidedCut hS'.1.isCompact
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := {x // 0 ≤ k x})
  have hsc := exists_isOpen_isSimplyConnected_of_model (𝓡∂ 3) (M := {x // 0 ≤ k x})
  let Ls' := C.endsLabelling (ι' (b₂ a₀))
  let Lc' := Piece.labelling (ι' (b₂ a₀)) C.surfaceᶜ
  have hadj' : ∀ x hx q, (C.graph (ι' (b₂ a₀))).Adj (Ls'.toFun x hx q).1 (Ls'.toFun x hx q).2 :=
    fun x hx q => C.adj_ends hloc (Piece.of hx q)
  have hfibre' := C.exists_path_of_ends_eq (x₀ := ι' (b₂ a₀)) hloc
  -- the surfaces
  obtain ⟨g, hgb, hgA, hgΘ, hfibre⟩ := exists_surfaceHomeomorph_of_sides oM oN hh hk hvalh hinvh
    hval hinv hS hinj hmeet hS' hinj' hmeet' Θ₂ Ls Ls' htrace
    (fun a ha ha' p => congrArg (fun e => s(e.1, e.2)) (hLs a ha ha' p)) hfibre'
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  -- the bands round the trace
  obtain ⟨b₃, F, hF, hF0, hF1, hFt, ε, hε, hband⟩ :=
    D.exists_isotopy_band_eq D' hS.1 hS'.1 b₂ fun a => (htrace a).symm
  have hb₃t : ∀ a : manifoldBoundary 3 {x // 0 ≤ h x}, (a : {x // 0 ≤ h x}) ∈ S →
      b₃ a = b₂ a := fun a ha => by
    rw [← hFt 1 a ha, hF1]
  have hFoff : ∀ u (a : manifoldBoundary 3 {x // 0 ≤ h x}), (a : {x // 0 ≤ h x}) ∉ S →
      ((F (u, a)).2 : {x // 0 ≤ k x}) ∉ S' := fun u a ha h' => by
    have ht : ((b₂.symm (F (u, a)).2 : manifoldBoundary 3 {x // 0 ≤ h x}) : {x // 0 ≤ h x}) ∈ S :=
      (htrace _).2 (by rw [b₂.apply_symm_apply]; exact h')
    have h1 : F (u, b₂.symm (F (u, a)).2) = F (u, a) := Prod.ext
      ((hF (u, b₂.symm (F (u, a)).2)).trans (hF (u, a)).symm)
      (by rw [hFt u _ ht, b₂.apply_symm_apply])
    rw [show b₂.symm (F (u, a)).2 = a from congrArg Prod.snd (F.injective h1)] at ht
    exact ha ht
  let H : ContinuousMap.Homotopy (ι'.comp (b₂ : C(_, _))) (ι'.comp (b₃ : C(_, _))) :=
    { toFun := fun p => ι' (F p).2
      continuous_toFun := ι'.continuous.comp (continuous_snd.comp F.continuous)
      map_zero_left := fun a => by simp [hF0]
      map_one_left := fun a => by simp [hF1] }
  obtain ⟨Θ₃, hΘ₃⟩ := Θ₂.exists_along_homotopy H
  let κ : Quotient (ι' (b₂ a₀)) (ι' (b₃ a₀)) := .mk (H.evalAt a₀)
  have hfrom : ∀ a (p : Quotient (ι a₀) (ι a)), κ.trans (Θ₃.toEquiv a₀ a p) =
      (Θ₂.toEquiv a₀ a p).trans (.mk (H.evalAt a)) := fun a p => by
    rw [hΘ₃, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hstill : ∀ a : manifoldBoundary 3 {x // 0 ≤ h x}, (a : {x // 0 ≤ h x}) ∈ S →
      ∀ u, H.evalAt a u = ι' (b₂ a) :=
    fun a ha u => congrArg ι' (hFt u a ha)
  have hlabc : ∀ (a : manifoldBoundary 3 {x // 0 ≤ h x}) (ha : ι a ∈ Sᶜ) (ha' : ι' (b₃ a) ∈ S'ᶜ)
      (p : Quotient (ι a₀) (ι a)),
      Lc.toFun (ι a) ha p = (Lc'.alongClass κ).toFun (ι' (b₃ a)) ha' (Θ₃.toEquiv a₀ a p) := by
    intro a ha ha' p
    show _ = Lc'.toFun _ ha' (κ.trans (Θ₃.toEquiv a₀ a p))
    have ha₂ : ι' (b₂ a) ∈ C.surfaceᶜ := fun h' => ha ((htrace a).2 h')
    rw [hfrom, Lc'.map_path _ _ ha₂ ha' _ _ fun u => hFoff u a ha, hLc a ha ha₂ p]
    rfl
  have hlab : ∀ (a : manifoldBoundary 3 {x // 0 ≤ h x}) (ha : ι a ∈ S) (ha' : ι' (b₃ a) ∈ S')
      (p : Quotient (ι a₀) (ι a)),
      Ls.toFun (ι a) ha p = (Ls'.alongClass κ).toFun (ι' (b₃ a)) ha' (Θ₃.toEquiv a₀ a p) := by
    intro a ha ha' p
    show _ = Ls'.toFun _ ha' (κ.trans (Θ₃.toEquiv a₀ a p))
    have ha₂ : ι' (b₂ a) ∈ C.surface := (htrace a).1 ha
    rw [hfrom, Ls'.map_path _ _ ha₂ ha' _ _ fun u => by rw [hstill a ha u]; exact ha₂,
      hLs a ha ha₂ p]
    rfl
  -- the sides of the bands
  let u := D.surfaceBand hS.1
  let u' := D'.surfaceBand hS'.1
  have hgt : ∀ a : {a : manifoldBoundary 3 {x // 0 ≤ h x} // ι a ∈ S},
      g ⟨ι a, a.2⟩ = ⟨b₂ a.1, (htrace _).1 a.2⟩ := fun a =>
    Subtype.ext (hgb a.1 a.2)
  have hbandε : ∀ (q : S × Icc (-2 : ℝ) 2) (ha : u.band q ∈ manifoldBoundary 3 {x // 0 ≤ h x})
      (hq : (q.1 : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x}),
      (b₃ ⟨_, ha⟩ : {x // 0 ≤ k x}) =
        u'.band (g q.1, SurfaceBand.turn (ε ⟨⟨q.1, hq⟩, q.1.2⟩) q.2) := fun q ha hq => by
    rw [hband q ha hq, show g q.1 = _ from hgt ⟨⟨q.1, hq⟩, q.1.2⟩]
  obtain ⟨-, hSA⟩ := hS.exists_joinedIn_boundary hmeet
  obtain ⟨sgn, hsgn, hsgnε⟩ := u.exists_sideSigns u' hS.1.isCompact hS'.1.isCompact (i := ι)
    (i' := ι')
    IsEmbedding.subtypeVal Θ₃ Lc Ls (Lc'.alongClass κ) (Ls'.alongClass κ) hlabc
    (fun a ha ha' p => congrArg (fun e => s(e.1, e.2)) (hlab a ha ha' p))
    (fun x hx q y hy q' he => by
      obtain ⟨η, hη, hq⟩ := hfibre' x hx _ y hy _ he
      refine ⟨η, hη, ?_⟩
      have := congrArg (fun r => κ.symm.trans r) hq
      simpa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans] using this)
    ((C.hasSides hsc).alongClass κ) (fun x hx q => (hadj' x hx (κ.trans q)).ne) g ε
    (fun a t => by
      have ha : u.band (⟨ι a, a.2⟩, t) ∈ manifoldBoundary 3 {x // 0 ≤ h x} :=
        (u.band_mem_iff _).2 a.1.2
      exact ⟨⟨_, ha⟩, rfl, hbandε _ ha a.1.2⟩)
    fun x => by
      obtain ⟨w, hw, hj⟩ := hSA x x.2
      exact ⟨⟨⟨w, hw⟩, hj.target_mem⟩, hj.joined_subtype⟩
  obtain ⟨W, _, p, hp⟩ :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
      (M := {x // 0 ≤ h x})).exists_isUniversalCover
  obtain ⟨W', _, p', hp'⟩ :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
      (M := {x // 0 ≤ k x})).exists_isUniversalCover
  -- the homeomorphism
  obtain ⟨Φ, hΦ, hΦΘ⟩ := D.exists_homeomorph_of_labels hh hb hne hconn hkc hvalh hbdh hinvh hS
    hinj hmeet
    hk hbd hS' hinj' hmeet' D' hk' hr e b₃ g hsgn hgA
    (fun q ha => by
      have hq := (u.band_mem_iff q).1 ha
      rw [hbandε q ha hq, ← hsgnε ⟨⟨q.1, hq⟩, q.1.2⟩]
      rfl)
    Θ₃ (fun a a' η η' hη => by
      choose hηS hη' using hη
      have ha : ι a ∈ S := Set.mem_of_eq_of_mem η.source.symm (hηS 0)
      have ha' : ι a' ∈ S := Set.mem_of_eq_of_mem η.target.symm (hηS 1)
      have hμ : ∀ x : manifoldBoundary 3 {x // 0 ≤ h x}, ι x ∈ S → ∃ hx : ι' (b₃ x) = ι' (b₂ x),
          Path.Homotopic.Quotient.mk (H.evalAt x) =
            (Quotient.refl (ι' (b₂ x))).cast rfl hx := fun x hx => by
        refine ⟨congrArg ι' (hb₃t x hx), ?_⟩
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast]
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext (hstill x hx)))
      obtain ⟨h₁, hμa⟩ := hμ a ha
      obtain ⟨h₂, hμa'⟩ := hμ a' ha'
      rw [hΘ₃, hgΘ a a' η (η'.cast h₁.symm h₂.symm) (fun t => ⟨hηS t, hη' t⟩), hμa, hμa']
      exact refl_cast_conj h₁ h₂ (.mk η'))
    a₀ Lc (Lc'.alongClass κ) (fun a ha ha' γ => (hlabc a ha ha' γ).symm)
    (by
      let : MulAction (FundamentalGroup {x // 0 ≤ h x} (ι a₀)) (Piece (ι' (b₂ a₀)) C.surfaceᶜ) :=
        MulAction.compHom _ (Θ₂.groupEquiv a₀).toMonoidHom
      exact Labelling.exists_compl_class_iff hp (C.isTree_graph hloc) hS.1 hadj hsides hfibre)
    fun x y q γ => by
      show _ ↔ Lc'.toFun _ _ (κ.trans (q.trans γ)) = Lc'.toFun _ _ (κ.trans q)
      rw [← Path.Homotopic.Quotient.trans_assoc]
      exact Labelling.exists_compl_class_iff hp' (C.isTree_graph hloc) hS'.1 hadj' (C.hasSides hsc)
        hfibre' x y (κ.trans q) γ
  -- back to the given map of the edges
  let Γ : (manifoldBoundary 3 {x // 0 ≤ k x}) ≃ₜ {x // k x = 0} := (b₂.symm.trans (r.trans b))
  have hΓ : ∀ a : manifoldBoundary 3 {x // 0 ≤ k x}, G (edgeIncl k (Γ a)) = a := fun a =>
    (hG (b₂.symm a)).trans (congrArg ι' (b₂.apply_symm_apply a))
  let F' : I × {x // h x = 0} ≃ₜ I × {x // k x = 0} :=
    (((Homeomorph.refl I).prodCongr r.symm).trans F).trans ((Homeomorph.refl I).prodCongr Γ)
  have hF0' : ∀ x, F' (0, x) = (0, b x) := fun x => by simp [F', hF0, Γ]
  have hF1' : ∀ x, F' (1, x) = (1, ((r.symm.trans b₃).trans Γ) x) := fun x => by
    simp [F', hF1, Γ]
  have hΨ : ∀ x, (Φ.trans G.symm) (edgeIncl h x) = edgeIncl k (((r.symm.trans b₃).trans Γ) x) :=
    fun x => G.injective (by
      rw [Homeomorph.trans_apply, G.apply_symm_apply]
      exact (hΦ (r.symm x)).trans (hΓ _).symm)
  refine hh.exists_extension_of_isotopy oM F' (fun q => hF _) hF0' hF1' Θ hΨ fun x y γ => ?_
  -- after the slide both are the correspondence conjugated by the tracks of the band isotopy
  have hx' : ∀ z, G (edgeIncl k (b z)) = ι' (b₂ (r.symm z)) := fun z => hG (r.symm z)
  have hy' : ∀ z, G (edgeIncl k (((r.symm.trans b₃).trans Γ) z)) = ι' (b₃ (r.symm z)) := fun z =>
    hΓ _
  refine (quotientHomeomorphEquiv G (hy' x) (hy' y)).injective ?_
  rw [quotientHomeomorphEquiv_trans G (hy' x) (hx' x) (hy' y),
    quotientHomeomorphEquiv_trans G (hx' x) (hx' y) (hy' y),
    quotientHomeomorphEquiv_symm G (hx' x) (hy' x)]
  have htrack : ∀ z, quotientHomeomorphEquiv G (hx' z) (hy' z)
      (.mk ((edgeHomotopy F' hF0' hF1').evalAt z)) = .mk (H.evalAt (r.symm z)) := fun z =>
    quotientHomeomorphEquiv_mk G _ _ _ fun t => (hΓ _).symm
  have hΘc : quotientHomeomorphEquiv G (hx' x) (hx' y) (Θ.toEquiv x y γ) =
      Θ₂.toEquiv (r.symm x) (r.symm y) γ := by
    rw [hΘ₂ (r.symm x) (r.symm y) γ (hx' x) (hx' y)]
    refine congrArg (quotientHomeomorphEquiv G (hx' x) (hx' y)) ?_
    have hid : ∀ {X : Type} [TopologicalSpace X] {a c : X} (δ : Quotient a c),
        quotientHomeomorphEquiv (Homeomorph.refl X) (x' := a) (y' := c) rfl rfl δ = δ :=
      fun δ => by
        induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    exact ((hid _).trans (congrArg (Θ.toEquiv x y) (hid γ))).symm
  rw [htrack, htrack, hΘc]
  refine Eq.trans ?_ ((hΦΘ (r.symm x) (r.symm y) γ).symm.trans (hΘ₃ (r.symm x) (r.symm y) γ))
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => G.apply_symm_apply (Φ (p t))))

end Chartwise

end Canon

end

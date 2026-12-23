import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceCut

/-!
# Properties of sides along a hierarchy

A property of sides that passes along homeomorphisms and holds of a proper side when it holds of
the components is followed along a hierarchy as the property of all components. A disc cut changes
one component, so it is enough that the property passes back along disc cuts of connected sides
and along cuts of stages by bounded π₁-injective surfaces, and holds of balls.

## Main definitions

* `Canon.Chartwise.HasComponentsWith`

## Main results

* `Canon.Chartwise.IsCompactSide.ne_univ_of_zero`: a side with an edge is proper.
* `Canon.Chartwise.HasComponentsWith.of_handleCut`
* `Canon.Chartwise.property_of_steps`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {h k k₁ : N → ℝ} {R : (N → ℝ) → Prop}

/-- A compact side with an edge is proper. -/
theorem IsCompactSide.ne_univ_of_zero (hh : IsCompactSide h) {x : N} (hx : h x = 0) :
    {x | 0 ≤ h x} ≠ univ := fun he =>
  (show 0 < h x from hh.interior_eq.le (by rw [he, interior_univ]; trivial)).ne' hx

/-- The sides that the components of a side are have the property. -/
def HasComponentsWith (R : (N → ℝ) → Prop) (k : N → ℝ) : Prop :=
  ∀ x, 0 ≤ k x → ∀ k' : N → ℝ, IsCompactSide k' →
    {y | 0 ≤ k' y} = connectedComponentIn {y | 0 ≤ k y} x → R k'

variable (hR : ∀ h k : N → ℝ, IsCompactSide k → IsCompactSide h → R k →
  ({x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x}) → R h)

include hR in
/-- A connected side with the property has components with it. -/
theorem hasComponentsWith_of_isConnected (hr : R k) (hk : IsCompactSide k)
    (hc : IsConnected {y | 0 ≤ k y}) : HasComponentsWith R k :=
  fun _ hx k' hk' heq =>
  hR k' k hk hk' hr (Homeomorph.setCongr (heq.trans
    ((connectedComponentIn_subset _ _).antisymm
      (hc.isPreconnected.subset_connectedComponentIn hx subset_rfl))))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

include hR in
/-- A property of the components passes to a side from a side at a shrinking height. -/
theorem IsShrinkHeight.hasComponentsWith {ε : ℝ} (hs : IsShrinkHeight h ε)
    (hhε : IsCompactSide fun x => h x - ε) (hr : HasComponentsWith R fun x => h x - ε) :
    HasComponentsWith R h := by
  intro x hx k' hk' heq
  obtain ⟨e, -, -, he, -⟩ := hs
  have := hhε.locallyPathConnectedSpace
  have hx' : 0 ≤ h (e x) - ε := sub_nonneg.2 ((he x).2 hx)
  obtain ⟨k, hk, hk0, -, -⟩ := hhε.exists_component hx'
  have hset : e '' {y | 0 ≤ h y} = {y | 0 ≤ h y - ε} := by
    ext y
    rw [mem_ofPred_eq, sub_nonneg]
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (he z).2 hz,
      fun hy => ⟨e.symm y, (he _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩⟩
  refine hR k' k hk hk' (hr (e x) hx' k hk hk0) ((e.image {y | 0 ≤ k' y}).trans
    (Homeomorph.setCongr ?_))
  show e '' {y | 0 ≤ k' y} = {y | 0 ≤ k y}
  rw [heq, hk0, ← hset]
  exact e.image_connectedComponentIn hx

variable (hcomp : ∀ k : N → ℝ, IsCompactSide k → {x | 0 ≤ k x} ≠ univ → HasComponentsWith R k → R k)

include hR hcomp in
/-- When a property passes back along disc cuts of connected sides, that property of the components
passes back along all disc cuts. -/
theorem HasComponentsWith.of_handleCut
    (hstep : ∀ (k k₁ : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ),
      IsCompactSide k → IsConnected {x | 0 ≤ k x} → SpheresBoundBalls {x | 0 < k x} →
      IsMeridianChart k e → IsHandleCut k e τ k₁ → R k₁ → R k)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ} (hk : IsCompactSide k)
    (hb : SpheresBoundBalls {x | 0 < k x}) (he : IsMeridianChart k e)
    (hc : IsHandleCut k e τ k₁) (hr : HasComponentsWith R k₁) :
    HasComponentsWith R k := by
  have hne : {x | 0 ≤ k x} ≠ univ := hk.ne_univ_of_zero (x := e ((1 : ℂ), (0 : ℝ)))
    ((he.eq_zero_iff _ (he.disc_subset ⟨by simp, mem_singleton _⟩)).2 (by simp))
  intro x hx k' hk' heq
  set X := {y | 0 ≤ k y}
  set X₁ := {y | 0 ≤ k₁ y}
  set C := connectedComponentIn X x with hC
  have := hk.locallyPathConnectedSpace
  obtain ⟨kC, hkC, hkC0, hkCp, hkCe⟩ := hk.exists_component hx
  suffices hrC : R kC from hR k' kC hkC hk' hrC (Homeomorph.setCongr (heq.trans hkC0.symm))
  have hCX : C ⊆ X := connectedComponentIn_subset _ _
  have hX₁ : X₁ ⊆ X := fun y hy => hc.nonneg_of_nonneg he hy
  -- the points of the slab in the side are in one component
  have hband : ∀ p ∈ slab τ, e p ∈ X →
      e p ∈ connectedComponentIn X (e ((0 : ℂ), (0 : ℝ))) := fun p hp hpX => by
    have hps := hc.slab_subset hp
    have hsub : closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ e.source := fun q hq => hc.slab_subset
      ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.1).trans (by linarith [hc.pos])),
        hq.2⟩
    refine (((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image e
      (e.continuousOn.mono hsub)).subset_connectedComponentIn
        (mem_image_of_mem e ⟨mem_closedBall_self zero_le_one, by linarith [hc.pos], hc.pos.le⟩)
        ?_ ⟨p, ⟨mem_closedBall_zero_iff.2 ((he.nonneg_iff hps).1 hpX), hp.2⟩, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (he.nonneg_iff (hsub hq)).2 (mem_closedBall_zero_iff.1 hq.1)
  by_cases hmem : e ((0 : ℂ), (0 : ℝ)) ∈ C
  swap
  · -- the cut leaves this component alone
    have hCs : ∀ y ∈ C, y ∉ e '' slab τ := by
      rintro _ hy ⟨p, hp, rfl⟩
      refine hmem ?_
      rw [hC, connectedComponentIn_eq hy, ← connectedComponentIn_eq (hband p hp (hCX hy))]
      exact mem_connectedComponentIn ((he.nonneg_iff (he.disc_subset
        ⟨mem_closedBall_self zero_le_one, mem_singleton _⟩)).2 (by simp))
    have hC₁ : C ⊆ X₁ := fun y hy => by
      show 0 ≤ k₁ y
      rw [le_iff_lt_or_eq, hc.pos_iff y (hCs y hy), eq_comm, hc.eq_zero_iff y (hCs y hy),
        eq_comm, ← le_iff_lt_or_eq]
      exact hCX hy
    have hxC : x ∈ C := mem_connectedComponentIn hx
    refine hr x (hC₁ hxC) kC hkC (hkC0.trans ?_)
    exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hC₁).antisymm
      (connectedComponentIn_mono x hX₁)
  -- the chart for the component of the disc
  have hbandC : ∀ p ∈ slab τ, e p ∈ X → e p ∈ C := fun p hp hpX => by
    rw [hC, connectedComponentIn_eq hmem]
    exact hband p hp hpX
  obtain ⟨O, hO, hOC⟩ : ∃ O, IsOpen O ∧ O ∩ X = C := by
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
    refine ⟨O, hO, ?_⟩
    rw [hC, connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc, Subtype.image_preimage_coe,
      inter_comm]
  have hW : IsOpen (X \ O)ᶜ :=
    ((isClosed_le continuous_const hk.contMDiff.continuous).sdiff hO).isOpen_compl
  let e' := e.restrOpen _ (e.isOpen_inter_preimage hW)
  have hsrc : ∀ p ∈ e'.source, p ∈ e.source ∧ (e p ∈ X → e p ∈ C) := fun p hp =>
    ⟨hp.1, fun hpX => hOC.le ⟨not_not.1 fun hpO => hp.2.2 ⟨hpX, hpO⟩, hpX⟩⟩
  have hslab : slab τ ⊆ e'.source := fun p hp =>
    ⟨hc.slab_subset hp, hc.slab_subset hp, fun hpX => hpX.2 (hOC.ge (hbandC p hp hpX.1)).1⟩
  have hpos : ∀ y, 0 < kC y ↔ y ∈ C ∧ 0 < k y := fun y => Set.ext_iff.1 hkCp y
  have he' : IsMeridianChart kC e' :=
    { contMDiffOn := he.contMDiffOn.mono fun p hp => hp.1
      contMDiffOn_symm := he.contMDiffOn_symm.mono fun y hy => hy.1
      disc_subset := fun p hp => hslab ⟨closedBall_subset_closedBall (by linarith [hc.pos]) hp.1,
        by rw [show p.2 = 0 from hp.2]; exact ⟨by linarith [hc.pos], hc.pos.le⟩⟩
      pos_iff := fun p hp => by
        obtain ⟨h1, h2⟩ := hsrc p hp
        show 0 < kC (e p) ↔ _
        rw [hpos, ← he.pos_iff p h1]
        exact ⟨fun h => h.2, fun h => ⟨h2 (show 0 ≤ k (e p) from h.le), h⟩⟩
      eq_zero_iff := fun p hp => by
        obtain ⟨h1, h2⟩ := hsrc p hp
        show kC (e p) = 0 ↔ _
        rw [← he.eq_zero_iff p h1]
        exact ⟨fun h => (hkCe.le h).2, fun h => hkCe.ge ⟨h2 (show 0 ≤ k (e p) from h.ge), h⟩⟩ }
  obtain ⟨k'₁, hc'⟩ := he'.exists_isHandleCut hkC.contMDiff hkC.regular hc.pos hslab
  have hk'₁ := hc'.isCompactSide he' hkC
  have hset : {y | 0 ≤ k'₁ y} = X₁ ∩ C := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, X₁]
    by_cases hy : y ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hy
      have h1 : 0 ≤ k'₁ (e p) ↔ 0 ≤ k₁ (e p) := by
        show 0 ≤ k'₁ (e' p) ↔ _
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hc'.pos_iff_chart p (hslab hp),
          hc.pos_iff_chart p (hc.slab_subset hp), eq_comm (a := (0 : ℝ)),
          eq_comm (a := (0 : ℝ)), hc'.eq_zero_iff_chart p (hslab hp),
          hc.eq_zero_iff_chart p (hc.slab_subset hp)]
      rw [h1]
      exact ⟨fun h => ⟨h, hbandC p hp (hX₁ h)⟩, fun h => h.1⟩
    · have h1 : 0 ≤ kC y ↔ y ∈ C := Set.ext_iff.1 hkC0 y
      rw [le_iff_lt_or_eq, hc'.pos_iff y hy, eq_comm, hc'.eq_zero_iff y hy, eq_comm,
        ← le_iff_lt_or_eq, h1, le_iff_lt_or_eq (b := k₁ y), hc.pos_iff y hy, eq_comm (a := (0 : ℝ)),
        hc.eq_zero_iff y hy]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      exact (show 0 ≤ k y from hCX h).lt_or_eq.imp id Eq.symm
  refine hstep kC k'₁ e' τ hkC ?_ ?_ he' hc'
    (hcomp k'₁ hk'₁ (fun h₁ => hne
      (univ_subset_iff.1 (h₁.ge.trans (hset.le.trans (inter_subset_left.trans hX₁))))) ?_)
  · rw [hkC0]
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  · exact hkCp ▸ hb.component ⟨x, rfl⟩
  · intro y hy k'' hk'' heq''
    obtain ⟨hy₁, hyC⟩ := hset.le hy
    refine hr y hy₁ k'' hk'' ?_
    rw [heq'', hset]
    exact connectedComponentIn_inter_connectedComponentIn hX₁ hy₁ hyC

include hR hcomp in
/-- A property of sides holds of a proper side into which discs retreat from `O` when it passes
back along disc cuts of connected sides and along cuts of stages by bounded π₁-injective surfaces,
holds of balls, and chains of stages are finite. -/
theorem property_of_steps [ConnectedSpace N] (oN : ManifoldOrientation (𝓡 3) N)
    (hball : ∀ k x₀, IsCompactSide k → SpheresBoundBalls {x | 0 < k x} →
      IsConnected {x | 0 ≤ k x} → k x₀ = 0 →
      Nonempty (connectedComponentIn {y | k y = 0} x₀ ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → R k)
    (hdisc : ∀ (k k₁ : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ),
      IsCompactSide k → IsConnected {x | 0 ≤ k x} → SpheresBoundBalls {x | 0 < k x} →
      IsMeridianChart k e → IsHandleCut k e τ k₁ → R k₁ → R k)
    (hsurf : ∀ (k k' : N → ℝ)
      [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
      (S : Set {x // 0 ≤ k x}) (D : CutFrame S),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      IsStage O k → IsSmoothTwoSidedSurface S → IsPi1Injective S →
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty) →
      IsCompactSide k' → SpheresBoundBalls {x | 0 < k' x} →
      {x | 0 ≤ k' x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x} →
      R k' → R k)
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle), ¬ ∀ n, IsStageChain O s g n)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) :
    R h := by
  refine hcomp h hh hne ?_
  refine hierarchy_induction (P := HasComponentsWith R) (fun h hh hc x hx k' hk' heq => ?_)
    (fun _ _ hk hbk hck h0 hs =>
      hasComponentsWith_of_isConnected hR (hball _ _ hk hbk hck h0 hs) hk hck)
    ?_ ?_ hchain hh hb hsub hr hne
  · obtain ⟨k, hk, hk0, -, hrk⟩ := hc x hx
    have hxk : x ∈ {y | 0 ≤ k y} := hk0.ge (mem_connectedComponentIn hx)
    refine hrk x hxk k' hk' (heq.trans ?_)
    rw [← hk0]
    refine ((connectedComponentIn_subset _ _).antisymm
      (IsPreconnected.subset_connectedComponentIn ?_ hxk subset_rfl)).symm
    rw [hk0]
    exact isPreconnected_connectedComponentIn
  · intro h ε e τ h₁ _ _ _ hs hhε hbε he hc _ hk
    exact hs.hasComponentsWith hR hhε (hk.of_handleCut hR hcomp hdisc hhε hbε he hc)
  · intro k hk
    obtain ⟨g, hg, hno⟩ := hk.isCompactSide.exists_circleMap_no_lift_edge oN hk.isConnected
      hk.nonempty_edge hk.not_sphere
    obtain ⟨g', hg', hgg, cs, hM, hval, hbdry, hinv, S, D, h', hS, hinj, hbd, hh', hb', hsub',
        hlift, hset⟩ :=
      hk.isCompactSide.exists_surfaceCut hk.isConnected hk.spheresBoundBalls hg hno
    have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompactSide.isCompact
    have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hk.isConnected
    exact ⟨g', h', hg', fun ⟨θ, hθ, hθg⟩ => hno ⟨θ, hθ, fun x hx => (hθg x hx).trans (hgg hx)⟩,
      hh', hb', hsub', hlift,
      discsRetreat_of_isPi1Injective (G := {x | 1 / 2 ≤ D.cutFunction x}) hset
        (isPi1Injective_of_homotopic_refl fun y a γ =>
          D.homotopic_refl_of_component hS hinj (fun x hx => .inl (hbd x hx)) a γ),
      fun hr' => hasComponentsWith_of_isConnected hR (hsurf k h' S D hval hbdry hinv hk hS hinj hbd
        hh' hb' hset (hcomp h' hh' (fun hu => by
          obtain ⟨x, hx⟩ := hk.nonempty_edge
          exact (show 0 < k x from hsub' (hu ▸ mem_univ x)).ne' hx) hr')) hk.isCompactSide
          hk.isConnected⟩

end Canon.Chartwise

end

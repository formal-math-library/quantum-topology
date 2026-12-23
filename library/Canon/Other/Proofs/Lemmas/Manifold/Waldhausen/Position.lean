import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Components
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.FillingOfComponent
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Initial
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.NoDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PushPosition
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RemoveComponent

/-!
# The position of a surface and its image in a side

A homeomorphism of a side without second homotopy that fixes the path classes of the edge can be
moved relative to the edge to keep a π₁-injective surface whose components all meet the edge: the
image is put in crossing position, loses the circles that bound discs, then all circles off the
edge by pushes across pinched products, and at last each component is pushed onto its original.

Route: Waldhausen's proof, the extremal piece being found in the universal cover.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_isIsotopicToIdRel_image_eq`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)


/-- A piece of a surface is not contained in the boundary of the manifold. -/
theorem exists_mem_pathComponentIn_notMem_boundary {M : Type*} [TopologicalSpace M] {S : Set M}
    (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hmem : ∀ x : S, x ∈ manifoldBoundary 2 S ↔ x.val ∈ manifoldBoundary 3 M) {b : M} (hb : b ∈ S) :
    ∃ x ∈ pathComponentIn S b, x ∉ manifoldBoundary 3 M := by
  have := hSm.locallyPathConnectedSpace
  obtain ⟨y, hy, hy'⟩ := hSm.dense_manifoldInterior.inter_open_nonempty _
    (IsOpen.pathComponent (⟨b, hb⟩ : S)) ⟨_, mem_pathComponent_self _⟩
  exact ⟨y, (joinedIn_iff_joined hb y.2).2 hy, fun h => absurd hy' ((hmem y).2 h)⟩

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]

/-- A homeomorphism of a side without second homotopy that fixes the path classes of the edge can
be moved relative to the edge to keep a π₁-injective surface each component of which meets it. -/
theorem IsCompactSide.exists_isIsotopicToIdRel_image_eq (oN : ManifoldOrientation (𝓡 3) N)
    (hk : IsCompactSide h) (hkc : IsConnected {x | 0 ≤ h x})
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    (hb : SpheresBoundBalls {x | 0 < h x})
    (hπ₂ : ∀ x, Subsingleton (π_ 2 {x // 0 ≤ h x} x))
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    {f : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}}
    (hf : FixesPathClasses {x : {x // 0 ≤ h x} | h x = 0} (f : C(_, _))) :
    ∃ φ, IsIsotopicToIdRel {x : {x // 0 ≤ h x} | h x = 0} φ ∧ φ '' (f '' S) = S := by
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hk.isCompact
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hkc
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) {x // 0 ≤ h x}
  have hh := hk.contMDiff.continuous
  have hM : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x} :=
    ⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  have := hM.locallyPathConnectedSpace
  have hO : ∀ O : Set N, HasSpaceChartsOn O := fun O x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩
  -- first position, without circles that bound discs
  obtain ⟨ψ, hψ, hpos₀⟩ := hk.exists_crossing_image hval hbd hinv hS (f := f)
    fun x hx => hf.apply_eq hx
  rw [← image_comp ψ f] at hpos₀
  have hg₀ : FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (f.trans ψ : C(_, _)) :=
    hψ.fixesPathClasses.comp hf
  obtain ⟨φ₁, hφ₁, hpos₁, hinj₁⟩ := exists_isEdgePosition_isPi1Injective oN hh hbd hb hS hinj hmeet
    (g := f.trans ψ) (fun x hx => hg₀.apply_eq hx) hpos₀
  rw [← image_comp φ₁] at hpos₁ hinj₁
  have hg₁ : FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} ((f.trans ψ).trans φ₁ : C(_, _)) :=
    hφ₁.fixesPathClasses.comp hg₀
  -- no common points off the edge
  obtain ⟨φ₂, hφ₂, hpos₂, hdisj⟩ := exists_isEdgePosition_disjoint hh
    (g := (f.trans ψ).trans φ₁) (fun g hg hpos hgi hne => by
      obtain ⟨O, S', T', hOo, hsub, hS', hT', hY, hTY, hcirc, C, hC⟩ := hpos
      obtain ⟨C₁, -⟩ := C.exists_sideCrossing hh hC hsub hS' hT'
      rw [← hbd] at C₁ hne
      obtain ⟨b, hbS, hbE, hmove, z, hz, hz0⟩ := exists_component_of_position hM hS.isTwoSided
        hS.1.isCompact hS.isTopologicalManifoldWithBoundary hmeet
        (fun x hx => hg.apply_eq (hbd.le hx)) C₁ hne
      obtain ⟨C', hC', P, q, hq, hside, hedge, -, -, hpt⟩ := exists_filling_of_component oN hh hM
        hbd hπ₂ hb hS.isTwoSided hS.1.isCompact hS.isTopologicalManifoldWithBoundary hinj hmeet hg
        hsub hS' hT' hY hTY hcirc hC hgi hbS (hbd.le hbE) hmove
      exact hq.exists_isEdgePosition hh hOo hsub hS' hT' hY hTY (hO O) hC' hcirc hside hedge
        (hpt ⟨z, hz, fun h0 => hz0 (hbd.ge h0)⟩))
    hg₁ hpos₁ hinj₁
  rw [← image_comp φ₂] at hpos₂ hdisj
  have hg₂ : FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0}
      (((f.trans ψ).trans φ₁).trans φ₂ : C(_, _)) :=
    hφ₂.fixesPathClasses.comp hg₁
  -- the components one after another
  obtain ⟨φ₃, hφ₃, he⟩ := exists_image_eq_of_isEdgePosition
    (Good := fun S => IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    (g := ((f.trans ψ).trans φ₁).trans φ₂)
    (fun S h' => ⟨h'.1.1.isCompact, h'.1.locallyConnectedSpace, by
      rw [← hbd]; exact h'.2.2⟩)
    (fun S S₀ ⟨hS, hinj, hmeet⟩ hsub hc hc' => by
      have hcomp : ∀ y ∈ S \ S₀, connectedComponentIn S y ⊆ S \ S₀ := fun y hy => by
        refine ((isPreconnected_iff_subset_of_disjoint_closed.1
          isPreconnected_connectedComponentIn) _ _ hc hc' (fun z hz => ?_) ?_).resolve_left
          fun h' => hy.2 (h' (mem_connectedComponentIn hy.1))
        · exact (em (z ∈ S₀)).imp id fun h' => ⟨connectedComponentIn_subset _ _ hz, h'⟩
        · rw [disjoint_sdiff_right.inter_eq, inter_empty]
      refine ⟨hS.of_isClosed sdiff_subset hc' (by rwa [sdiff_sdiff_cancel_left hsub]),
        hinj.of_components_subset sdiff_subset hcomp, fun x hx => (hmeet x hx.1).mono ?_⟩
      exact inter_subset_inter_left _
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx.1) (hcomp x hx)))
    (fun S g D ⟨hS, hinj, hmeet⟩ ⟨s, hs⟩ hg hpos hSg hD hDS hDE => by
      obtain ⟨O, S', T', hOo, hsub, hS', hT', hY, hTY, hcirc, C, hC⟩ := hpos
      obtain ⟨b, hb₀, hbE⟩ := hmeet s hs
      have hbS := connectedComponentIn_subset _ _ hb₀
      obtain ⟨w, hw, hwE⟩ := exists_mem_pathComponentIn_notMem_boundary
        hS.isTopologicalManifoldWithBoundary hS.mem_boundary_iff hbS
      have hgb : g b = b := hg.apply_eq (hbd.le hbE)
      have hwS := pathComponentIn_subset hw
      have hmove : (pathComponentIn (g '' S) b \ S).Nonempty := by
        refine ⟨g w, ?_, fun hgw => hwE (hbd.ge ?_)⟩
        · obtain ⟨γ, hγ⟩ := hw
          exact ⟨(γ.map g.continuous).cast hgb.symm rfl, fun t => mem_image_of_mem g (hγ t)⟩
        · have h0 := hSg ⟨hgw, mem_image_of_mem g hwS⟩
          rwa [g.injective (hg.apply_eq h0 : g (g w) = g w)] at h0
      have hnull : IsPi1Injective ((S ∩ g '' S) \ {x | h x.1 = 0}) := fun y =>
        absurd (hSg y.2.1) y.2.2
      obtain ⟨C', hC', P, q, hq, hside, hedge, hQ, ⟨p, hp⟩, -⟩ := exists_filling_of_component oN hh
        hM hbd hπ₂ hb hS.isTwoSided hS.1.isCompact hS.isTopologicalManifoldWithBoundary hinj hmeet
        hg hsub hS' hT' hY hTY hcirc hC hnull hbS (hbd.le hbE) hmove
      have hrim : ∀ p ∈ P.rim, h p = 0 := fun p _ =>
        hSg (show (⟨p, hC.nonneg p⟩ : {x // 0 ≤ h x}) ∈ S ∩ g '' S from
          ⟨hS'.le p.2.1.1, hT'.le p.2.1.2⟩)
      obtain ⟨φ, hφ, S₀, hS₀, hz, h1, h2, h3, h4, h5⟩ := hq.exists_remove_component hh hOo hsub hS'
        hT' hY hTY (hO O) hC' hcirc hside hedge hrim hQ hS.1 rfl
        (z := ⟨p, hC.nonneg p⟩) ⟨p, hp, rfl⟩ (hg.apply_eq (hrim p hp)) hD hDS hDE
      exact ⟨φ, hφ, S₀, hS₀, ⟨_, hz⟩, h1, h2, h3, h4, h5⟩)
    ⟨hS, hinj, hmeet⟩ hg₂ hpos₂ (sdiff_eq_empty.1 hdisj)
  refine ⟨((ψ.trans φ₁).trans φ₂).trans φ₃, ((hψ.trans hφ₁).trans hφ₂).trans hφ₃, ?_⟩
  rw [← image_comp] at he ⊢
  exact he

end Chartwise

end Canon

end

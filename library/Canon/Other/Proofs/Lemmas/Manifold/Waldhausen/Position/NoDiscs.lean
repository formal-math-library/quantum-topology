import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CirclePush
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.CircleInjective
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushEdge

/-!
# Removing the circles of a position that bound discs

In a side whose open part has balls bounded by its spheres, the circles off the edge of a crossing
position of a π₁-injective surface and its image that bound singular discs in the surface are
removed by an isotopy relative to the edge, after which the circles left off the edge are
π₁-injective.

## Main results

* `Canon.exists_isEdgePosition_isPi1Injective`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {h : N → ℝ} [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] [CompactSpace {x // 0 ≤ h x}]

/-- After an isotopy relative to the edge a crossing position of a surface and its image has
π₁-injective circles off the edge. -/
theorem exists_isEdgePosition_isPi1Injective (o : ManifoldOrientation (𝓡 3) N) (hh : Continuous h)
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) {S : Set {x // 0 ≤ h x}}
    (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    {g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}} (hg : ∀ x, h x.1 = 0 → g x = x)
    (hpos : IsEdgePosition h S (g '' S)) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
      IsEdgePosition h S (φ '' (g '' S)) ∧
      IsPi1Injective ((S ∩ φ '' (g '' S)) \ {x | h x.1 = 0}) := by
  obtain ⟨O, S', T', hOo, hsub, hS', hT', hY, hTY, hcirc, C, hC⟩ := hpos
  set T := g '' S
  have hO₁ : IsOpen {x | 0 < h x} := isOpen_lt continuous_const hh
  have h₁O : {x | 0 < h x} ⊆ O := fun x hx => hsub (show 0 ≤ h x from le_of_lt hx)
  have hTY₁ : HasPlaneCharts ↥(T' ∩ {x | 0 < h x}) :=
    hTY.of_isOpenEmbedding (i := inclusion (inter_subset_inter_right T' h₁O)) <| by
      refine IsOpenEmbedding.inclusion _ ?_
      convert hO₁.preimage (continuous_subtype_val (p := (· ∈ T' ∩ O))) using 1
      exact Set.ext fun y => ⟨fun hy => hy.2, fun hy => ⟨y.2.1, hy⟩⟩
  have hTc : IsClosed T := g.isClosedMap S hS.1
  have himg : T' ∩ {x | 0 < h x} = Subtype.val '' (T \ {x | h x.1 = 0}) := by
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      exact ⟨⟨y, le_of_lt hy0⟩, ⟨hT'.le hy, ne_of_gt (show 0 < h y from hy0)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨hT'.ge hx, x.2.lt_of_ne (Ne.symm hx0)⟩
  have hclos : closure T' ∩ {x | 0 < h x} ⊆ T' := by
    refine fun y hy => ?_
    have h1 : y ∈ closure ({x | 0 < h x} ∩ T') := hO₁.inter_closure ⟨hy.2, hy.1⟩
    rw [inter_comm, himg] at h1
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono sdiff_subset)
      ((isClosed_le continuous_const hh).isClosedEmbedding_subtypeVal.isClosedMap T hTc) h1
    exact hT'.ge hx
  have := hS.locallyConnectedSpace
  have : LocallyConnectedSpace T := (g.image S).symm.isOpenEmbedding.locallyConnectedSpace
  have hTmeet : ∀ x ∈ T, (connectedComponentIn T x ∩ {x | h x.1 = 0}).Nonempty := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, hb', hb0⟩ := hmeet y hy
    have hb0' : h b.1 = 0 := hbd.le hb0
    refine ⟨b, ?_, hb0'⟩
    exact (isPreconnected_connectedComponentIn.image g g.continuous.continuousOn
      ).subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy, rfl⟩
      (image_mono (connectedComponentIn_subset S y)) ⟨b, hb', hg b hb0'⟩
  obtain ⟨K, ψ, -, hK, hψ, ⟨C₁, hC₁⟩, hcirc₁, hno⟩ := C.exists_push_circles o hOo hO₁ h₁O hb hY
    hTY₁ hclos hcirc (himg ▸ discsRetreat_surface_pos hbd
      (hS.isProperlyEmbeddedSurface.image g) (hinj.image g))
    fun y hy hc => by
      rw [himg] at hy hc
      exact absurd hc (not_isCompact_component_pos hh hTmeet hy)
  have hedge : {x | h x = 0} ⊆ Kᶜ := fun x hx hxK =>
    (show 0 < h x from hK hxK).ne' hx
  obtain ⟨φ, hφ, hφψ⟩ := IsIsotopicToIdRel.exists_subtype hψ hh hedge
  have hψO : ∀ x, ψ x ∈ O ↔ x ∈ O := fun x => by
    obtain ⟨H, -, -, h1, hA⟩ := hψ
    have hfix : ∀ y ∉ K, ψ y = y := fun y hy => congrArg Prod.snd ((h1 y).symm.trans (hA 1 y hy))
    by_cases hx : x ∈ K
    · refine iff_of_true (h₁O (hK (by_contra fun h' => h' ?_))) (h₁O (hK hx))
      exact (ψ.injective (hfix _ h')).symm ▸ hx
    · rw [hfix x hx]
  have hT₁ : Subtype.val ⁻¹' (ψ '' T') = φ '' T := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      have hy0 : 0 ≤ h y :=
        (IsIsotopicToIdRel.nonneg_iff hψ hh hedge y).1 (e.symm ▸ x.2)
      exact ⟨⟨y, hy0⟩, hT'.le hy, Subtype.ext ((hφψ _).trans e)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hT'.ge hy, (hφψ y).symm⟩
  have hTY' : HasPlaneCharts ↥(ψ '' T' ∩ O) := by
    have h1 := hasPlaneCharts_image_sdiff hTY isClosed_empty ψ hψO
    rwa [sdiff_empty] at h1
  refine ⟨φ, hφ.mono (fun x hx => hedge hx : {x : {x // 0 ≤ h x} | h x.1 = 0} ⊆ _),
    ⟨O, S', ψ '' T', hOo, hsub, hS', hT₁, hY, hTY', hcirc₁, C₁, hC₁.isEdgeAdapted hC⟩, ?_⟩
  exact isPi1Injective_meet_of_no_disc hbd hS hinj hmeet hsub hS' hT₁ hY
    (hC₁.isEdgeAdapted hC) hcirc₁ hno

end Canon

end

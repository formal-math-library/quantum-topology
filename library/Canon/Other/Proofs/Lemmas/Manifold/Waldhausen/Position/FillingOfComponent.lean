import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.FromCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceClosure
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RegionOfPosition
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RimRegion
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.OfPosition

/-!
# A filled pinch at a component of a crossing position

In a crossing position of a π₁-injective surface and its image, with π₁-injective circles off the
edge, a component of the image that leaves the surface has an extremal piece, which cuts off a
region of the side. The piece and the part of the surface in the region have the group of the
region, and spheres inside bound balls, so the region is a pinched product over that part.

## Main results

* `Canon.exists_filling_of_component`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A component of the image that leaves the surface pairs with the surface in a filled pinch in
the side, with a rim point off the edge when the component meets the surface off it. -/
theorem exists_filling_of_component (o : ManifoldOrientation (𝓡 3) N) (hh : Continuous h)
    [ConnectedSpace {x // 0 ≤ h x}] (hM : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x})
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    (hπ₂ : ∀ x, Subsingleton (π_ 2 {x // 0 ≤ h x} x))
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) {S : Set {x // 0 ≤ h x}}
    (hSts : IsTwoSided S) (hSc : IsCompact S) (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hSinj : IsPi1Injective S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    {g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}}
    (hg : FixesPathClasses {x : {x // 0 ≤ h x} | h x.1 = 0} (g : C(_, _)))
    {O S' T' : Set N} (hsub : {x | 0 ≤ h x} ⊆ O)
    (hS' : Subtype.val ⁻¹' S' = S) (hT' : Subtype.val ⁻¹' T' = g '' S)
    (hY : HasPlaneCharts ↥(S' ∩ O)) (hTY : HasPlaneCharts ↥(T' ∩ O))
    (hcirc : ∀ p ∈ S' ∩ T' ∩ O,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O)
    {C : Crossing S' T' O} (hC : C.IsEdgeAdapted h)
    (hinj : IsPi1Injective ((S ∩ g '' S) \ {x | h x.1 = 0}))
    {b : {x // 0 ≤ h x}} (hbS : b ∈ S) (hb0 : h b.1 = 0)
    (hmove : (pathComponentIn (g '' S) b \ S).Nonempty) :
    ∃ C' : Crossing S' T' O, C'.IsEdgeAdapted h ∧
      ∃ (P : C'.Pinch) (f : (S' ∩ O : Set N) × ℝ → N), P.IsFilling f ∧
        (∀ x ∈ f '' P.region, 0 ≤ h x) ∧
        (∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : N) = x) ∧
        IsPreconnected P.part ∧ P.rim.Nonempty ∧
        ((∃ z ∈ pathComponentIn (g '' S) b ∩ S, h z.1 ≠ 0) →
          ∃ x ∈ f '' P.region, x ∈ S' ∩ T' ∧ 0 < h x) := by
  have := hM.locallyPathConnectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : SideCrossing S (g '' S) (manifoldBoundary 3 {x // 0 ≤ h x}),
      C.IsSideTube C₁ := by
    rw [hbd]
    exact C.exists_sideCrossing hh hC hsub hS' hT'
  have hg' : FixesPathClasses (manifoldBoundary 3 {x // 0 ≤ h x}) (g : C(_, _)) := by rwa [hbd]
  obtain ⟨D', hD', y₀, hy₀, ⟨z₁, hz₁⟩, hoff, -, hP, W, D, a, rfl, ha, hW, hUo, hUc, hUne, hclU,
    -, hKW, hWE, hPside, hQside, hWside, hrim, hWpaths⟩ :=
    exists_region_of_component hM hπ₂ hSts hSc hSm hSinj hSb hg' C₁ hbS (hbd.ge hb0) hmove
  have hTm := hSm.of_homeomorph (g.image D.surface)
  have hTinj : IsPi1Injective (g '' D.surface) := hSinj.image g
  have hTE : g '' D.surface ∩ manifoldBoundary 3 {x // 0 ≤ h x} ⊆ D.surface := by
    rintro _ ⟨⟨s, hs, rfl⟩, hE⟩
    rwa [g.injective (hg'.apply_eq hE : g (g s) = g s)]
  have hjoin := exists_mem_boundary_joinedIn hSm hSb
  rw [← hbd] at hinj
  generalize g '' D.surface = T at *
  subst hD'
  have hKinj := C₁.isPi1Injective_closure_piece D.isCompact.isClosed hTm hTinj hinj hTE hP
  obtain ⟨hQ, hpaths⟩ := exists_path_homotopic_into_rimRegion hM hπ₂ rfl C₁ hSm hTm hjoin hy₀ hP
    hKinj hW ha hclU hKW hWE hPside hQside hWside hrim hWpaths hz₁
  obtain ⟨C', hC', R, hin, -, -, hRrim, hU, hedge, ⟨n, ⟨e⟩⟩, hball, hQi, hPi, hclass⟩ :=
    Crossing.exists_pieceRegion_of_piece hh hM hbd hsub hY hTY hC hcirc hS' hT' hC₁ hSm hTm
      hSinj hTinj hinj hy₀ hz₁ hW ha hUo ⟨hUne, hUc⟩ hclU hKW hWE hPside hQside hrim hQ hpaths
  obtain ⟨P, f, hf, hpart, hPrim, hfW⟩ := R.exists_isFilling
    (isOrientableManifold_of_manifoldOrientation o) hY hTY e
    (isOpen_lt continuous_const hh) (hb.isIrreducible o (isOpen_lt continuous_const hh)) hU hball
    hQi hPi hclass
  refine ⟨C', hC', P, f, hf, ?_, ?_, ?_, ?_, fun hcond => ?_⟩
  · rw [hfW, hin]
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  · rw [hfW, hPrim]
    exact hedge
  · exact hpart ▸ R.isConnected_leftPart.isPreconnected
  · exact hPrim ▸ R.rim_nonempty
  · obtain ⟨z, hz, hz0⟩ : ∃ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
        h z.1 ≠ 0 := by
      rw [hbd] at hoff
      exact hoff hcond
    obtain ⟨p, hp, e⟩ := hRrim.ge (mem_image_of_mem _ hz)
    rw [← show (p : N) = z from e] at hz0
    refine ⟨p, hfW.ge (R.leftPart_subset ?_), p.2.1, (hC.nonneg p).lt_of_ne (Ne.symm hz0)⟩
    exact (R.inter_parts.ge (mem_image_of_mem _ hp)).1

end Canon

end

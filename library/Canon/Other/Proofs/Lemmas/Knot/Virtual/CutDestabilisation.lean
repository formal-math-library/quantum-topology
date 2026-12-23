import Canon.Other.Proofs.Lemmas.Knot.GaussTransport
import Canon.Other.Proofs.Lemmas.Knot.Virtual.LinkImage
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap

/-!
# Destabilisation by cutting and capping

A link in a thickened surface whose projection misses a circle moves to the surface cut along the
circle and capped. If every region off the circle reaches the projection, the result is a pair
again and is a destabilisation of the first one, with the same Gauss diagrams.

## Main results

* `Canon.LinkInThickenedSurface.cutAndCap`: the pair on the capped surface.
* `Canon.LinkInThickenedSurface.exists_isDestabilisation_of_disjoint`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace SimpleClosedCurve.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} (c : γ.CutAndCap)

/-- Off the curve the differential of the map to the capped surface is injective. -/
theorem injective_mfderiv_toFun (x : S.carrier) (hx : x ∈ γ.rangeᶜ) :
    Injective (mfderiv (𝓡 2) (𝓡 2) c.toFun x) :=
  (c.preservesOrientationAt x hx).bijective.1

/-- The link on the capped surface of a link whose projection misses the curve. -/
def link (L : SurfaceLink S) (h : Disjoint γ.range L.shadowImage) : SurfaceLink c.surface :=
  L.mapOn γ.isCompact_range.isClosed.isOpen_compl h.subset_compl_left c.contMDiffOn_toFun
    c.leftInvOn.injOn c.injective_mfderiv_toFun

/-- The link on the capped surface has the Gauss diagrams of the link. -/
theorem isGaussDiagramOf_link {L : SurfaceLink S} (h : Disjoint γ.range L.shadowImage)
    {G : GaussDiagram} (hG : G.IsGaussDiagramOf L) : G.IsGaussDiagramOf (c.link L h) :=
  hG.map γ.isCompact_range.isClosed.isOpen_compl h.subset_compl_left c.contMDiffOn_toFun
    c.leftInvOn.injOn c.preservesOrientationAt (Equiv.refl _) (fun _ => CircleReparam.id)
    fun _ _ => rfl

/-- A region off the curve goes into one component of the capped surface. -/
theorem image_connectedComponentIn_subset {x : S.carrier} (hx : x ∉ γ.range) :
    c.toFun '' connectedComponentIn γ.rangeᶜ x ⊆ connectedComponent (c.toFun x) :=
  (isPreconnected_connectedComponentIn.image _ (c.contMDiffOn_toFun.continuousOn.mono
    (connectedComponentIn_subset _ _))).subset_connectedComponent
    (mem_image_of_mem _ (mem_connectedComponentIn hx))

/-- Every point of the capped surface is in the component of the image of a point off the
curve. -/
theorem exists_mem_connectedComponent (y : c.surface.carrier) :
    ∃ x ∉ γ.range, c.toFun x ∈ connectedComponent y := by
  have key : ∀ (d : EuclideanSpace ℝ (Fin 2) → c.surface.carrier), Continuous d →
      y ∈ Set.range d → ∀ v, d v ∈ connectedComponent y := fun d hd hy v =>
    (isPreconnected_range hd).subset_connectedComponent hy ⟨v, rfl⟩
  by_cases hy : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set _)
  · rcases hy with rfl | rfl
    · refine ⟨c.band (0, 1), c.isAnnularBand_band.image_prod_subset_compl c.band_core (S := Ioi 0)
        self_notMem_Ioi ⟨(0, 1), ⟨mem_univ _, mem_Ioi.2 zero_lt_one⟩, rfl⟩, ?_⟩
      rw [c.toFun_band_pos _ zero_lt_one]
      exact key _ c.isLocalDiffeomorph_disc₁.contMDiff.continuous ⟨0, rfl⟩ _
    · refine ⟨c.band (0, -1), c.isAnnularBand_band.image_prod_subset_compl c.band_core (S := Iio 0)
        self_notMem_Iio ⟨(0, -1), ⟨mem_univ _, mem_Iio.2 neg_one_lt_zero⟩, rfl⟩, ?_⟩
      rw [c.toFun_band_neg _ (by norm_num)]
      exact key _ c.isLocalDiffeomorph_disc₂.contMDiff.continuous ⟨0, rfl⟩ _
  · exact ⟨c.invFun y, c.mapsTo_invFun hy, by rw [c.rightInvOn hy]; exact mem_connectedComponent⟩

end SimpleClosedCurve.CutAndCap

namespace LinkInThickenedSurface

variable (L : LinkInThickenedSurface) {γ : SimpleClosedCurve (𝓡 2) L.surface.carrier}

/-- The pair on the capped surface, when every region off the curve reaches the projection. -/
def cutAndCap (c : γ.CutAndCap) (h : Disjoint γ.range L.link.shadowImage)
    (hmeet : ∀ x ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ x) :
    LinkInThickenedSurface where
  surface := c.surface
  link := c.link L.link h
  meets_component y := by
    obtain ⟨x, hx, hxy⟩ := c.exists_mem_connectedComponent y
    obtain ⟨i, t, hit⟩ := hmeet x hx
    refine ⟨i, t, ?_⟩
    rw [connectedComponent_eq hxy]
    exact c.image_connectedComponentIn_subset hx (mem_image_of_mem _ hit)

/-- Cutting and capping along a circle off the projection is a destabilisation. -/
theorem isDestabilisation_cutAndCap (c : γ.CutAndCap) (h : Disjoint γ.range L.link.shadowImage)
    (hmeet : ∀ x ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ x) :
    L.IsDestabilisation (L.cutAndCap c h hmeet) :=
  ⟨γ, c.disc₁ 0, c.disc₂ 0, c.toFun, c.invFun, h,
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩, c.contMDiffOn_toFun,
    c.contMDiffOn_invFun, c.mapsTo_toFun, c.mapsTo_invFun, c.leftInvOn, c.rightInvOn,
    c.preservesOrientationAt, ⟨Equiv.refl _, fun _ => CircleReparam.id, fun _ _ => rfl⟩⟩

/-- A pair destabilises along every circle off its projection whose regions all reach the
projection, and Gauss diagrams are kept. -/
theorem exists_isDestabilisation_of_disjoint (γ : SimpleClosedCurve (𝓡 2) L.surface.carrier)
    (h : Disjoint γ.range L.link.shadowImage)
    (hmeet : ∀ x ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ x) :
    ∃ L', L.IsDestabilisation L' ∧
      ∀ G : GaussDiagram, G.IsGaussDiagramOf L.link → G.IsGaussDiagramOf L'.link := by
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  exact ⟨L.cutAndCap c h hmeet, L.isDestabilisation_cutAndCap c h hmeet,
    fun _ hG => c.isGaussDiagramOf_link h hG⟩

end LinkInThickenedSurface

end Canon

end

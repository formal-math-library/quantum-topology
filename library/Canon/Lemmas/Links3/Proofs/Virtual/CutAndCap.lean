/-
Cutting and capping the surface of a link is an official destabilisation.
-/
import Canon.Bridge.Proofs.Virtual.StableMoves
import Canon.Lemmas.Links3.Proofs.Virtual.SurfaceLinks
import Canon.Lemmas.Manifold.PunctureDiffeomorph
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Chains
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CutDestabilisation

/-!
# Cutting and capping the surface of a link

`Canon.LinkInThickenedSurface.cutAndCap` cuts the surface of a link along a circle off the
projection and caps it by discs.  There the surface less the circle is the new surface less the
centres of the discs; officially it is the new surface less the closed discs.  The discs can be
blown up away from the link, so the official links differ by a vertical destabilisation.
Conversely every vertical destabilisation cuts and caps along its circle: closed discs are collapsed
to points, and a diffeomorphism of the surfaces less two points agrees near the link with one of the
surfaces.

## Main definitions

* `Published3.Links.CutAndCap.complMap`: the surface less the circle inside the capped surface.

## Main results

* `Published3.Links.CutAndCap.isVerticalDestabilisation_cutAndCap`: one direction.
* `Published3.Links.CutAndCap.isVerticalDestabilisation_official_iff`: the official vertical
  destabilisations are the results of cutting and capping, up to diffeomorphisms of product form.
-/

noncomputable section

open Set Function Metric Real Filter Topology
open scoped Manifold ContDiff

namespace Published3.Links.CutAndCap

open SurfaceLink (official isModelledBy_official)

/-- The surface less the circle as the capped surface less the centres of the discs. -/
def complMap {S : Canon.ClosedOrientedManifold 2} {γ : Canon.SimpleClosedCurve (𝓡 2) S.carrier}
    (c : γ.CutAndCap) : PartialDiffeomorph (𝓡 2) (𝓡 2) S.carrier c.surface.carrier ∞ where
  toFun := c.toFun
  invFun := c.invFun
  source := γ.rangeᶜ
  target := {c.disc₁ 0, c.disc₂ 0}ᶜ
  map_source' := c.mapsTo_toFun
  map_target' := c.mapsTo_invFun
  left_inv' := c.leftInvOn
  right_inv' := c.rightInvOn
  open_source := γ.isCompact_range.isClosed.isOpen_compl
  open_target := (Set.toFinite _).isClosed.isOpen_compl
  contMDiffOn_toFun := c.contMDiffOn_toFun
  contMDiffOn_invFun := c.contMDiffOn_invFun

variable (L : Canon.LinkInThickenedSurface)

/-- The projection of a link on the capped surface misses the centres of the discs. -/
theorem shadowImage_link_subset {γ : Canon.SimpleClosedCurve (𝓡 2) L.surface.carrier}
    (c : γ.CutAndCap) (h : Disjoint γ.range L.link.shadowImage) :
    (c.link L.link h).shadowImage ⊆ (complMap c).target :=
  iUnion_subset fun i => by
    rintro _ ⟨t, rfl⟩
    exact c.mapsTo_toFun fun hγ => disjoint_left.1 h hγ (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- **Cutting and capping.**  The official link on the surface that is cut along a circle off the
projection and capped is a vertical destabilisation of the official link on the given surface. -/
theorem isVerticalDestabilisation_cutAndCap
    {γ : Canon.SimpleClosedCurve (𝓡 2) L.surface.carrier} (c : γ.CutAndCap)
    (h : Disjoint γ.range L.link.shadowImage)
    (hmeet : ∀ x ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ x) :
    (official L.link L.meets_component).IsVerticalDestabilisation
      (official (L.cutAndCap c h hmeet).link (L.cutAndCap c h hmeet).meets_component) := by
  have hpq : c.disc₁ 0 ≠ c.disc₂ 0 :=
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
  let k := complMap c
  have hshadow (i t) : L.link.shadow i t ∈ γ.rangeᶜ := fun hγ =>
    disjoint_left.1 h hγ (mem_iUnion.2 ⟨i, t, rfl⟩)
  let K : Set c.surface.carrier := (c.link L.link h).shadowImage
  have hK : IsClosed K := (c.link L.link h).isCompact_shadowImage.isClosed
  have hKt : K ⊆ {c.disc₁ 0, c.disc₂ 0}ᶜ := shadowImage_link_subset L c h
  obtain ⟨d₁, d₂, ⟨hd₁, hi₁, hm₁⟩, ⟨hd₂, hi₂, hm₂⟩, hd₁0, hd₂0, hD, hK₁, hK₂⟩ :=
    Canon.exists_discs hpq hK (fun h => hKt h (.inl rfl)) (fun h => hKt h (.inr rfl))
  obtain ⟨w, hws, hwt, hwK, hwo⟩ :=
    Canon.exists_discsCollapse hd₁ hi₁ hm₁ hd₂ hi₂ hm₂ hD hK hK₁ hK₂
  rw [hd₁0, hd₂0] at hwt
  obtain ⟨c₀, hc₀⟩ := Canon.exists_knot_of_simpleClosedCurve
    (Diffeomorph.refl (𝓡 2) L.surface.carrier ∞) γ
  have hc₀' : c₀.carrier = γ.range := hc₀.trans (image_id _)
  have hs : (k.trans w.symm).source = γ.rangeᶜ := by
    show k.source ∩ k ⁻¹' w.target = _
    rw [hwt]
    exact inter_eq_left.2 fun x hx => c.mapsTo_toFun hx
  have ht : (k.trans w.symm).target = (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ := by
    show w.source ∩ w ⁻¹' k.target = _
    rw [hws]
    refine inter_eq_left.2 fun x hx => ?_
    show w x ∈ ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ
    rw [← hwt]
    exact w.map_source (hws.symm ▸ hx)
  refine ⟨c₀, k.trans w.symm, rfl, ⟨hs.trans (congrArg _ hc₀'.symm), ⟨_, _,
    ⟨d₁, hd₁, hi₁, hm₁, rfl⟩, ⟨d₂, hd₂, hi₂, hm₂, rfl⟩, hD, ht⟩, fun x hx => ?_⟩, fun i t => ?_,
    fun i t => ?_⟩
  · exact Manifold.Orientation.preservesAt_partialTrans k w.symm
      (fun y hy => Manifold.Orientation.preservesAt_ofOther_iff.2 (c.preservesOrientationAt y hy))
      (fun y hy => Manifold.Orientation.preservesAt_ofOther_iff.2
        (Canon.preservesOrientationAt_symm w hwo hy)) hx
  · exact fun hm => hshadow i ((2 * π)⁻¹ * t) ((Set.ext_iff.1 hc₀' _).1 hm)
  · have hx : c.toFun (L.link.shadow i ((2 * π)⁻¹ * t)) ∈ K := mem_iUnion.2 ⟨i, _, rfl⟩
    have hw : w.symm (c.toFun (L.link.shadow i ((2 * π)⁻¹ * t))) =
        c.toFun (L.link.shadow i ((2 * π)⁻¹ * t)) := by
      conv_lhs => rw [← hwK _ hx]
      refine w.left_inv ?_
      rw [hws]
      exact fun h => h.elim (disjoint_left.1 hK₁ hx) (disjoint_left.1 hK₂ hx)
    exact Prod.ext hw.symm rfl

/-- If the surface less a circle off the link is a new surface less two points, carrying the link to
one that every component of the new surface lies under, then every region off the circle reaches
the link. -/
theorem exists_mem_connectedComponentIn {L M : Canon.LinkInThickenedSurface}
    {k : PartialDiffeomorph (𝓡 2) (𝓡 2) L.surface.carrier M.surface.carrier ∞}
    (ht : k.targetᶜ.Finite) {hn : L.link.numComponents = M.link.numComponents}
    (hL : L.link.shadowImage ⊆ k.source)
    (hM : ∀ i t, M.link.curve (Fin.cast hn i) t = (k (L.link.curve i t).1, (L.link.curve i t).2))
    {x : L.surface.carrier} (hx : x ∈ k.source) :
    ∃ i t, L.link.shadow i t ∈ connectedComponentIn k.source x := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.surface.carrier
  obtain ⟨j, t, hj⟩ := M.meets_component (k x)
  obtain ⟨i, rfl⟩ := (finCongr hn).surjective j
  have hkL : M.link.shadow (Fin.cast hn i) t = k (L.link.shadow i t) := congrArg Prod.fst (hM i t)
  have hi : L.link.shadow i t ∈ k.source := hL (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hW : IsPreconnected (connectedComponent (k x) \ k.targetᶜ) :=
    Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) isOpen_connectedComponent
      isPreconnected_connectedComponent (fun _ _ => BoundarylessManifold.isInteriorPoint) ht
  refine ⟨i, t, (hW.image k.symm (k.contMDiffOn_invFun.continuousOn.mono fun y hy =>
    not_not.1 hy.2)).subset_connectedComponentIn ⟨k x, ⟨mem_connectedComponent, fun h =>
      h (k.map_source hx)⟩, k.left_inv hx⟩ ?_ ⟨k (L.link.shadow i t), ⟨hkL ▸ hj, fun h =>
        h (k.map_source hi)⟩, k.left_inv hi⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact k.map_target (not_not.1 hy.2)

/-- **Vertical destabilisations.**  The official vertical destabilisations of a link are the links
obtained by cutting the surface along a circle off the projection and capping it, up to
diffeomorphisms of product form. -/
theorem isVerticalDestabilisation_official_iff (Q : Virtual.SurfaceLink) :
    (official L.link L.meets_component).IsVerticalDestabilisation Q ↔
      ∃ (γ : Canon.SimpleClosedCurve (𝓡 2) L.surface.carrier) (c : γ.CutAndCap)
        (h : Disjoint γ.range L.link.shadowImage)
        (hmeet : ∀ x ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ x),
        (official (L.cutAndCap c h hmeet).link
          (L.cutAndCap c h hmeet).meets_component).IsProductIsomorphic Q := by
  constructor
  · intro hQ
    obtain ⟨M, hM⟩ := Q.exists_isModelledBy
    obtain ⟨γ, p, q, k, hn, h, -, hs, ht, ho, hlink⟩ :=
      hQ.exists_partialDiffeomorph (isModelledBy_official L.meets_component) hM
    obtain ⟨c⟩ := γ.nonempty_cutAndCap
    have hmeet : ∀ x ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ x :=
      fun x hx => by
        have := exists_mem_connectedComponentIn (by simp [ht]) (hs ▸ h.subset_compl_left) hlink
          (hs.symm ▸ hx : x ∈ k.source)
        rwa [hs] at this
    refine ⟨γ, c, h, hmeet, Virtual.SurfaceLink.IsModelledBy.isProductIsomorphic ?_ hM⟩
    -- the two surfaces less two points
    let g := (complMap c).symm.trans k
    have hgs : g.source = {c.disc₁ 0, c.disc₂ 0}ᶜ :=
      inter_eq_left.2 fun y hy => show c.invFun y ∈ k.source from hs ▸ c.mapsTo_invFun hy
    have hgt : g.target = {p, q}ᶜ := (inter_eq_left.2 fun y hy =>
      show k.symm y ∈ γ.rangeᶜ from hs ▸ k.map_target hy).trans ht
    obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_compl_finite g (by simp [hgs])
      (by simp [hgt]) (c.link L.link h).isCompact_shadowImage.isClosed
      (hgs ▸ shadowImage_link_subset L c h)
    have hg : ∀ i t, g (c.toFun (L.link.shadow i t)) = k (L.link.shadow i t) := fun i t =>
      congrArg k (c.leftInvOn (h.subset_compl_left (mem_iUnion.2 ⟨i, t, rfl⟩)))
    have hL : ∀ i t, c.toFun (L.link.shadow i t) ∈ (c.link L.link h).shadowImage := fun i t =>
      mem_iUnion.2 ⟨i, t, rfl⟩
    have hΦL : ∀ i t, ∀ᶠ y in 𝓝 (c.toFun (L.link.shadow i t)), Φ y = g y := fun i t =>
      hΦ.filter_mono (nhds_le_nhdsSet (hL i t))
    refine ⟨Φ, (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 fun y => ?_, hn, fun i t => ?_⟩
    · obtain ⟨i, t, hit⟩ := (L.cutAndCap c h hmeet).meets_component y
      have hgo : Canon.PreservesOrientationAt c.surface.orientation M.surface.orientation g
          (c.toFun (L.link.shadow i t)) :=
        Manifold.Orientation.preservesAt_ofOther_iff.1
          (Manifold.Orientation.preservesAt_partialTrans (complMap c).symm k
            (fun y hy => Manifold.Orientation.preservesAt_ofOther_iff.2
              (Canon.preservesOrientationAt_symm (complMap c) c.preservesOrientationAt hy))
            (fun x hx => Manifold.Orientation.preservesAt_ofOther_iff.2 (ho x (hs ▸ hx)))
            (hgs ▸ shadowImage_link_subset L c h (hL i t)))
      exact (hgo.congr (hΦL i t)).of_isPreconnected isPreconnected_connectedComponent
        (fun y _ => Φ.contMDiff.contMDiffAt.of_le (by simp))
        (fun y _ => Canon.bijective_differential (Φ.isLocalDiffeomorph y) (by simp)) hit
        mem_connectedComponent
    · have e := SurfaceLink.closedLink_apply (c.link L.link h).isFamily i t
      exact ⟨(congrArg Prod.fst (hlink i t)).trans ((hg i t).symm.trans
          ((hΦL i t).self_of_nhds.symm.trans (congrArg (fun p => Φ p.1) e).symm)),
        (congrArg (fun p => (p.2 : ℝ)) (hlink i t)).trans
          (congrArg (fun p : _ × unitInterval => (p.2 : ℝ)) e).symm⟩
  · rintro ⟨γ, c, h, hmeet, hQ⟩
    exact FurtherNotions.StableSurfaceLink.isVerticalDestabilisation_trans
      (isVerticalDestabilisation_cutAndCap L c h hmeet) hQ

end Published3.Links.CutAndCap

end

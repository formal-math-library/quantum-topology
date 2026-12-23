import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Lemmas.Links3.Proofs.Virtual.SurfaceLinks
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Published3.Virtual.CarterSurface
import Canon.Topology.Plane.JordanSchoenflies

/-!
# Links whose diagram fills the surface, and the link of the handle picture

`Canon.SurfaceLink.IsCellular` asks every region off the diagram to be the image of the plane under
an injective local diffeomorphism, and the official `Published3.SurfaceLink.IsCellular` asks it to
be homeomorphic to the plane.  The two agree: a region that is no smooth plane holds a circle all of
whose regions reach the diagram, and by the Schoenflies theorem a region that is a topological plane
holds no such circle.

The link `Canon.GaussDiagram.handleLink` with a given Gauss diagram lies over a surface with one
handle more than there are edges.  It has the Gauss diagram and is stably equivalent to the
canonical realization `Published3.SurfaceLink.IsCarterRealization`, but it is never this realization
itself, as the additional handle lies in a region off the diagram.

## Main definitions

* `Published3.Links.SurfaceLink.innerDomain`, `Published3.Links.SurfaceLink.rimCircle`: the large
  disc of the handle picture without its rim, and the circle at the rim.

## Main results

* `Published3.Links.SurfaceLink.isCellular_official_iff`: the two conditions agree.
* `Published3.Links.SurfaceLink.handleLink_summary`: the link of the handle picture.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Published3.Links.SurfaceLink

variable {S : Canon.ClosedOrientedManifold 2}

/-- **Circles in a plane.**  An embedded circle in an open subset of a space that is homeomorphic to
the plane cuts off a region of the space that lies in this subset. -/
theorem exists_region_subset {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (e : U ≃ₜ EuclideanSpace ℝ (Fin 2)) {f : Circle → X} (hf : Continuous f)
    (hi : Injective f) (hfU : ∀ z, f z ∈ U) :
    ∃ z ∉ range f, connectedComponentIn (range f)ᶜ z ⊆ U := by
  let c : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let g : Circle → ℂ := fun z => c.symm (e ⟨f z, hfU z⟩)
  have hg : Continuous g := c.symm.continuous.comp (e.continuous.comp (hf.subtype_mk hfU))
  have hgi : Injective g := fun a b h =>
    hi (congrArg Subtype.val (e.injective (c.symm.injective h)))
  obtain ⟨Φ, hΦ, -⟩ := Schoenflies.schoenflies_plane g hg hgi
  let ψ : ℂ → X := fun w => (e.symm (c (Φ w))).1
  have hψ : IsOpenEmbedding ψ := hU.isOpenEmbedding_subtypeVal.comp
    ((Φ.trans (c.trans e.symm)).isOpenEmbedding)
  have hψf : ∀ z : Circle, ψ z = f z := fun z => by
    show (e.symm (c (Φ z))).1 = f z
    rw [hΦ z, c.apply_symm_apply, e.symm_apply_apply]
  have hrange : range f = ψ '' Metric.sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 z.norm_coe, hψf z⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, by simpa [Submonoid.unitSphere] using hw⟩, (hψf _).symm⟩
  have h0 : ψ 0 ∉ range f := by
    rw [hrange]
    rintro ⟨w, hw, h⟩
    rw [hψ.injective h] at hw
    simp at hw
  refine ⟨ψ 0, h0, ?_⟩
  have hball : IsOpen (ψ '' Metric.ball 0 1) := hψ.isOpenMap _ Metric.isOpen_ball
  have hclosed : IsClosed (ψ '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  have hsub : connectedComponentIn (range f)ᶜ (ψ 0) ⊆ ψ '' Metric.ball 0 1 := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hball
      hclosed.isOpen_compl ?_ ?_ ⟨ψ 0, mem_connectedComponentIn h0, 0, by simp, rfl⟩
    · exact disjoint_compl_right_iff_subset.2 (image_mono Metric.ball_subset_closedBall)
    · intro x hx
      by_cases hxb : x ∈ ψ '' Metric.closedBall 0 1
      · obtain ⟨w, hw, rfl⟩ := hxb
        refine .inl ⟨w, ?_, rfl⟩
        rw [← Metric.sphere_union_ball] at hw
        exact hw.resolve_left fun h =>
          connectedComponentIn_subset _ _ hx (hrange ▸ ⟨w, h, rfl⟩)
      · exact .inr hxb
  refine hsub.trans ?_
  rintro _ ⟨w, -, rfl⟩
  exact (e.symm _).2

/-- The shadow of the official link is the projection of the given one. -/
theorem shadow_official (L : Canon.SurfaceLink S)
    (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) :
    Published3.SurfaceLink.shadow (official L h) = L.shadowImage := by
  have e : ∀ i t, (official L h).proj i (2 * Real.pi * t) = L.shadow i t := fun i t =>
    congrArg Prod.fst (closedLink_apply L.isFamily i t)
  ext x
  constructor
  · rintro ⟨i, t, rfl⟩
    refine mem_iUnion.2 ⟨i, (2 * Real.pi)⁻¹ * t, ?_⟩
    rw [← e, mul_inv_cancel_left₀ (by positivity)]
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, 2 * Real.pi * t, e i t⟩

/-- **Cellular diagrams.**  For a link that every component of the surface lies under, the regions
off the diagram are smooth planes exactly when they are homeomorphic to the plane. -/
theorem isCellular_official_iff (L : Canon.SurfaceLink S)
    (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) :
    Published3.SurfaceLink.IsCellular (official L h) ↔ L.IsCellular := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  unfold Published3.SurfaceLink.IsCellular
  rw [shadow_official]
  constructor
  · intro hc x hx
    have hmeet : ∀ y : S.carrier, (connectedComponent y ∩ L.shadowImage).Nonempty := fun y =>
      have ⟨i, t, hy⟩ := h y
      ⟨_, hy, mem_iUnion.2 ⟨i, t, rfl⟩⟩
    refine (Canon.plane_or_curve_of_region L.isCompact_shadowImage.isClosed hmeet
      hx).resolve_right ?_
    rintro ⟨γ, hγ, hreach⟩
    obtain ⟨f, hf, hi, hr⟩ := γ.exists_circleMap
    have hf1 : f 1 ∈ L.shadowImageᶜ := disjoint_left.1 hγ (hr ▸ mem_range_self 1)
    obtain ⟨e⟩ := hc (f 1) hf1
    obtain ⟨z, hz, hzU⟩ := exists_region_subset
      (L.isOpen_compl_shadowImage.connectedComponentIn (x := f 1)) e hf hi fun z =>
        (isPreconnected_range hf).subset_connectedComponentIn (mem_range_self 1)
          (hr ▸ disjoint_left.1 hγ) (mem_range_self z)
    rw [hr] at hz hzU
    obtain ⟨w, hw, hwZ⟩ := hreach z hz
    exact connectedComponentIn_subset _ _ (hzU hw) hwZ
  · intro hc x hx
    obtain ⟨φ, hi, hφ, hr⟩ := hc x hx
    exact ⟨((IsOpenEmbedding.of_continuous_injective_isOpenMap hφ.contMDiff.continuous hi
      hφ.isOpenMap).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-! ### The link of the handle picture -/

open Canon.GaussDiagram (toPlane)

variable (G : Canon.GaussDiagram)

/-- The large disc of the handle picture with its rim left out. -/
def innerDomain : Set ℂ := {z ∈ G.handleDomain | ‖z‖ < G.outerRadius}

/-- The ports lie in the inner half of the large disc. -/
theorem norm_port_add_seven_le (k : Fin G.numArrows × Fin 4) :
    ‖G.port k‖ + 7 ≤ G.outerRadius / 2 := by
  have h1 := G.norm_crossingPoint_le k.1
  have h2 := norm_add_le (G.crossingPoint k.1) (Canon.GaussDiagram.slotDir k.2)
  rw [Canon.GaussDiagram.norm_slotDir] at h2
  have h3 : (0 : ℝ) ≤ G.numEmptyCircles := Nat.cast_nonneg _
  unfold Canon.GaussDiagram.outerRadius Canon.GaussDiagram.port
  push_cast
  linarith

/-- A point outside the inner half of the large disc lies in the domain. -/
theorem mem_handleDomain {z : ℂ} (h1 : G.outerRadius / 2 < ‖z‖) (h2 : ‖z‖ < 2 * G.outerRadius) :
    z ∈ G.handleDomain := by
  have hR := G.sixteen_le_outerRadius
  refine ⟨h2, ?_, fun k => ?_⟩
  · have := norm_sub_le (z + 4) 4
    rw [add_sub_cancel_right, Complex.norm_ofNat] at this
    linarith
  · linarith [norm_port_add_seven_le G k, norm_le_norm_add_norm_sub' z (G.port k)]

/-- The domain of the handle picture is connected. -/
theorem isPreconnected_handleDomain : IsPreconnected G.handleDomain := by
  have h : IsPathConnected G.handleDomain :=
    ⟨_, (G.joinedIn_handleDomain G.ten_mul_I_mem).target_mem, fun {z} hz =>
      (G.joinedIn_handleDomain hz).symm⟩
  exact h.isConnected.isPreconnected

/-- The large disc without its rim is connected: the domain is pushed into it. -/
theorem isPreconnected_innerDomain : IsPreconnected (innerDomain G) := by
  have hR := G.sixteen_le_outerRadius
  set R := G.outerRadius with hRdef
  let m : ℂ → ℝ := fun z => max ‖z‖ (R / 2)
  have hm : ∀ z, 0 < m z := fun z => lt_max_of_lt_right (by linarith)
  let ρ : ℂ → ℂ := fun z => ((m z + R) / (3 * m z)) • z
  have hmc : Continuous m := continuous_norm.max continuous_const
  have hρ : Continuous ρ :=
    ((hmc.add continuous_const).div (continuous_const.mul hmc) fun z =>
      (mul_pos (by norm_num) (hm z)).ne').smul continuous_id
  have hin : ∀ z, ‖z‖ ≤ R / 2 → ρ z = z := fun z hz => by
    show ((m z + R) / (3 * m z)) • z = z
    rw [show m z = R / 2 from max_eq_right hz, show (R / 2 + R) / (3 * (R / 2)) = 1 by
      field_simp; ring, one_smul]
  have hout : ∀ z, R / 2 < ‖z‖ → ρ z = ((‖z‖ + R) / (3 * ‖z‖)) • z := fun z hz => by
    show ((m z + R) / (3 * m z)) • z = _
    rw [show m z = ‖z‖ from max_eq_left hz.le]
  have himage : ρ '' G.handleDomain = innerDomain G := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_or_gt ‖z‖ (R / 2) with h | h
      · rw [hin z h]
        exact ⟨hz, by linarith⟩
      · have hz0 : 0 < ‖z‖ := by linarith
        have hn : ‖ρ z‖ = (‖z‖ + R) / 3 := by
          rw [hout z h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp
        have h1 := hz.1
        exact ⟨mem_handleDomain G (by rw [hn]; linarith) (by rw [hn]; linarith),
          by rw [hn]; linarith⟩
    · rcases le_or_gt ‖w‖ (R / 2) with h | h
      · exact ⟨w, hw.1, hin w h⟩
      · have hw0 : 0 < ‖w‖ := by linarith
        have hwR : ‖w‖ < R := hw.2
        have hn : ‖((3 * ‖w‖ - R) / ‖w‖) • w‖ = 3 * ‖w‖ - R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hw0),
            div_mul_cancel₀ _ hw0.ne']
        refine ⟨((3 * ‖w‖ - R) / ‖w‖) • w, mem_handleDomain G (by rw [hn]; linarith)
          (by rw [hn]; linarith), ?_⟩
        rw [hout _ (by rw [hn]; linarith), hn, smul_smul]
        have h3 : 3 * ‖w‖ - R ≠ 0 := by linarith
        rw [show (3 * ‖w‖ - R + R) / (3 * (3 * ‖w‖ - R)) * ((3 * ‖w‖ - R) / ‖w‖) = 1 by
          field_simp; ring, one_smul]
  exact himage ▸ (isPreconnected_handleDomain G).image ρ hρ.continuousOn

/-- The circle at the rim of the large disc. -/
def rimCircle (u : Circle) : ℂ := (G.outerRadius : ℂ) * u

/-- The distance of the points of the circle at the rim from the origin. -/
theorem norm_rimCircle (u : Circle) : ‖rimCircle G u‖ = G.outerRadius := by
  rw [rimCircle, norm_mul, u.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos G.outerRadius_pos]

/-- The circle at the rim lies in the domain. -/
theorem rimCircle_mem (u : Circle) : rimCircle G u ∈ G.handleDomain :=
  mem_handleDomain G (by linarith [norm_rimCircle G u, G.outerRadius_pos])
    (by linarith [norm_rimCircle G u, G.outerRadius_pos])

/-- The points of the circle at the rim are not identified with other points. -/
theorem eq_of_handlePoint_rimCircle_eq {u : Circle} {z : ℂ} (hz : z ∈ G.handleDomain)
    (h : G.handlePoint (rimCircle G u) = G.handlePoint z) : rimCircle G u = z := by
  refine ((G.handlePoint_eq_iff (rimCircle_mem G u) hz).1 h).resolve_right fun h => ?_
  have hn := norm_rimCircle G u
  have hR := G.sixteen_le_outerRadius
  rcases h.1 with (h1 | h1) | h1
  · exact h1.1.ne' hn
  · linarith [(G.near_hole (z := rimCircle G u) (by linarith [h1.2])).1]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    linarith [(G.near_port (z := rimCircle G u) (h := k) (by linarith [hk.2])).1]

/-- The map from the domain to the surface is continuous. -/
theorem continuousOn_handlePoint : ContinuousOn G.handlePoint G.handleDomain := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (G.handleGluing.continuous_fold.comp ((toPlane.continuous.comp
    continuous_subtype_val).subtype_mk fun z => G.toPlane_mem z.2)).congr fun z => ?_
  exact (G.handlePoint_of_mem z.2).symm

/-- The surface without the circle at the rim is the image of the large disc without its rim. -/
theorem compl_range_rimCircle :
    (range fun u => G.handlePoint (rimCircle G u))ᶜ = G.handlePoint '' innerDomain G := by
  have hR := G.sixteen_le_outerRadius
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨⟨y, hy⟩, rfl⟩ := G.handleGluing.surjective_fold p
    obtain ⟨z, rfl⟩ := toPlane.surjective y
    have hz : z ∈ G.handleDomain := by
      have h : toPlane.symm (toPlane z) ∈ G.handleDomain := hy
      rwa [toPlane.symm_apply_apply] at h
    have he : G.handleGluing.fold ⟨toPlane z, hy⟩ = G.handlePoint z :=
      (G.handlePoint_of_mem hz).symm
    rw [he] at hp ⊢
    rcases lt_trichotomy ‖z‖ G.outerRadius with h | h | h
    · exact ⟨z, ⟨hz, h⟩, rfl⟩
    · refine absurd ⟨⟨z / G.outerRadius, ?_⟩, ?_⟩ hp
      · refine mem_sphere_zero_iff_norm.2 ?_
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.outerRadius_pos, h,
          div_self G.outerRadius_pos.ne']
      · refine congrArg G.handlePoint ?_
        exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 G.outerRadius_pos.ne')
    · have ho : z ∈ G.handleOverlap := .inl (.inl ⟨h, hz.1⟩)
      have hf : G.handleFlip z ∈ Canon.GaussDiagram.holeAnnulus := by
        rcases G.handleOverlap_cases ho with ⟨-, h1, -⟩ | ⟨h1, -, -⟩ | ⟨k, hk, -, -⟩
        · exact h1
        · linarith [(G.near_hole (z := z) (by linarith [h1.2])).1]
        · linarith [(G.near_port (z := z) (h := k) (by linarith [hk.2])).1]
      have hfD := G.handleOverlap_subset (.inl (.inr hf) : G.handleFlip z ∈ G.handleOverlap)
      exact ⟨G.handleFlip z,
        ⟨hfD, by linarith [(G.near_hole (z := G.handleFlip z) (by linarith [hf.2])).1]⟩,
        ((G.handlePoint_eq_iff hz hfD).2 (.inr ⟨ho, rfl⟩)).symm⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨u, hu⟩
    exact hz.2.ne (eq_of_handlePoint_rimCircle_eq G hz.1 hu ▸ norm_rimCircle G u)

/-- The projection of the link of the handle picture avoids the rim of the large disc. -/
theorem exists_shadow_eq (i : Fin G.handleLink.numComponents) (t : ℝ) :
    ∃ z ∈ innerDomain G, G.handleLink.shadow i t = G.handlePoint z := by
  show ∃ z ∈ innerDomain G,
    (G.componentCurve ((Finite.equivFin G.Circles).symm i) t).1 = G.handlePoint z
  rcases (Finite.equivFin G.Circles).symm i with q | j
  · set s := (G.circleLength (G.circleBase q) : ℝ) * t
    have h1 := Int.floor_le (s + 1 / 2)
    have h2 := Int.lt_floor_add_one (s + 1 / 2)
    have hs : |s - ⌊s + 1 / 2⌋| < 2 / 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨_, ⟨G.visitLine_mem hs, by linarith [(G.three_le_norm_visitLine
      (v := (G.next ^ ⌊s + 1 / 2⌋) (G.circleBase q)) hs).2.1]⟩, rfl⟩
  · exact ⟨_, ⟨(G.spareCircle_mem j t).1, by linarith [(G.spareCircle_spec j t).2.1]⟩, rfl⟩

/-- The link of the handle picture does not fill its surface: the circle at the rim of the large
disc avoids the diagram and does not separate the surface. -/
theorem not_isCellular_handleLink
    (h : ∀ x, ∃ i t, G.handleLink.shadow i t ∈ connectedComponent x) :
    ¬ Published3.SurfaceLink.IsCellular (official G.handleLink h) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2))
    G.handleGluing.surface.carrier
  unfold Published3.SurfaceLink.IsCellular
  rw [shadow_official]
  intro hc
  let f : Circle → G.handleGluing.surface.carrier := fun u => G.handlePoint (rimCircle G u)
  have hf : Continuous f := (continuousOn_handlePoint G).comp_continuous
    (continuous_const.mul continuous_subtype_val) (rimCircle_mem G)
  have hi : Injective f := fun u v huv => Circle.ext (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 G.outerRadius_pos.ne')
    (eq_of_handlePoint_rimCircle_eq G (rimCircle_mem G v) huv))
  have hcompl : (range f)ᶜ = G.handlePoint '' innerDomain G := compl_range_rimCircle G
  have hoff : ∀ i t, G.handleLink.shadow i t ∈ (range f)ᶜ := fun i t => by
    obtain ⟨z, hz, e⟩ := exists_shadow_eq G i t
    exact e ▸ hcompl ▸ mem_image_of_mem _ hz
  have hfZ : range f ⊆ G.handleLink.shadowImageᶜ := fun x hx hxZ => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxZ
    exact hoff i t hx
  obtain ⟨e⟩ := hc (f 1) (hfZ (mem_range_self 1))
  obtain ⟨z, hz, hzU⟩ := exists_region_subset
    (G.handleLink.isOpen_compl_shadowImage.connectedComponentIn (x := f 1)) e hf hi fun z =>
      (isPreconnected_range hf).subset_connectedComponentIn (mem_range_self 1) hfZ
        (mem_range_self z)
  have hpre : IsPreconnected (range f)ᶜ := hcompl ▸ (isPreconnected_innerDomain G).image _
    ((continuousOn_handlePoint G).mono fun z hz => hz.1)
  rw [hpre.connectedComponentIn hz] at hzU
  obtain ⟨i, t, -⟩ := h (f 1)
  exact connectedComponentIn_subset _ _ (hzU (hoff i t)) (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- **The link of the handle picture.**  For a Gauss diagram `G` with at least one circle, the link
`G.handleLink` has the Gauss diagram `G`.  It is not the canonical realization of any Gauss diagram,
since its diagram does not fill the surface, but it is stably equivalent to the canonical
realization of `G`. -/
theorem handleLink_summary [Nonempty G.Circles] :
    ∃ h : ∀ x, ∃ i t, G.handleLink.shadow i t ∈ connectedComponent x,
      (∃ G' : GaussDiagramB G.handleLink.numComponents,
        (official G.handleLink h).HasGaussDiagram G' ∧ G.IsIso G'.toSuccessor) ∧
      (∀ G', ¬ Published3.SurfaceLink.IsCarterRealization (official G.handleLink h) G') ∧
      ∃ P : Virtual.SurfaceLink, (official G.handleLink h).OrientedStablyEquivalent P ∧
        ∃ G' : GaussDiagramB P.n, Published3.SurfaceLink.IsCarterRealization P G' ∧
          G.IsIso G'.toSuccessor := by
  have := G.preconnectedSpace_handleSurface
  have h : ∀ x, ∃ i t, G.handleLink.shadow i t ∈ connectedComponent x := fun x =>
    ⟨Finite.equivFin G.Circles (Classical.arbitrary _), 0, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩
  refine ⟨h, (isGaussDiagramOf_iff _ h G).1 G.isGaussDiagramOf_handleLink, fun G' hG' =>
    not_isCellular_handleLink G h hG'.2, ?_⟩
  obtain ⟨L, hL, hc, hG⟩ := Canon.LinkInThickenedSurface.exists_isStablyEquivalent_isCellular
    ⟨G.handleGluing.surface, G.handleLink, h⟩ G.isGaussDiagramOf_handleLink
  obtain ⟨G', hG', hi⟩ := (isGaussDiagramOf_iff L.link L.meets_component G).1 hG
  exact ⟨official L.link L.meets_component,
    (Virtual.SurfaceLink.orientedStablyEquivalent_iff_isStablyEquivalent (isModelledBy_official h)
      (isModelledBy_official L.meets_component)).2 hL,
    G', ⟨hG', (isCellular_official_iff _ _).2 hc⟩, hi⟩

end Published3.Links.SurfaceLink

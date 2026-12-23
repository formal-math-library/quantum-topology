/-
The functions on a plumbed curve as the functions which agree across the node.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Collapsed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueBand
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SeriesMatched

/-!
# Functions on a plumbed curve

At a parameter `t` below the square of a radius of disjoint discs, the functions on a plumbed
curve are, read through the collapse outside the band and through its coordinate on the band, the
functions on the unglued curve which agree across `ξ η = t`, with the same expansions at the
points.

## Main results

* `FarTopology.ConformalBlocks.IsMatched.mem_expansions_of_isPlumbed`: a matched function is a
  function on the plumbed curve.
* `FarTopology.ConformalBlocks.exists_isMatched_of_isPlumbed`: and conversely.
-/

open BordismB BordismB.MarkedSurface CFT Metric Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {c : PointedCurve S m} {t r δ ρ : ℝ} {c' : PointedCurve S' m}

namespace PointedCurve

/-- Every index other than those of the glued points is below a point of the glued surface. -/
theorem exists_glueingPointIndex_eq (G : S.Glueing p q g S') {i : PointIndex S m}
    (hp : i ≠ Sum.inl p) (hq : i ≠ Sum.inl q) :
    ∃ j : PointIndex S' m, glueingPointIndex G j = i := by
  rcases i with x | k
  · obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn (a := (x : S.surface.carrier))
      fun h => h.elim (fun e => hp (congrArg Sum.inl (Subtype.ext e)))
        fun e => hq (congrArg Sum.inl (Subtype.ext e))
    exact ⟨Sum.inl ⟨y, (G.mem_points_iff y).2 ⟨hy, hyx ▸ x.2⟩⟩,
      congrArg Sum.inl (Subtype.ext hyx)⟩
  · exact ⟨Sum.inr k, rfl⟩

/-- The points of a plumbed curve lie off the seam over the points below them. -/
theorem IsPlumbed.point_spec (hpl : IsPlumbed G c t c') (i : PointIndex S' m) :
    c'.point i ∉ range G.seam ∧ G.collapse (c'.point i) = c.point (glueingPointIndex G i) ∧
      c'.coord i =ᶠ[𝓝 (c'.point i)] c.coord (glueingPointIndex G i) ∘ G.collapse := by
  obtain ⟨-, δ, ρ, w, -, -, -, -, -, -, -, -, hinl, hinr⟩ := hpl
  rcases i with y | k
  · rw [show c'.point (Sum.inl y) = (y : S'.surface.carrier) from c'.point_inl y]
    exact ⟨((G.mem_points_iff _).1 y.2).1,
      (show c.point (glueingPointIndex G (Sum.inl y)) = G.collapse y from c.point_inl _).symm,
      hinl y _ rfl⟩
  · exact hinr k

/-- A radius of disjoint discs is met by radii at which the data of the plumbed curve are given. -/
theorem IsPlumbed.exists_data_of_isDiscRadius (hpl : IsPlumbed G c t c')
    (hr : IsDiscRadius c.insertion r) :
    ∃ (δ ρ : ℝ) (w : S'.surface.carrier → ℂ), 2 * r ≤ δ ∧ r ≤ ρ ∧ ρ < δ ∧
      c.IsPlumbingRadius p q δ ∧
      (∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
          c.coordPreimage (Sum.inl q) (closedBall 0 ρ) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
          (M' := c.complexStructure.Curve) G.collapse y) ∧
      (let band := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
        c.coordPreimage (Sum.inl q) (ball 0 δ))
      BijOn w band {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} ∧ c'.complexStructure.IsHolomorphicOn w band) ∧
      (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) →
        w y = c.coord (Sum.inl p) (G.collapse y)) ∧
      ∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) →
        w y = t / c.coord (Sum.inl q) (G.collapse y) := by
  obtain ⟨-, δ₂, ρ₂, hrad, -, hρ₂, -, hdata⟩ := hpl.exists_data
  have h2r : c.IsPlumbingRadius p q (2 * r) := by
    have himage : ∀ i, c.coordPreimage i (closedBall 0 (2 * r)) ⊆
        (c.insertion.coord i).symm '' closedBall 0 (2 * r) := fun i y hy =>
      ⟨_, hy.2, (c.insertion.coord i).left_inv hy.1⟩
    have hpoint : ∀ i, c.point i ∈ (c.insertion.coord i).symm '' closedBall 0 (2 * r) := fun i =>
      himage i (c.point_mem_coordPreimage i (mem_closedBall_self (by linarith [hr.pos])))
    refine ⟨by linarith [hr.pos], hr.subset_target _, hr.subset_target _,
      (hr.disjoint _ _ fun e => G.isGlueingMap.1 (Sum.inl_injective e)).mono (himage _) (himage _),
      fun i hip hiq h => ?_⟩
    rcases h with h | h
    · exact (hr.disjoint i _ hip).le_bot ⟨hpoint i, himage _ h⟩
    · exact (hr.disjoint i _ hiq).le_bot ⟨hpoint i, himage _ h⟩
  have hδ : ∃ δ, δ₂ ≤ δ ∧ 2 * r ≤ δ ∧ c.IsPlumbingRadius p q δ := by
    rcases le_total δ₂ (2 * r) with h | h
    · exact ⟨2 * r, h, le_rfl, h2r⟩
    · exact ⟨δ₂, le_rfl, h, hrad⟩
  obtain ⟨δ, hle, hrδ, hradδ⟩ := hδ
  have hρ : max ρ₂ r < δ := max_lt (hρ₂.trans_le hle) (by linarith [hr.pos])
  obtain ⟨w, hhol, hband, hcp, hcq, -, -⟩ := hdata δ _ hle (le_max_left _ r) hρ hradδ
  exact ⟨δ, _, w, hrδ, le_max_right _ _, hρ, hradδ, hhol, hband, hcp, hcq⟩

/-- The closed discs at the glued points are closed sets of the surface. -/
theorem IsPlumbingRadius.isClosed_discs (h : c.IsPlumbingRadius p q δ) (hρ : ρ ≤ δ) :
    IsClosed (c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
      c.coordPreimage (Sum.inl q) (closedBall 0 ρ)) := by
  have key : ∀ x : S.points, closedBall (0 : ℂ) δ ⊆ (c.insertion.coord (Sum.inl x)).target →
      IsClosed (c.coordPreimage (Sum.inl x) (closedBall 0 ρ)) := fun x hx => by
    have hsub := (closedBall_subset_closedBall hρ).trans hx
    rw [show c.coordPreimage (Sum.inl x) (closedBall 0 ρ) =
      (c.insertion.coord (Sum.inl x)).symm '' closedBall 0 ρ from
        ((c.insertion.coord (Sum.inl x)).symm_image_eq_source_inter_preimage hsub).symm]
    exact ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
      ((c.insertion.coord (Sum.inl x)).continuousOn_symm.mono hsub)).isClosed
  exact (key p h.2.1).union (key q h.2.2.1)

/-- **The collapse is a biholomorphism outside the discs** of a smaller radius. -/
theorem IsPlumbingRadius.exists_collapseChart (h : c.IsPlumbingRadius p q δ) (hρ₀ : 0 ≤ ρ)
    (hρ : ρ ≤ δ)
    (hhol : ∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
        (M' := c.complexStructure.Curve) G.collapse y) :
    ∃ e : OpenPartialHomeomorph c'.complexStructure.Curve c.complexStructure.Curve,
      (e : S'.surface.carrier → S.surface.carrier) = G.collapse ∧
      e.source = G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 ρ))ᶜ ∧
      e.target = (c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 ρ))ᶜ ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  set D := c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
    c.coordPreimage (Sum.inl q) (closedBall 0 ρ)
  have hD : IsClosed D := h.isClosed_discs hρ
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ₀
  have hpD : (p : S.surface.carrier) ∈ D := Or.inl (c.marked_mem_coordPreimage p h0)
  have hqD : (q : S.surface.carrier) ∈ D := Or.inr (c.marked_mem_coordPreimage q h0)
  set E := G.collapse ⁻¹' Dᶜ
  have hE : IsOpen E :=
    (isOpen_preimage_collapse G (T := Prod.snd ⁻¹' Dᶜ) (hD.isOpen_compl.preimage continuous_snd)
      fun _ => iff_of_false (fun hp => hp hpD) (fun hq => hq hqD)).preimage
        (f := fun y => ((0 : ℝ), y)) (by fun_prop)
  have hoff : E ⊆ (range G.seam)ᶜ := fun y hy hs =>
    hy (((G.mem_range_seam_iff y).1 hs).symm ▸ hpD)
  have hcont : ContinuousOn G.collapse E := fun y hy =>
    (G.contMDiffAt_collapse (hoff hy)).continuousAt.continuousWithinAt
  have hopen : IsOpenMap (E.domRestrict G.collapse) := IsOpenMap.of_nhds_le fun y => by
    have hle := G.nhds_le_map_collapse (hoff y.2)
    rw [← map_nhds_subtype_coe_eq_nhds y.2 (hE.mem_nhds y.2), Filter.map_map] at hle
    exact hle
  have : Nonempty c'.complexStructure.Curve := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    exact ⟨G.seam (rayOfNeZero ℝ v hv)⟩
  let e : OpenPartialHomeomorph c'.complexStructure.Curve c.complexStructure.Curve :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((G.bijOn_collapse.injOn.mono hoff).toPartialEquiv G.collapse E) hcont hopen hE
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := fun y hy =>
    (hhol y hy).mdifferentiableWithinAt
  refine ⟨e, rfl, rfl, ?_, hd, RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn
    e.open_source e.open_target hd e.bijOn e.toPartialEquiv.invOn e.continuousOn_symm⟩
  refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy) fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := G.bijOn_collapse.surjOn (a := x)
    fun hxpq => hxpq.elim (fun e => hx (e.symm ▸ hpD)) fun e => hx (e.symm ▸ hqD)
  exact ⟨y, hx, rfl⟩

/-- Near a point of a plumbed curve its coordinate is that below, read through the collapse. -/
theorem IsPlumbed.eventually_collapse_coord_symm (hpl : IsPlumbed G c t c')
    (h : c.IsPlumbingRadius p q δ) (i : PointIndex S' m) :
    ∀ᶠ s in 𝓝 (0 : ℂ), G.collapse ((c'.insertion.coord i).symm s) =
        (c.insertion.coord (glueingPointIndex G i)).symm s ∧
      G.collapse ((c'.insertion.coord i).symm s) ∉ c.coordPreimage (Sum.inl p) (closedBall 0 δ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 δ) := by
  obtain ⟨hoff, hpt, hev⟩ := hpl.point_spec i
  obtain ⟨-, hsrc, hzero⟩ := c'.insertion.2 i
  set φ := c'.insertion.coord i
  set ψ := c.insertion.coord (glueingPointIndex G i)
  have h0 : (0 : ℂ) ∈ φ.target := hzero ▸ φ.map_source hsrc
  have hlim : Tendsto φ.symm (𝓝 0) (𝓝 (c'.point i)) := by
    rw [← c'.coordInv_zero i]
    exact φ.continuousAt_symm h0
  have hcl : Tendsto G.collapse (𝓝 (c'.point i)) (𝓝 (c.point (glueingPointIndex G i))) :=
    hpt ▸ (G.contMDiffAt_collapse hoff).continuousAt
  have hnot : c.point (glueingPointIndex G i) ∉ c.coordPreimage (Sum.inl p) (closedBall 0 δ) ∪
      c.coordPreimage (Sum.inl q) (closedBall 0 δ) :=
    h.2.2.2.2 _ (glueingPointIndex_ne G i).1 (glueingPointIndex_ne G i).2
  filter_upwards [φ.open_target.mem_nhds h0, hlim.eventually hev,
    (hcl.comp hlim).eventually (ψ.open_source.mem_nhds (c.insertion.2 _).2.1),
    (hcl.comp hlim).eventually ((h.isClosed_discs le_rfl).isOpen_compl.mem_nhds hnot)]
    with s hs hse hsd hsn
  refine ⟨?_, hsn⟩
  rw [← show ψ (G.collapse (φ.symm s)) = s from hse.symm.trans (φ.right_inv hs)]
  rw [show φ.symm (ψ (G.collapse (φ.symm s))) = φ.symm s from
    congrArg φ.symm (hse.symm.trans (φ.right_inv hs))]
  exact (ψ.left_inv hsd).symm

end PointedCurve

open PointedCurve in
/-- **A matched function is a function on the plumbed curve.** -/
theorem IsMatched.mem_expansions_of_isPlumbed (hpl : PointedCurve.IsPlumbed G c t c')
    (hr : IsDiscRadius c.insertion r) (htr : t < r * r)
    {f : S.surface.carrier → ℂ}
    (hf : IsMatched (X := c.complexStructure.Curve) c.insertion (Sum.inl p) (Sum.inl q) r t f)
    {cs : PointIndex S m → LaurentSeries ℂ}
    (hcs : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      (cs i).IsExpansionAtZero (f ∘ (c.insertion.coord i).symm)) :
    (fun i => cs (glueingPointIndex G i)) ∈ c'.insertion.expansions := by
  classical
  have ht : 0 < t := hpl.1
  obtain ⟨δ, ρ, w, hrδ, hrρ, hρδ, hrad, hhol, ⟨hbij, hwhol⟩, hcp, hcq⟩ :=
    hpl.exists_data_of_isDiscRadius hr
  have hr0 := hr.pos
  set ξ := c.insertion.coord (Sum.inl p)
  set η := c.insertion.coord (Sum.inl q)
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hsmall : t / (2 * r) < r / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  -- the function at the values between the small radius and the radius
  have hdiff : ∀ i, i = Sum.inl p ∨ i = Sum.inl q → ∀ z : ℂ, t / (2 * r) < ‖z‖ → ‖z‖ ≤ δ →
      DifferentiableAt ℂ (f ∘ (c.insertion.coord i).symm) z := by
    intro i hi z hz1 hz2
    have hball : ∀ {u : ℂ}, ‖u‖ ≤ δ → u ∈ closedBall (0 : ℂ) δ := fun hu =>
      mem_closedBall_zero_iff.2 hu
    have htarget : ∀ j, j = Sum.inl p ∨ j = Sum.inl q →
        closedBall (0 : ℂ) δ ⊆ (c.insertion.coord j).target := by
      rintro j (rfl | rfl)
      exacts [hrad.2.1, hrad.2.2.1]
    have hzt := htarget i hi (hball hz2)
    have hmem : ∀ j, j = Sum.inl p ∨ j = Sum.inl q → ∀ {u : ℂ}, ‖u‖ ≤ δ →
        (c.insertion.coord j).symm u ∈ c.coordPreimage j (closedBall 0 δ) := fun j hj u hu =>
      ⟨(c.insertion.coord j).map_target (htarget j hj (hball hu)), by
        show c.insertion.coord j _ ∈ closedBall (0 : ℂ) δ
        rw [(c.insertion.coord j).right_inv (htarget j hj (hball hu))]
        exact hball hu⟩
    have hsep : ∀ j, j = Sum.inl p ∨ j = Sum.inl q → ∀ {u : ℂ}, ‖u‖ ≤ δ →
        (c.insertion.coord j).symm u = (c.insertion.coord i).symm z → u = z := by
      intro j hj u hu he
      by_cases hji : j = i
      · subst hji
        exact (c.insertion.coord j).symm.injOn (htarget j hj (hball hu)) hzt he
      · refine absurd (he ▸ hmem j hj hu) fun h' => ?_
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        exacts [hji rfl, hrad.notMem_right subset_rfl subset_rfl (hmem _ (Or.inl rfl) hz2) h',
          hrad.notMem_right subset_rfl subset_rfl h' (hmem _ (Or.inr rfl) hz2), hji rfl]
    have hnone : ∀ j, j = Sum.inl p ∨ j = Sum.inl q → (c.insertion.coord i).symm z ∉
        (c.insertion.coord j).symm '' closedBall 0 (‖(t : ℂ)‖ / (2 * r)) := by
      rintro j hj ⟨u, hu, he⟩
      rw [mem_closedBall_zero_iff, hnt] at hu
      obtain rfl := hsep j hj (by linarith) he
      linarith
    refine mdifferentiableAt_iff_differentiableAt.1 <| (hf.mdifferentiableAt _ ?_
      (hnone _ (Or.inl rfl)) (hnone _ (Or.inr rfl))).comp z
        (((contMDiffOn_symm_of_mem_maximalAtlas (c.insertion.2 i).1).mdifferentiableOn (by simp) z
          hzt).mdifferentiableAt ((c.insertion.coord i).open_target.mem_nhds hzt))
    rintro ⟨k, hk⟩
    have hk0 : ‖(0 : ℂ)‖ ≤ δ := by simp [hrad.1.le]
    by_cases hkpq : k = Sum.inl p ∨ k = Sum.inl q
    · have := hsep k hkpq hk0 ((c.coordInv_zero k).trans hk)
      rw [← this, norm_zero] at hz1
      linarith [div_nonneg ht.le (by positivity : (0 : ℝ) ≤ 2 * r)]
    · rw [not_or] at hkpq
      have hki : c.point k = (c.insertion.coord i).symm z := hk
      refine hrad.2.2.2.2 k hkpq.1 hkpq.2 ?_
      rw [hki]
      rcases hi with rfl | rfl
      exacts [Or.inl (hmem _ (Or.inl rfl) hz2), Or.inr (hmem _ (Or.inr rfl) hz2)]
  -- the function read on the annulus
  let φ : ℂ → ℂ := fun z => if t / (2 * r) < ‖z‖ then f (ξ.symm z) else f (η.symm (t / z))
  have hφq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 2 * r → φ z = f (η.symm (t / z)) := fun z hz hz2 => by
    simp only [φ]
    split_ifs with h
    · refine hf.agree z hz hz2 ?_
      rw [norm_div, hnt, div_lt_iff₀ (norm_pos_iff.2 hz)]
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).1 h]
    · rfl
  have hφ : ∀ z : ℂ, t / δ < ‖z‖ → ‖z‖ < δ → DifferentiableAt ℂ φ z := by
    intro z hz1 hz2
    rcases lt_or_ge (t / (2 * r)) ‖z‖ with h | h
    · exact (hdiff _ (Or.inl rfl) z h hz2.le).congr_of_eventuallyEq
        ((continuous_norm.continuousAt.eventually_const_lt h).mono fun u hu => if_pos hu)
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (div_nonneg ht.le hrad.1.le) hz1)
      have hn : ‖(t : ℂ) / z‖ = t / ‖z‖ := by rw [norm_div, hnt]
      have h1 : t / (2 * r) < ‖(t : ℂ) / z‖ := by
        rw [hn]
        exact div_lt_div_of_pos_left ht (norm_pos_iff.2 hz0) (by linarith)
      have h2 : ‖(t : ℂ) / z‖ ≤ δ := by
        rw [hn, div_le_iff₀ (norm_pos_iff.2 hz0)]
        linarith [(div_lt_iff₀ hrad.1).1 hz1]
      refine ((hdiff _ (Or.inr rfl) _ h1 h2).comp z
        ((differentiableAt_const _).fun_div differentiableAt_fun_id hz0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖z‖ < 2 * r by linarith), eventually_ne_nhds hz0] with u hu hu0
      exact hφq u hu0 hu
  set B := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
    c.coordPreimage (Sum.inl q) (ball 0 δ))
  obtain ⟨e, he, hes, -, hed, -⟩ := hrad.exists_collapseChart (hr0.le.trans hrρ) hρδ.le hhol
  have hout : ∀ y, y ∉ B → y ∈ e.source := fun y hy => by
    rw [hes]
    exact fun h => hy (h.imp
      (fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
      fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
  let F : c'.complexStructure.Curve → ℂ := fun y =>
    if y ∈ B then φ (w y) else f (G.collapse y)
  have hFeq : ∀ y ∈ e.source, F y = f (G.collapse y) := fun y hy => by
    simp only [F]
    split_ifs with hyB
    · rw [hes] at hy
      rcases hyB with h | h
      · have hcol : G.collapse y ∈
            c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) :=
          ⟨h.1, h.2, fun h' => hy (Or.inl ⟨h.1, h'⟩)⟩
        rw [hcp y hcol]
        have hgt : ρ < ‖c.coord (Sum.inl p) (G.collapse y)‖ :=
          not_le.1 fun h' => hcol.2.2 (mem_closedBall_zero_iff.2 h')
        exact (if_pos (by linarith)).trans (congrArg f (ξ.left_inv h.1))
      · have hcol : G.collapse y ∈
            c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) :=
          ⟨h.1, h.2, fun h' => hy (Or.inr ⟨h.1, h'⟩)⟩
        rw [hcq y hcol]
        have hgt : ρ < ‖c.coord (Sum.inl q) (G.collapse y)‖ :=
          not_le.1 fun h' => hcol.2.2 (mem_closedBall_zero_iff.2 h')
        have hpos : 0 < ‖c.coord (Sum.inl q) (G.collapse y)‖ := by linarith
        rw [hφq _ (div_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') (norm_pos_iff.1 hpos))
          (by rw [norm_div, hnt, div_lt_iff₀ hpos]; nlinarith),
          div_div_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne')]
        exact congrArg f (η.left_inv h.1)
    · rfl
  refine ⟨F, fun y hy => ?_, fun i => ?_⟩
  · by_cases hyB : y ∈ B
    · obtain ⟨hw1, hw2⟩ := hbij.mapsTo hyB
      refine ((hφ _ hw1 hw2).mdifferentiableAt.comp (M := c'.complexStructure.Curve) y
        (hwhol y hyB)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_band G c hrad.1).mem_nhds hyB] with u hu
      exact if_pos hu
    · have hys := hout y hyB
      suffices h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
          (f ∘ G.collapse) y from h.congr_of_eventuallyEq
            (by filter_upwards [e.open_source.mem_nhds hys] with u hu using hFeq u hu)
      have hsmallsub : ∀ x : S.points,
          (c.insertion.coord (Sum.inl x)).symm '' closedBall 0 (‖(t : ℂ)‖ / (2 * r)) ⊆
            c.coordPreimage (Sum.inl x) (ball 0 δ) := by
        rintro x _ ⟨u, hu, rfl⟩
        rw [mem_closedBall_zero_iff, hnt] at hu
        have hut := hr.subset_target (Sum.inl x)
          (mem_closedBall_zero_iff.2 (hu.trans (by linarith)))
        refine ⟨(c.insertion.coord _).map_target hut, ?_⟩
        show c.insertion.coord (Sum.inl x) _ ∈ ball (0 : ℂ) δ
        rw [(c.insertion.coord _).right_inv hut, mem_ball_zero_iff]
        linarith
      have hfy : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) f (G.collapse y) := by
        refine hf.mdifferentiableAt (G.collapse y) ?_ (fun h => hyB (Or.inl (hsmallsub p h)))
          fun h => hyB (Or.inr (hsmallsub q h))
        rintro ⟨k, hk⟩
        have hk' : c.point k = G.collapse y := hk
        by_cases hkp : k = Sum.inl p
        · refine hyB (Or.inl ?_)
          rw [← hk', hkp]
          exact c.point_mem_coordPreimage _ (mem_ball_self hrad.1)
        by_cases hkq : k = Sum.inl q
        · refine hyB (Or.inr ?_)
          rw [← hk', hkq]
          exact c.point_mem_coordPreimage _ (mem_ball_self hrad.1)
        obtain ⟨j, rfl⟩ := exists_glueingPointIndex_eq G hkp hkq
        obtain ⟨hjoff, hjpt, -⟩ := hpl.point_spec j
        have hyoff : y ∉ range G.seam := fun hs => hyB (Or.inl (by
          rw [(G.mem_range_seam_iff y).1 hs]
          exact c.marked_mem_coordPreimage p (mem_ball_self hrad.1)))
        exact hy ⟨j, G.bijOn_collapse.injOn hjoff hyoff (hjpt.trans hk')⟩
      refine (hfy.comp (M := c'.complexStructure.Curve) (M' := c.complexStructure.Curve) y ?_)
      exact he ▸ (hed y hys).mdifferentiableAt (e.open_source.mem_nhds hys)
  · refine (hcs _ (glueingPointIndex_ne G i).1 (glueingPointIndex_ne G i).2).of_eventuallyEq ?_
    refine ((hpl.eventually_collapse_coord_symm hrad i).mono fun s hs => ?_).filter_mono
      nhdsWithin_le_nhds
    refine ((if_neg fun h => hs.2 ?_).trans (congrArg f hs.1)).symm
    exact h.imp (fun h => ⟨h.1, ball_subset_closedBall h.2⟩)
      fun h => ⟨h.1, ball_subset_closedBall h.2⟩

open PointedCurve in
/-- **A function on the plumbed curve is matched.** -/
theorem exists_isMatched_of_isPlumbed (hpl : PointedCurve.IsPlumbed G c t c')
    (hr : IsDiscRadius c.insertion r) {d : PointIndex S' m → LaurentSeries ℂ}
    (hd : d ∈ c'.insertion.expansions) :
    ∃ f : S.surface.carrier → ℂ,
      IsMatched (X := c.complexStructure.Curve) c.insertion (Sum.inl p) (Sum.inl q) r t f ∧
      ∀ i, (d i).IsExpansionAtZero
        (f ∘ (c.insertion.coord (glueingPointIndex G i)).symm) := by
  classical
  obtain ⟨F, hF, hFd⟩ := hd
  have ht : 0 < t := hpl.1
  obtain ⟨δ, ρ, w, hrδ, hrρ, hρδ, hrad, hhol, ⟨hbij, hwhol⟩, hcp, hcq⟩ :=
    hpl.exists_data_of_isDiscRadius hr
  have hr0 := hr.pos
  have : Nonempty S'.surface.carrier := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    exact ⟨G.seam (rayOfNeZero ℝ v hv)⟩
  set ξ := c.insertion.coord (Sum.inl p)
  set η := c.insertion.coord (Sum.inl q)
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  set B := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
    c.coordPreimage (Sum.inl q) (ball 0 δ))
  obtain ⟨W, hWs, hWt, hWw, -, -, hWd⟩ :=
    exists_bandChart c'.complexStructure (isOpen_band G c hrad.1) hbij hwhol
  obtain ⟨e, he, hes, het, -, hei⟩ :=
    hrad.exists_collapseChart (hr0.le.trans hrρ) hρδ.le hhol
  have hpts : ∀ y, y ∈ range c'.insertion.point → y ∉ B := by
    rintro _ ⟨i, rfl⟩ h
    obtain ⟨-, hpt, -⟩ := hpl.point_spec i
    refine hrad.2.2.2.2 _ (glueingPointIndex_ne G i).1 (glueingPointIndex_ne G i).2 (hpt ▸ ?_)
    exact h.imp (fun h => ⟨h.1, ball_subset_closedBall h.2⟩)
      fun h => ⟨h.1, ball_subset_closedBall h.2⟩
  -- the function read on the annulus
  have hA : ∀ z ∈ W.target, DifferentiableAt ℂ (fun u => F (W.symm u)) z := fun z hz => by
    have hzB : W.symm z ∈ B := by
      rw [show B = W.source from hWs.symm]
      exact W.map_target hz
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp
      (M := ℂ) (M' := c'.complexStructure.Curve) z (hF _ fun h => hpts _ h hzB) ?_)
    exact (hWd z (hWt ▸ hz)).mdifferentiableAt (hWt ▸ W.open_target.mem_nhds hz)
  have hWl : ∀ y ∈ B, W.symm (w y) = y := fun y hy => by
    rw [← hWw y hy]
    exact W.left_inv (hWs.symm ▸ hy)
  have hinv : ∀ y ∈ e.source, e.symm (G.collapse y) = y := fun y hy => by
    rw [← he]
    exact e.left_inv hy
  let Dp := c.coordPreimage (Sum.inl p) (ball 0 δ)
  let Dq := c.coordPreimage (Sum.inl q) (ball 0 δ)
  have hDo : ∀ x : S.points, IsOpen (c.coordPreimage (Sum.inl x) (ball 0 δ)) := fun x =>
    (c.insertion.coord (Sum.inl x)).isOpen_inter_preimage isOpen_ball
  let f : c.complexStructure.Curve → ℂ := fun x =>
    if x ∈ Dp then F (W.symm (ξ x)) else if x ∈ Dq then F (W.symm (t / η x)) else F (e.symm x)
  have hdisj : ∀ x ∈ Dq, x ∉ Dp := fun x hx hx' =>
    hrad.notMem_right (U := ball 0 δ) (V := ball 0 δ) ball_subset_closedBall ball_subset_closedBall
      hx' hx
  have hfe : ∀ x ∈ e.target, f x = F (e.symm x) := fun x hx => by
    have hy := e.map_target hx
    have hcol : G.collapse (e.symm x) = x := by rw [← he]; exact e.right_inv hx
    rw [het] at hx
    simp only [f]
    split_ifs with h1 h2
    · have hB : e.symm x ∈ B := Or.inl (by rw [hcol]; exact h1)
      have hw' := hcp (e.symm x) (by
        rw [hcol]
        exact ⟨h1.1, h1.2, fun h' => hx (Or.inl ⟨h1.1, h'⟩)⟩)
      rw [hcol] at hw'
      exact congrArg F ((congrArg W.symm hw').symm.trans (hWl _ hB))
    · have hB : e.symm x ∈ B := Or.inr (by rw [hcol]; exact h2)
      have hw' := hcq (e.symm x) (by
        rw [hcol]
        exact ⟨h2.1, h2.2, fun h' => hx (Or.inr ⟨h2.1, h'⟩)⟩)
      rw [hcol] at hw'
      exact congrArg F ((congrArg W.symm hw').symm.trans (hWl _ hB))
    · rfl
  have hexp : ∀ i, (d i).IsExpansionAtZero
      (f ∘ (c.insertion.coord (glueingPointIndex G i)).symm) := fun i => by
    refine (hFd i).of_eventuallyEq (((hpl.eventually_collapse_coord_symm hrad i).mono
      fun s hs => ?_).filter_mono nhdsWithin_le_nhds)
    obtain ⟨h1, h2⟩ := hs
    have hsrc : (c'.insertion.coord i).symm s ∈ e.source := by
      rw [hes]
      exact fun h => h2 (h.imp
        (fun h => ⟨h.1, closedBall_subset_closedBall hρδ.le h.2⟩)
        fun h => ⟨h.1, closedBall_subset_closedBall hρδ.le h.2⟩)
    show F _ = f _
    rw [← h1]
    refine (congrArg F (hinv _ hsrc)).symm.trans (hfe _ ?_).symm
    rw [← he]
    exact e.map_source hsrc
  refine ⟨f, ⟨fun x hx hxp hxq => ?_, fun i hip hiq => ?_, fun u hu hu1 hu2 => ?_⟩, hexp⟩
  · have hbig : ∀ (j : S.points), x ∈ c.coordPreimage (Sum.inl j) (ball 0 δ) →
        x ∉ (c.insertion.coord (Sum.inl j)).symm '' closedBall 0 (‖(t : ℂ)‖ / (2 * r)) →
        t / (2 * r) < ‖c.coord (Sum.inl j) x‖ ∧ ‖c.coord (Sum.inl j) x‖ < δ := fun j hj hn =>
      ⟨not_le.1 fun h => hn ⟨_, mem_closedBall_zero_iff.2 (hnt.symm ▸ h),
        (c.insertion.coord _).left_inv hj.1⟩, mem_ball_zero_iff.1 hj.2⟩
    have hcoord : ∀ (j : S.points), x ∈ c.coordDomain (Sum.inl j) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
          (c.insertion.coord (Sum.inl j)) x := fun j hj =>
      ((contMDiffOn_of_mem_maximalAtlas (c.insertion.2 (Sum.inl j)).1).contMDiffAt
        ((c.insertion.coord _).open_source.mem_nhds hj)).mdifferentiableAt (by simp)
    have hle : t / δ ≤ t / (2 * r) := div_le_div_of_nonneg_left ht.le (by positivity) hrδ
    by_cases h1 : x ∈ Dp
    · obtain ⟨ha, hb⟩ := hbig p h1 hxp
      refine ((hA (ξ x) (hWt.symm ▸ ⟨hle.trans_lt ha, hb⟩)).mdifferentiableAt.comp
        (M := c.complexStructure.Curve) x (hcoord p h1.1)).congr_of_eventuallyEq ?_
      filter_upwards [(hDo p).mem_nhds h1] with v hv
      exact if_pos hv
    by_cases h2 : x ∈ Dq
    · obtain ⟨ha, hb⟩ := hbig q h2 hxq
      replace ha : t / (2 * r) < ‖η x‖ := ha
      replace hb : ‖η x‖ < δ := hb
      have hpos : 0 < ‖η x‖ := lt_of_le_of_lt (by positivity) ha
      have hmem : (t : ℂ) / η x ∈ W.target := by
        rw [hWt]
        show t / δ < ‖(t : ℂ) / η x‖ ∧ ‖(t : ℂ) / η x‖ < δ
        rw [norm_div, hnt]
        refine ⟨div_lt_div_of_pos_left ht hpos hb, lt_of_lt_of_le ?_ hrδ⟩
        rw [div_lt_iff₀ hpos]
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).1 ha]
      have hin : DifferentiableAt ℂ (fun v : ℂ => (t : ℂ) / v) (η x) :=
        (differentiableAt_const _).fun_div differentiableAt_fun_id (norm_pos_iff.1 hpos)
      refine (((hA _ hmem).comp (η x) hin).mdifferentiableAt.comp
        (M := c.complexStructure.Curve) x (hcoord q h2.1)).congr_of_eventuallyEq ?_
      filter_upwards [(hDo q).mem_nhds h2] with v hv
      exact (if_neg (hdisj v hv)).trans (if_pos hv)
    have hxt : x ∈ e.target := by
      rw [het]
      exact fun h => h.elim
        (fun h => h1 ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
        fun h => h2 ⟨h.1, closedBall_subset_ball hρδ h.2⟩
    refine MDifferentiableAt.congr_of_eventuallyEq (f := F ∘ e.symm) ?_
      (by filter_upwards [e.open_target.mem_nhds hxt] with v hv using hfe v hv)
    refine (hF _ fun ⟨i, hi⟩ => hx ⟨glueingPointIndex G i, ?_⟩).comp
      (M := c.complexStructure.Curve) (M' := c'.complexStructure.Curve) x
      ((hei x hxt).mdifferentiableAt (e.open_target.mem_nhds hxt))
    refine (hpl.point_spec i).2.1.symm.trans ?_
    show G.collapse (c'.insertion.point i) = x
    rw [hi, ← he]
    exact e.right_inv hxt
  · obtain ⟨j, rfl⟩ := exists_glueingPointIndex_eq G hip hiq
    exact ⟨d j, hexp j⟩
  · have hut : ∀ (j : S.points) {v : ℂ}, ‖v‖ < 2 * r →
        (c.insertion.coord (Sum.inl j)).symm v ∈ c.coordPreimage (Sum.inl j) (ball 0 δ) ∧
          c.insertion.coord (Sum.inl j) ((c.insertion.coord (Sum.inl j)).symm v) = v := by
      intro j v hv
      have hv' := hr.subset_target (Sum.inl j) (mem_closedBall_zero_iff.2 hv.le)
      refine ⟨⟨(c.insertion.coord _).map_target hv', ?_⟩, (c.insertion.coord _).right_inv hv'⟩
      show c.insertion.coord (Sum.inl j) _ ∈ ball (0 : ℂ) δ
      rw [(c.insertion.coord _).right_inv hv', mem_ball_zero_iff]
      exact hv.trans_le hrδ
    obtain ⟨h1, h1'⟩ := hut p hu1
    obtain ⟨h2, h2'⟩ := hut q hu2
    refine (if_pos h1).trans (Eq.trans ?_ ((if_neg (hdisj _ h2)).trans (if_pos h2)).symm)
    refine congrArg (fun v => F (W.symm v)) (h1'.trans ?_)
    exact (div_div_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne')).symm.trans
      (congrArg ((t : ℂ) / ·) h2'.symm)

end FarTopology.ConformalBlocks

end

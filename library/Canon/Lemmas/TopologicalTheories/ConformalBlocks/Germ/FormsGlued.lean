/-
Forms carried to a plumbed curve along the collapse and the band.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.BandCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsPeriods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsAvoid

/-!
# Forms on a plumbed curve

A form with primitives on the discs of a curve and a function on the annulus of the band which
agrees on the collars with the primitives at the two branches glue to a form on the plumbed
curve: the pull-back along the collapse outside the discs of half the radius, the differential of
the function of the band inside.  It has the expansions of the form at the points below, and no
periods on the glued subgroup when the smoothed form has none on the subgroup of the curve.

## Main definitions

* `FarTopology.ConformalBlocks.gluedForm`: the form.

## Main results

* `FarTopology.ConformalBlocks.IsBandPrimitive.isHolomorphicFormOn_gluedForm`.
* `FarTopology.ConformalBlocks.IsBandPrimitive.isFormExpansion_gluedForm`.
* `FarTopology.ConformalBlocks.IsBandPrimitive.hasZeroPeriods_gluedForm`.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT Filter Metric Set AlgebraicTopology
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

section Generic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X]

/-- A form which near each point of a set is a form holomorphic there is holomorphic on it. -/
theorem isHolomorphicFormOn_of_exists_eq (hC : HasRegularCharts X) {η : CovectorField X}
    {U : Set X} (h : ∀ x ∈ U, ∃ η₀ V, IsOpen V ∧ x ∈ V ∧ IsHolomorphicFormOn η₀ V ∧
      ∀ z ∈ V, η z = η₀ z) : IsHolomorphicFormOn η U := by
  refine isHolomorphicFormOn_of_locally hC fun x hx => ?_
  obtain ⟨η₀, V, hV, hxV, hη₀, heq⟩ := h x hx
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  obtain ⟨f, hf, hev⟩ := hη₀.exists_analyticAt hV hφ ⟨mem_chart_source ℂ x, hxV⟩
  refine ⟨_, hφ, mem_chart_source ℂ x, f, hf, ?_⟩
  filter_upwards [hev, hV.mem_nhds hxV] with z hz hzV v
  rw [heq z hzV]
  exact hz v

end Generic

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The discs of half the radius at the two branches. -/
def halfDiscs (c : PointedCurve S m) (p q : S.points) (δ : ℝ) : Set S.surface.carrier :=
  c.coordPreimage (Sum.inl p) (closedBall 0 (δ / 2)) ∪
    c.coordPreimage (Sum.inl q) (closedBall 0 (δ / 2))

/-- A disc in a coordinate is its preimage. -/
theorem symm_image_eq_coordPreimage (c : PointedCurve S m) (i : PointIndex S m) {U : Set ℂ}
    (hU : U ⊆ (c.insertion.coord i).target) :
    (c.insertion.coord i).symm '' U = c.coordPreimage i U :=
  (c.insertion.coord i).symm_image_eq_source_inter_preimage hU

/-- The preimage of an open set holding both branches is open in the glued surface. -/
theorem isOpen_collapse_preimage_of_mem (G : S.Glueing p q g S') {W : Set S.surface.carrier}
    (hW : IsOpen W) (hp : (p : S.surface.carrier) ∈ W) (hq : (q : S.surface.carrier) ∈ W) :
    IsOpen (G.collapse ⁻¹' W) := by
  convert (isOpen_image_pinchMap hW (iff_of_true hp hq)).preimage G.continuous_pinch using 1
  ext y
  refine ⟨fun hy => ⟨_, hy, rfl⟩, ?_⟩
  rintro ⟨x, hx, he⟩
  rcases (pinchMap_eq_iff _ _ x _).1 he with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact (h ▸ hx : G.collapse y ∈ W)
  · exact (h ▸ hq : G.collapse y ∈ W)
  · exact (h ▸ hp : G.collapse y ∈ W)

/-- The preimage off the seam of an open set is open in the glued surface. -/
theorem isOpen_compl_seam_inter_preimage_collapse (G : S.Glueing p q g S')
    {W : Set S.surface.carrier} (hW : IsOpen W) :
    IsOpen ((range G.seam)ᶜ ∩ G.collapse ⁻¹' W) :=
  G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage G.isClosed_range_seam.isOpen_compl hW

open Classical in
/-- The glued form: the pull-back outside the discs of half the radius, the form of the band
inside. -/
def gluedForm (G : S.Glueing p q g S') (c : PointedCurve S m) (δ : ℝ) (w : S'.surface.carrier → ℂ)
    (u : CovectorField S.surface.carrier) (F : ℂ → ℂ) : CovectorField S'.surface.carrier :=
  fun y => if G.collapse y ∈ halfDiscs c p q δ then F (w y) • coordinateDifferential w y
    else (u (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y)

/-- The functions on the annulus of the band with derivative `F` which agree on the collars with
the primitives at the two branches, and the data of the curves. -/
structure IsBandPrimitive (G : S.Glueing p q g S') (c : PointedCurve S m) (t δ r : ℝ)
    (w : S'.surface.carrier → ℂ) (c' : PointedCurve S' m) (u : CovectorField S.surface.carrier)
    (gc Gc : PointIndex S m → ℂ → ℂ) (a : PointIndex S m → ℝ) (F Gb : ℂ → ℂ) : Prop where
  /-- The band curve. -/
  band : IsBandCurve G c t δ w c'
  /-- The radius is at most the disc radius. -/
  radius_le : δ ≤ r
  /-- The primitives on the discs. -/
  primitives : letI := c.complexStructure.chartedSpace
    letI := c.complexStructure.isRiemannSurface
    letI P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
    HasDiscPrimitives P r a u gc Gc
  /-- At the branches the discs of half the radius are left out. -/
  left_out : a (Sum.inl p) = δ / 2 ∧ a (Sum.inl q) = δ / 2
  /-- At the other points only the centres are left out. -/
  centre : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → a i = 0
  /-- The derivative on the annulus. -/
  hasDerivAt : ∀ z : ℂ, t / δ < ‖z‖ → ‖z‖ < δ → HasDerivAt Gb (F z) z
  /-- The first collar. -/
  left : ∀ z : ℂ, δ / 2 < ‖z‖ → ‖z‖ < δ → Gb z = Gc (Sum.inl p) z
  /-- The second collar. -/
  right : ∀ z : ℂ, δ / 2 < ‖z‖ → ‖z‖ < δ → Gb ((t : ℂ) / z) = Gc (Sum.inl q) z

namespace IsBandPrimitive

variable {G : S.Glueing p q g S'} {c : PointedCurve S m} {t δ r : ℝ}
  {w : S'.surface.carrier → ℂ} {c' : PointedCurve S' m} {u : CovectorField S.surface.carrier}
  {gc Gc : PointIndex S m → ℂ → ℂ} {a : PointIndex S m → ℝ} {F Gb : ℂ → ℂ}
  (h : IsBandPrimitive G c t δ r w c' u gc Gc a F Gb)

include h

/-- The branches are in the discs of half the radius. -/
theorem branches_mem : (p : S.surface.carrier) ∈ halfDiscs c p q δ ∧
    (q : S.surface.carrier) ∈ halfDiscs c p q δ := by
  have hmem : ∀ x : S.points, (x : S.surface.carrier) ∈
      c.coordPreimage (Sum.inl x) (closedBall 0 (δ / 2)) := fun x => by
    have hx := (c.insertion.2 (Sum.inl x)).2
    have hx' : c.insertion.point (Sum.inl x) = (x : S.surface.carrier) := c.point_inl x
    replace hx : (x : S.surface.carrier) ∈ (c.insertion.coord (Sum.inl x)).source ∧
        c.insertion.coord (Sum.inl x) (x : S.surface.carrier) = 0 := by rw [← hx']; exact hx
    refine ⟨hx.1, ?_⟩
    show c.insertion.coord (Sum.inl x) (x : S.surface.carrier) ∈ closedBall 0 (δ / 2)
    rw [hx.2]
    exact mem_closedBall_self (half_pos h.band.radius.1).le
  exact ⟨Or.inl (hmem p), Or.inr (hmem q)⟩

/-- A point over the outside of the discs of half the radius is off the seam. -/
theorem notMem_seam {y : S'.surface.carrier} (hy : G.collapse y ∉ halfDiscs c p q δ) :
    y ∉ range G.seam := fun hs => by
  rw [(G.mem_range_seam_iff y).1 hs] at hy
  exact hy h.branches_mem.1

/-- The discs of half the radius are closed. -/
theorem isClosed_halfDiscs : IsClosed (halfDiscs c p q δ) := by
  have hsub : ∀ i : PointIndex S m, closedBall (0 : ℂ) δ ⊆ (c.insertion.coord i).target →
      IsClosed (c.coordPreimage i (closedBall 0 (δ / 2))) := fun i hi => by
    have h2 : closedBall (0 : ℂ) (δ / 2) ⊆ (c.insertion.coord i).target :=
      (closedBall_subset_closedBall (by linarith [h.band.radius.1])).trans hi
    rw [← symm_image_eq_coordPreimage c i h2]
    exact ((isCompact_closedBall (0 : ℂ) (δ / 2)).image_of_continuousOn
      ((c.insertion.coord i).continuousOn_symm.mono h2)).isClosed
  exact (hsub _ h.band.radius.2.1).union (hsub _ h.band.radius.2.2.1)

/-- The set over the outside of the discs of half the radius is open. -/
theorem isOpen_outer : IsOpen {y | G.collapse y ∉ halfDiscs c p q δ} := by
  convert isOpen_compl_seam_inter_preimage_collapse G h.isClosed_halfDiscs.isOpen_compl using 1
  ext y
  exact ⟨fun hy => ⟨h.notMem_seam hy, hy⟩, fun hy => hy.2⟩

/-- The band is open. -/
theorem isOpen_band : IsOpen (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
    c.coordPreimage (Sum.inl q) (ball 0 δ))) := by
  have hmono : halfDiscs c p q δ ⊆ c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ) :=
    union_subset_union (fun x hx => ⟨hx.1, closedBall_subset_ball (by linarith [h.band.radius.1])
      hx.2⟩) fun x hx => ⟨hx.1, closedBall_subset_ball (by linarith [h.band.radius.1]) hx.2⟩
  exact isOpen_collapse_preimage_of_mem G
    (((c.insertion.coord _).isOpen_inter_preimage isOpen_ball).union
      ((c.insertion.coord _).isOpen_inter_preimage isOpen_ball))
    (hmono h.branches_mem.1) (hmono h.branches_mem.2)

/-- The outside of the discs of half the radius, less the points, misses the discs left out. -/
theorem notMem_leftOut {y : S'.surface.carrier} (hy : G.collapse y ∉ halfDiscs c p q δ)
    (hyP : y ∉ range c'.point) :
    G.collapse y ∉ ⋃ i, (c.insertion.coord i).symm '' closedBall 0 (a i) := by
  intro h'
  obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 h'
  by_cases hip : i = Sum.inl p
  · subst hip
    rw [h.left_out.1] at hz
    refine hy (Or.inl ?_)
    rw [← symm_image_eq_coordPreimage c _ ((closedBall_subset_closedBall
      (by linarith [h.band.radius.1])).trans h.band.radius.2.1)]
    exact ⟨z, hz, he⟩
  by_cases hiq : i = Sum.inl q
  · subst hiq
    rw [h.left_out.2] at hz
    refine hy (Or.inr ?_)
    rw [← symm_image_eq_coordPreimage c _ ((closedBall_subset_closedBall
      (by linarith [h.band.radius.1])).trans h.band.radius.2.2.1)]
    exact ⟨z, hz, he⟩
  rw [h.centre i hip hiq, closedBall_zero, mem_singleton_iff] at hz
  subst hz
  rw [coord_symm_zero] at he
  -- a point over a point of the curve is a point of the glued curve
  have hys := h.notMem_seam hy
  refine hyP ?_
  rcases i with x | k
  · have hx : G.collapse y = (x : S.surface.carrier) := he.symm.trans (c.point_inl x)
    have hyS : y ∈ S'.points := (G.mem_points_iff y).2 ⟨hys, hx ▸ x.2⟩
    exact ⟨Sum.inl ⟨y, hyS⟩, c'.point_inl _⟩
  · exact ⟨Sum.inr k, G.bijOn_collapse.injOn (h.band.point _).1 hys
      ((h.band.point _).2.trans he)⟩

/-- The coefficient of the band form. -/
theorem differentiableOn_coefficient :
    DifferentiableOn ℂ F {z : ℂ | t / δ < ‖z‖ ∧ ‖z‖ < δ} := by
  set A := {z : ℂ | t / δ < ‖z‖ ∧ ‖z‖ < δ}
  have hA : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ Gb A := fun z hz =>
    (h.hasDerivAt z hz.1 hz.2).differentiableAt.differentiableWithinAt
  exact ((hd.deriv hA)).congr fun z hz => (h.hasDerivAt z hz.1 hz.2).deriv.symm

omit h in
/-- The differential of the coordinate of the band composed with the collapse. -/
theorem differential_eq_comp {y : S'.surface.carrier} (hys : y ∉ range G.seam)
    (i : PointIndex S m) (hi : G.collapse y ∈ c.coordDomain i) {f : ℂ → ℂ}
    {Φ : S'.surface.carrier → ℂ}
    (hf : DifferentiableAt ℂ f (c.coord i (G.collapse y)))
    (hΦ : Φ =ᶠ[𝓝 y] f ∘ (c.coord i ∘ G.collapse)) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential Φ y v = deriv f (c.coord i (G.collapse y)) *
      coordinateDifferential (c.coord i) (G.collapse y)
        (mfderiv (𝓡 2) (𝓡 2) G.collapse y v) := by
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  have hφ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord i) (G.collapse y) :=
    ((PointedCurve.contMDiffOn_coord c i).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hi)).mdifferentiableAt (by simp)
  have hcol := (G.contMDiffAt_collapse hys).mdifferentiableAt (by simp)
  have hin : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord i ∘ G.collapse) y := hφ.comp y hcol
  unfold coordinateDifferential
  rw [hΦ.mfderiv_eq, mfderiv_comp y (hf.restrictScalars ℝ).mdifferentiableAt hin,
    mfderiv_eq_fderiv, mfderiv_comp y hφ hcol]
  show fderiv ℝ f (c.coord i (G.collapse y)) _ = _
  rw [(hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact mul_comm _ _

/-- The form at a point of a disc, by the coordinate there. -/
theorem apply_eq_mul {i : PointIndex S m} {x : S.surface.carrier} (hx : x ∈ c.coordDomain i)
    (hl : a i < ‖c.coord i x‖) (hu : ‖c.coord i x‖ < 2 * r) (v : TangentSpace (𝓡 2) x) :
    u x v = gc i (c.coord i x) * coordinateDifferential (c.coord i) x v := by
  have key : ∀ z, z = x →
      (∀ v, u z v = gc i (c.coord i x) * coordinateDifferential (c.coord i) z v) →
      u x v = gc i (c.coord i x) * coordinateDifferential (c.coord i) x v := by
    rintro z rfl hz
    exact hz v
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  exact key _ ((c.insertion.coord i).left_inv hx) (h.primitives.eq_mul i _ hl hu)

/-- **On the band the glued form is the form of the band**, also on the collars. -/
theorem gluedForm_band {y : S'.surface.carrier}
    (hy : G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ)) (v : TangentSpace (𝓡 2) y) :
    gluedForm G c δ w u F y v = F (w y) * coordinateDifferential w y v := by
  by_cases hH : G.collapse y ∈ halfDiscs c p q δ
  · rw [gluedForm, if_pos hH]
    rfl
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  have hys := h.notMem_seam hH
  have hδ := h.band.radius.1
  rw [gluedForm, if_neg hH]
  show u (G.collapse y) (mfderiv (𝓡 2) (𝓡 2) G.collapse y v) = _
  set z₀ := G.collapse y with hz₀
  have hmem := (h.band.band_bijOn.mapsTo hy)
  have hann : IsOpen (ball (0 : ℂ) δ \ closedBall 0 (δ / 2)) :=
    isOpen_ball.sdiff isClosed_closedBall
  rcases hy with hy | hy
  · set i : PointIndex S m := Sum.inl p
    have hz : c.coord i z₀ ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2) :=
      ⟨hy.2, fun hc => hH (Or.inl ⟨hy.1, hc⟩)⟩
    have hzδ := mem_ball_zero_iff.1 hz.1
    have hzl : δ / 2 < ‖c.coord i z₀‖ := lt_of_not_ge fun hle =>
      hz.2 (mem_closedBall_zero_iff.2 hle)
    have hwev : w =ᶠ[𝓝 y] id ∘ (c.coord i ∘ G.collapse) :=
      eventually_of_mem ((isOpen_compl_seam_inter_preimage_collapse G
        ((c.insertion.coord i).isOpen_inter_preimage hann)).mem_nhds ⟨hys, hy.1, hz⟩)
        fun x hx => h.band.collar_left x hx.2
    have hwy : w y = c.coord i z₀ := h.band.collar_left y ⟨hy.1, hz⟩
    have hG : HasDerivAt Gb (F (c.coord i z₀)) (c.coord i z₀) :=
      h.hasDerivAt _ (hwy ▸ hmem.1) hzδ
    have hg : HasDerivAt (Gc i) (gc i (c.coord i z₀)) (c.coord i z₀) :=
      h.primitives.hasDerivAt i _ (by rw [h.left_out.1]; exact hzl)
        (by linarith [h.radius_le])
    have heq : F (c.coord i z₀) = gc i (c.coord i z₀) := hG.unique (hg.congr_of_eventuallyEq
      (eventually_of_mem (hann.mem_nhds hz) fun x hx => h.left x
        (lt_of_not_ge fun hle => hx.2 (mem_closedBall_zero_iff.2 hle)) (mem_ball_zero_iff.1 hx.1)))
    have hu := h.apply_eq_mul hy.1 (by rw [h.left_out.1]; exact hzl)
      (by linarith [h.radius_le])
    rw [hu, differential_eq_comp (G := G) (c := c) hys i hy.1 differentiableAt_id hwev v, deriv_id,
      one_mul, hwy, heq]
  · set i : PointIndex S m := Sum.inl q
    have hz : c.coord i z₀ ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2) :=
      ⟨hy.2, fun hc => hH (Or.inr ⟨hy.1, hc⟩)⟩
    have hzδ := mem_ball_zero_iff.1 hz.1
    have hzl : δ / 2 < ‖c.coord i z₀‖ := lt_of_not_ge fun hle =>
      hz.2 (mem_closedBall_zero_iff.2 hle)
    have hz0 : c.coord i z₀ ≠ 0 := norm_pos_iff.1 ((half_pos hδ).trans hzl)
    have hwev : w =ᶠ[𝓝 y] (fun x : ℂ => (t : ℂ) / x) ∘ (c.coord i ∘ G.collapse) :=
      eventually_of_mem ((isOpen_compl_seam_inter_preimage_collapse G
        ((c.insertion.coord i).isOpen_inter_preimage hann)).mem_nhds ⟨hys, hy.1, hz⟩)
        fun x hx => h.band.collar_right x hx.2
    have hwy : w y = (t : ℂ) / c.coord i z₀ := h.band.collar_right y ⟨hy.1, hz⟩
    have hd : HasDerivAt (fun x : ℂ => (t : ℂ) / x) ((t : ℂ) * -((c.coord i z₀) ^ 2)⁻¹)
        (c.coord i z₀) := by
      simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz0).const_mul (t : ℂ)
    have hG : HasDerivAt Gb (F ((t : ℂ) / c.coord i z₀)) ((t : ℂ) / c.coord i z₀) :=
      h.hasDerivAt _ (hwy ▸ hmem.1) (hwy ▸ hmem.2)
    have hg : HasDerivAt (Gc i) (gc i (c.coord i z₀)) (c.coord i z₀) :=
      h.primitives.hasDerivAt i _ (by rw [h.left_out.2]; exact hzl)
        (by linarith [h.radius_le])
    have heq : F ((t : ℂ) / c.coord i z₀) * ((t : ℂ) * -((c.coord i z₀) ^ 2)⁻¹) =
        gc i (c.coord i z₀) := (hG.comp (c.coord i z₀) hd).unique (hg.congr_of_eventuallyEq
      (eventually_of_mem (hann.mem_nhds hz) fun x hx => h.right x
        (lt_of_not_ge fun hle => hx.2 (mem_closedBall_zero_iff.2 hle)) (mem_ball_zero_iff.1 hx.1)))
    have hu := h.apply_eq_mul hy.1 (by rw [h.left_out.2]; exact hzl)
      (by linarith [h.radius_le])
    rw [hu, differential_eq_comp (G := G) (c := c) hys i hy.1 hd.differentiableAt hwev v, hd.deriv,
      hwy, ← heq, mul_assoc]

/-- A point of the glued surface is over the band or outside the discs of half the radius. -/
theorem mem_band_of_mem_halfDiscs {y : S'.surface.carrier}
    (hy : G.collapse y ∈ halfDiscs c p q δ) :
    G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ) :=
  hy.imp (fun hx => ⟨hx.1, closedBall_subset_ball (by linarith [h.band.radius.1]) hx.2⟩)
    fun hx => ⟨hx.1, closedBall_subset_ball (by linarith [h.band.radius.1]) hx.2⟩

/-- **The glued form is holomorphic off the points.** -/
theorem isHolomorphicFormOn_gluedForm :
    letI := c'.complexStructure.chartedSpace
    IsHolomorphicFormOn (gluedForm G c δ w u F) (range c'.point)ᶜ := by
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  let := c'.complexStructure.chartedSpace
  have := c'.complexStructure.isRiemannSurface
  have hC' := c'.complexStructure.hasRegularCharts
  refine isHolomorphicFormOn_of_exists_eq hC' fun y hy => ?_
  by_cases hH : G.collapse y ∈ halfDiscs c p q δ
  · set B := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ))
    have hwd : ∀ x ∈ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w x := h.band.band_holomorphic
    have hFw : ∀ x ∈ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => F (w z)) x := fun x hx =>
      ((h.differentiableOn_coefficient.differentiableAt
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds
            (h.band.band_bijOn.mapsTo hx))).mdifferentiableAt).comp x (hwd x hx)
    refine ⟨_, B, h.isOpen_band, h.mem_band_of_mem_halfDiscs hH,
      (isHolomorphicFormOn_coordinateDifferential hC' h.isOpen_band hwd).mul_function hC'
        h.isOpen_band hFw, fun z hz => ?_⟩
    exact ContinuousLinearMap.ext fun v => h.gluedForm_band hz v
  · set z₀ := G.collapse y
    have hD : IsOpen (⋃ i, (c.insertion.coord i).symm '' closedBall 0 (a i))ᶜ := by
      refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
      have hsub : closedBall (0 : ℂ) (a i) ⊆ (c.insertion.coord i).target := by
        refine (closedBall_subset_closedBall ?_).trans (h.primitives.disc.subset_target i)
        have hr := h.primitives.disc.pos
        have hδ := h.band.radius.1
        by_cases hip : i = Sum.inl p
        · rw [hip, h.left_out.1]; linarith [h.radius_le]
        by_cases hiq : i = Sum.inl q
        · rw [hiq, h.left_out.2]; linarith [h.radius_le]
        rw [h.centre i hip hiq]; linarith
      exact ((isCompact_closedBall (0 : ℂ) (a i)).image_of_continuousOn
        ((c.insertion.coord i).continuousOn_symm.mono hsub)).isClosed
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) z₀
    set φ := chartAt ℂ z₀
    have hz₀φ : z₀ ∈ φ.source := mem_chart_source ℂ z₀
    obtain ⟨f, hf, hev⟩ := h.primitives.holomorphic.exists_analyticAt hD hφ
      ⟨hz₀φ, h.notMem_leftOut hH hy⟩
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.eventually_nhds_iff.1
      (hev.and ((φ.open_source.eventually_mem hz₀φ).and
        ((φ.continuousAt hz₀φ).eventually hf.eventually_analyticAt)))
    set V := {x | G.collapse x ∉ halfDiscs c p q δ} ∩ ((range G.seam)ᶜ ∩ G.collapse ⁻¹' W)
    have hV : IsOpen V := h.isOpen_outer.inter (isOpen_compl_seam_inter_preimage_collapse G hWo)
    have hcol : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => φ (G.collapse z)) x := fun x hx =>
      (((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_source.mem_nhds (hW _ hx.2.2).2.1)).mdifferentiableAt (by simp)).comp x
          (h.band.collapse_holomorphic x hx.1)
    have hfφ : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => f (φ (G.collapse z))) x :=
      fun x hx => (hW _ hx.2.2).2.2.differentiableAt.mdifferentiableAt.comp x (hcol x hx)
    refine ⟨_, V, hV, ⟨hH, h.notMem_seam hH, hzW⟩,
      (isHolomorphicFormOn_coordinateDifferential hC' hV hcol).mul_function hC' hV hfφ,
      fun x hx => ?_⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [gluedForm, if_neg hx.1]
    show u (G.collapse x) (mfderiv (𝓡 2) (𝓡 2) G.collapse x v) =
      f (φ (G.collapse x)) * coordinateDifferential (fun z => φ (G.collapse z)) x v
    rw [(hW _ hx.2.2).1]
    congr 1
    unfold coordinateDifferential
    rw [show (fun z => φ (G.collapse z)) = φ ∘ G.collapse from rfl, mfderiv_comp x
      (c.complexStructure.hasRegularCharts.mdifferentiableAt hφ (hW _ hx.2.2).2.1)
      ((G.contMDiffAt_collapse hx.2.1).mdifferentiableAt (by simp))]
    rfl

/-- **The expansions of the glued form** are those of the form at the points below. -/
theorem isFormExpansion_gluedForm (i : PointIndex S' m) {D : LaurentSeries ℂ}
    (hD : letI := c.complexStructure.chartedSpace
      letI φ : OpenPartialHomeomorph S.surface.carrier ℂ :=
        c.insertion.coord (glueingPointIndex G i)
      IsFormExpansion u φ D) :
    letI := c'.complexStructure.chartedSpace
    letI φ : OpenPartialHomeomorph S'.surface.carrier ℂ := c'.insertion.coord i
    IsFormExpansion (gluedForm G c δ w u F) φ D := by
  obtain ⟨f, hf, hev⟩ := hD
  set k := glueingPointIndex G i
  obtain ⟨hys, hpt⟩ := h.band.point i
  have hcol := G.bijOn_collapse.mapsTo hys
  have hne : ∀ x : S.points, G.collapse (c'.point i) ≠ x → k ≠ Sum.inl x := fun x hx he =>
    hx (hpt.trans ((congrArg c.point he).trans (c.point_inl x)))
  have hout : G.collapse (c'.point i) ∉ halfDiscs c p q δ := by
    rw [hpt]
    intro hm
    refine h.band.radius.2.2.2.2 k (hne p fun e => hcol (Or.inl e))
      (hne q fun e => hcol (Or.inr e)) (hm.imp ?_ ?_) <;>
      exact fun hx => ⟨hx.1, closedBall_subset_closedBall (by linarith [h.band.radius.1]) hx.2⟩
  have hctr : (c'.insertion.coord i).symm 0 = c'.point i := coord_symm_zero c'.insertion i
  have hctr' : (c.insertion.coord k).symm 0 = c.point k := coord_symm_zero c.insertion k
  refine ⟨f, hf, ?_⟩
  show ∀ᶠ y in 𝓝[≠] (c'.insertion.coord i).symm 0, _
  rw [hctr]
  have ht : Tendsto G.collapse (𝓝[≠] (c'.point i)) (𝓝[≠] (c.point k)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hpt ▸
      (G.contMDiffAt_collapse hys).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (G.isClosed_range_seam.isOpen_compl.mem_nhds hys),
      self_mem_nhdsWithin] with y hy (hne' : y ≠ c'.point i) he
    exact hne' (G.bijOn_collapse.injOn hy hys ((mem_singleton_iff.1 he).trans hpt.symm))
  have key : ∀ z, z = c.point k → ∀ {P : S.surface.carrier → Prop},
      (∀ᶠ x in 𝓝[≠] z, P x) → ∀ᶠ x in 𝓝[≠] c.point k, P x := by
    rintro z rfl P hP
    exact hP
  replace hev := key _ hctr' hev
  filter_upwards [ht.eventually hev,
    mem_nhdsWithin_of_mem_nhds (h.isOpen_outer.mem_nhds hout),
    (h.band.coord i).eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds ((isOpen_compl_seam_inter_preimage_collapse G
      (c.insertion.coord k).open_source).mem_nhds ⟨hys, by
        show G.collapse (c'.point i) ∈ (c.insertion.coord k).source
        rw [hpt]; exact (c.insertion.2 k).2.1⟩)] with y hy hyo hyc hyk v
  refine (DFunLike.congr_fun (if_neg hyo : gluedForm G c δ w u F y = _) v).trans ?_
  show u (G.collapse y) (mfderiv (𝓡 2) (𝓡 2) G.collapse y v) = _
  rw [hy]
  show f (c.coord k (G.collapse y)) * coordinateDifferential (c.coord k) (G.collapse y) _ =
    f (c'.coord i y) * coordinateDifferential (c'.coord i) y v
  rw [differential_eq_comp (G := G) (c := c) hyk.1 k hyk.2 differentiableAt_id
    (Φ := c'.coord i) hyc v, deriv_id,
    one_mul, hyc.self_of_nhds]
  rfl

open Classical in
/-- **The glued form has no periods** on the glued subgroup when the smoothed form has none. -/
theorem hasZeroPeriods_gluedForm {b : ℝ} {β : ℂ → ℂ} (hβ : IsDiscCutOff r a b β)
    (hb : δ / 2 < b ∧ b ≤ δ)
    (hθ : letI := c.complexStructure.chartedSpace
      letI := c.complexStructure.isRiemannSurface
      letI P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
      HasZeroPeriods S.surface (smoothedField P r b β u Gc) (range c.point)ᶜ S.lagrangian) :
    HasZeroPeriods S'.surface (gluedForm G c δ w u F) (range c'.point)ᶜ S'.lagrangian := by
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  set P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  set θ := smoothedField P r b β u Gc
  set Φ := discCutOff P r β Gc
  have hsm : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source := fun e he =>
    PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve c.complexStructure he
  have hθc := h.primitives.isClosedField_smoothedField hC hβ hsm
  set I := c.coordPreimage (Sum.inl p) (ball 0 b) ∪ c.coordPreimage (Sum.inl q) (ball 0 b)
  have hI : IsOpen I := ((c.insertion.coord _).isOpen_inter_preimage isOpen_ball).union
    ((c.insertion.coord _).isOpen_inter_preimage isOpen_ball)
  have hHI : halfDiscs c p q δ ⊆ I :=
    union_subset_union (fun x hx => ⟨hx.1, closedBall_subset_ball hb.1 hx.2⟩)
      fun x hx => ⟨hx.1, closedBall_subset_ball hb.1 hx.2⟩
  have hθI : ∀ x ∈ I, θ x = 0 := fun x hx => by
    refine if_pos (mem_iUnion.2 ?_)
    rcases hx with hx | hx <;>
      exact ⟨_, _, hx.2, (c.insertion.coord _).left_inv hx.1⟩
  have hpI : (p : S.surface.carrier) ∈ I := hHI h.branches_mem.1
  have hqI : (q : S.surface.carrier) ∈ I := hHI h.branches_mem.2
  -- the pull-back of the smoothed form
  set θ' : CovectorField S'.surface.carrier := fun y => if y ∈ range G.seam then 0
    else (θ (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y)
  have hθ'0 : ∀ y, G.collapse y ∈ I → θ' y = 0 := fun y hy => by
    by_cases hys : y ∈ range G.seam
    · exact if_pos hys
    · refine (if_neg hys).trans ?_
      rw [hθI _ hy]
      exact ContinuousLinearMap.zero_comp _
  have hθ'c : IsClosedField θ' := fun y => by
    by_cases hys : y ∈ range G.seam
    · exact ⟨G.collapse ⁻¹' I, fun _ => 0, by
        show G.collapse y ∈ I
        rw [(G.mem_range_seam_iff y).1 hys]; exact hpI,
        isOpen_collapse_preimage_of_mem G hI hpI hqI, contMDiffOn_const,
        fun z hz => (hθ'0 z hz).trans mfderiv_const.symm⟩
    · obtain ⟨U, f, hxU, hf⟩ := hθc (G.collapse y)
      refine ⟨(range G.seam)ᶜ ∩ G.collapse ⁻¹' U, f ∘ G.collapse, ⟨hys, hxU⟩,
        isOpen_compl_seam_inter_preimage_collapse G hf.isOpen,
        hf.smooth.comp (G.contMDiffOn_collapse.mono inter_subset_left) fun z hz => hz.2,
        fun z hz => ?_⟩
      refine (if_neg hz.1).trans ?_
      rw [show θ (G.collapse z) = _ from hf.eq_differential _ hz.2]
      exact (mfderiv_comp z (hf.mdifferentiableAt hz.2)
        ((G.contMDiffAt_collapse hz.1).mdifferentiableAt (by simp))).symm
  have hper : ∀ a' ∈ S'.lagrangian, hθ'c.periodMap a' = 0 := fun a' ha' => by
    rw [G.lagrangian_eq] at ha'
    obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.1 ha'
    rw [periodMap_of_collapse G hθc hθ'c
      (eventually_of_mem (hI.mem_nhds hpI) hθI) (eventually_of_mem (hI.mem_nhds hqI) hθI)
      (fun y hy => if_neg hy) (fun y hy => if_pos hy) b']
    exact (hθc.hasZeroPeriods_compl_iff (finite_range c.point)
      S.isIntegralLagrangian.choose_spec.2.1).1 hθ _ (Submodule.mem_comap.1 hb')
  -- the difference is exact off the points
  set Ψ : S'.surface.carrier → ℂ := fun y =>
    if G.collapse y ∈ halfDiscs c p q δ then Gb (w y) else Φ (G.collapse y)
  have hΨI : ∀ y, G.collapse y ∈ I → Ψ y = Gb (w y) := fun y hy => by
    by_cases hH : G.collapse y ∈ halfDiscs c p q δ
    · exact if_pos hH
    refine (if_neg hH).trans ?_
    have key : ∀ i, δ / 2 < ‖c.coord i (G.collapse y)‖ →
        G.collapse y ∈ c.coordPreimage i (ball 0 b) →
        ‖c.coord i (G.collapse y)‖ < δ ∧
          c.coord i (G.collapse y) ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2) ∧
          Φ (G.collapse y) = Gc i (c.coord i (G.collapse y)) := fun i hzl hy => by
      have hzδ : ‖c.coord i (G.collapse y)‖ < δ := (mem_ball_zero_iff.1 hy.2).trans_le hb.2
      refine ⟨hzδ, ⟨mem_ball_zero_iff.2 hzδ, fun hc => not_le.2 hzl (mem_closedBall_zero_iff.1 hc)⟩,
        ?_⟩
      have hΦ : Φ ((c.insertion.coord i).symm (c.coord i (G.collapse y))) = _ :=
        discCutOff_coord_symm h.primitives.disc i (mem_closedBall_zero_iff.2
          (by linarith [h.radius_le, h.band.radius.1] : ‖c.coord i (G.collapse y)‖ ≤ 2 * r))
      rw [show (c.insertion.coord i).symm (c.coord i (G.collapse y)) = G.collapse y from
        (c.insertion.coord i).left_inv hy.1] at hΦ
      rw [hΦ, hβ.one _ hy.2, one_mul]
    rcases hy with hy | hy
    · have hzl : δ / 2 < ‖c.coord (Sum.inl p) (G.collapse y)‖ := lt_of_not_ge fun hle =>
        hH (Or.inl ⟨hy.1, mem_closedBall_zero_iff.2 hle⟩)
      obtain ⟨hzδ, hz, hΦ⟩ := key _ hzl hy
      rw [h.band.collar_left y ⟨hy.1, hz⟩, hΦ]
      exact (h.left _ hzl hzδ).symm
    · have hzl : δ / 2 < ‖c.coord (Sum.inl q) (G.collapse y)‖ := lt_of_not_ge fun hle =>
        hH (Or.inr ⟨hy.1, mem_closedBall_zero_iff.2 hle⟩)
      obtain ⟨hzδ, hz, hΦ⟩ := key _ hzl hy
      rw [h.band.collar_right y ⟨hy.1, hz⟩, hΦ]
      exact (h.right _ hzl hzδ).symm
  have hpt : ∀ y, y ∉ range c'.point → MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) Ψ y ∧
      ∀ v, gluedForm G c δ w u F y v = θ' y v + coordinateDifferential Ψ y v := fun y hyP => by
    by_cases hyI : G.collapse y ∈ I
    · have hB : G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
          c.coordPreimage (Sum.inl q) (ball 0 δ) :=
        hyI.imp (fun hx => ⟨hx.1, ball_subset_ball hb.2 hx.2⟩)
          fun hx => ⟨hx.1, ball_subset_ball hb.2 hx.2⟩
      have hev : Ψ =ᶠ[𝓝 y] Gb ∘ w :=
        eventually_of_mem ((isOpen_collapse_preimage_of_mem G hI hpI hqI).mem_nhds hyI) hΨI
      have hmem := h.band.band_bijOn.mapsTo hB
      have hGd := h.hasDerivAt _ hmem.1 hmem.2
      have hwd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) w y := by
        let := c'.complexStructure.chartedSpace
        have := c'.complexStructure.isRiemannSurface
        have hd : DifferentiableAt ℂ (w ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
          (StableMappingClass.Moduli.analyticAt_comp_symm ⟨_, chart_mem_atlas ℂ y⟩
            (mem_chart_target ℂ y) (by
              rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
              filter_upwards [h.isOpen_band.mem_nhds hB] with z hz
              exact h.band.band_holomorphic z hz)).differentiableAt
        refine ((hd.restrictScalars ℝ).mdifferentiableAt.comp y
          (c'.complexStructure.hasRegularCharts.mdifferentiableAt
            (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y))).congr_of_eventuallyEq ?_
        filter_upwards [(chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with z hz
        simp [(chartAt ℂ y).left_inv hz]
      refine ⟨((hGd.differentiableAt.restrictScalars ℝ).mdifferentiableAt.comp y
        hwd).congr_of_eventuallyEq hev, fun v => ?_⟩
      rw [h.gluedForm_band hB v, hθ'0 y hyI, show (0 : TangentSpace (𝓡 2) y →L[ℝ] ℂ) v = 0 from rfl,
        zero_add]
      unfold coordinateDifferential
      rw [hev.mfderiv_eq, mfderiv_comp y (hGd.differentiableAt.restrictScalars ℝ).mdifferentiableAt
        hwd, mfderiv_eq_fderiv]
      show _ = fderiv ℝ Gb (w y) _
      rw [(hGd.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact mul_comm _ _
    · have hH : G.collapse y ∉ halfDiscs c p q δ := fun hx => hyI (hHI hx)
      have hys := h.notMem_seam hH
      have hev : Ψ =ᶠ[𝓝 y] Φ ∘ G.collapse :=
        eventually_of_mem (h.isOpen_outer.mem_nhds hH) fun z hz => if_neg hz
      obtain ⟨hΦd, hu⟩ := h.primitives.eq_smoothedField_add hC hβ (h.notMem_leftOut hH hyP)
      have hcol := (G.contMDiffAt_collapse hys).mdifferentiableAt (n := ∞) (by simp)
      refine ⟨(hΦd.comp y hcol).congr_of_eventuallyEq hev, fun v => ?_⟩
      rw [gluedForm, if_neg hH]
      show u (G.collapse y) (mfderiv (𝓡 2) (𝓡 2) G.collapse y v) = _
      rw [hu, show θ' y = _ from if_neg hys]
      refine congrArg₂ (· + ·) rfl ?_
      unfold coordinateDifferential
      rw [hev.mfderiv_eq, mfderiv_comp y hΦd hcol]
      rfl
  intro a' ha' γ hγ hr
  let := c'.complexStructure.chartedSpace
  have := c'.complexStructure.isRiemannSurface
  have hgc := (h.isHolomorphicFormOn_gluedForm).continuous_velocity
    c'.complexStructure.hasRegularCharts c'.complexStructure.contMDiffOn_chart
    (finite_range c'.point).isClosed.isOpen_compl hγ.1 hr
  have hmem : ∀ τ, γ τ ∉ range c'.point := fun τ => hr (mem_range_self τ)
  have hθ'v := hθ'c.continuous_velocity hγ.1
  have hΨv : Continuous fun τ => coordinateDifferential Ψ (γ τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ τ (1 : ℝ)) :=
    (hgc.sub hθ'v).congr fun τ => sub_eq_iff_eq_add'.2 ((hpt _ (hmem τ)).2 _)
  have h1 : pathIntegral (gluedForm G c δ w u F) γ =
      pathIntegral (θ' + fun y => coordinateDifferential Ψ y) γ :=
    intervalIntegral.integral_congr fun τ _ => (hpt _ (hmem τ)).2 _
  rw [h1, pathIntegral_add hθ'v hΨv, pathIntegral_differential_loop hγ.1 hγ.2.1
    (fun τ => (hpt _ (hmem τ)).1) hΨv, add_zero, hθ'c.pathIntegral_eq_periodMap hγ, hper a' ha']

end IsBandPrimitive

end FarTopology.ConformalBlocks

end

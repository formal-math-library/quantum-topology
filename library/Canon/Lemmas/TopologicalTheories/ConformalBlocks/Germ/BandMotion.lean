/-
Motions of a plumbed curve with fixed parameter from fields which match across the band.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.BandCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Path
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueBand

/-!
# Motions of a plumbed curve with fixed parameter

A field of a pointed curve off the two half discs, whose speeds of the two coordinates match
across the band through one function on the annulus, is a motion of the constant path of the
plumbed curve: pulled back by the collapse outside, by the coordinate on the band inside.  Motions
of a constant path times functions with poles at the points are such motions again.

## Main results

* `FarTopology.ConformalBlocks.IsBandCurve.exists_isMotion_const`.
* `FarTopology.ConformalBlocks.PointedCurve.IsMotion.mul_expansions`.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold Topology ContDiff

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

namespace PointedCurve

/-- The speed of a family which does not depend on the time. -/
theorem flowSpeed_fun_const (f : S.surface.carrier → ℂ) (τ : ℝ)
    (V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x) (x : S.surface.carrier) :
    flowSpeed (fun _ => f) τ V x = coordinateDifferential f x (V x) := by
  simp only [flowSpeed, deriv_const]
  exact zero_add _

/-- A smooth holomorphic coordinate is a coordinate family of the constant path. -/
theorem isCoordinateFamilyAt_const (c : PointedCurve S m) {f : S.surface.carrier → ℂ}
    {O : Set S.surface.carrier} (hO : IsOpen O) (hfs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f O)
    (hf : c.complexStructure.IsHolomorphicOn f O) {x : S.surface.carrier} (hx : x ∈ O)
    (hb : Function.Bijective (coordinateDifferential f x)) (τ : ℝ) :
    IsCoordinateFamilyAt (fun _ => c) (fun _ => f) τ x :=
  ⟨univ ×ˢ O, (isOpen_univ.prod hO).mem_nhds ⟨trivial, hx⟩,
    hfs.comp contMDiff_snd.contMDiffOn fun _ h => h.2, fun _ y h => hf y h.2, hb⟩

/-- Along a field with holomorphic speeds, the derivatives of holomorphic functions of a constant
path are holomorphic. -/
theorem eventually_mdifferentiableAt_coordinateDifferential {c : PointedCurve S m}
    {τ : ℝ} {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {x : S.surface.carrier}
    (h : ∃ z, IsCoordinateFamilyAt (fun _ => c) z τ x ∧
      ∃ W ∈ 𝓝 x, c.complexStructure.IsHolomorphicOn (flowSpeed z τ V) W)
    {f : S.surface.carrier → ℂ} {O : Set S.surface.carrier} (hO : IsOpen O)
    (hfs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f O) (hf : c.complexStructure.IsHolomorphicOn f O)
    (hx : x ∈ O) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
      (fun y => coordinateDifferential f y (V y)) y := by
  obtain ⟨z, hz, W, hW, hhol⟩ := h
  have h := eventually_mdifferentiableAt_flowSpeed hz hW hhol (w := fun _ => f)
    (U := univ ×ˢ O) ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hx⟩)
    (hfs.comp contMDiff_snd.contMDiffOn fun q hq => hq.2) fun _ y hy => hf y hy.2
  exact h.mono fun y hy => hy.congr_of_eventuallyEq
    (Eventually.of_forall fun y' => (flowSpeed_fun_const f τ V y').symm)

/-- A motion of the constant path times the functions with poles at the points. -/
theorem IsMotion.mul_expansions {c : PointedCurve S m} {τ : ℝ}
    {V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x} {ℓ : PointIndex S m → LaurentSeries ℂ}
    (h : IsMotion (fun _ => c) τ V ℓ) {e : PointIndex S m → LaurentSeries ℂ}
    (he : e ∈ c.insertion.expansions) (τ' : ℝ) :
    ∃ V', IsMotion (fun _ => c) τ' V' (e * ℓ) := by
  let C := c.complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  obtain ⟨F, hF, hFe⟩ := he
  have hχs : ∀ x : S.surface.carrier,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x) (chartAt ℂ x).source := fun x =>
    C.contMDiffOn_chart _ (chart_mem_atlas ℂ x)
  have hχb : ∀ x : S.surface.carrier, ∀ y ∈ (chartAt ℂ x).source,
      Function.Bijective (coordinateDifferential (chartAt ℂ x) y) := fun x y hy =>
    bijective_coordinateDifferential_of_preservesAt
      (C.preservesAt_chart _ (chart_mem_atlas ℂ x) y hy)
  choose V' hV' using fun y : S.surface.carrier =>
    (hχb y y (mem_chart_source ℂ y)).2 (F y * coordinateDifferential (chartAt ℂ y) y (V y))
  have key : ∀ (f : S.surface.carrier → ℂ) (y : S.surface.carrier),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y →
      coordinateDifferential f y (V' y) = F y * coordinateDifferential f y (V y) := by
    intro f y hf
    obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt
      (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y)
      (((hχs y).contMDiffAt ((chartAt ℂ y).open_source.mem_nhds
        (mem_chart_source ℂ y))).mdifferentiableAt (by simp)) hf
    rw [ha (V' y), ha (V y)]
    erw [hV' y]
    exact mul_left_comm _ _ _
  refine ⟨V', fun x hx => ?_, fun i => ?_⟩
  · set χ := chartAt ℂ x
    have hχh : C.IsHolomorphicOn χ χ.source := fun y hy =>
      mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) hy
    have hopen : IsOpen (range c.point)ᶜ := (finite_range _).isClosed.isOpen_compl
    refine ⟨fun _ => χ, isCoordinateFamilyAt_const c χ.open_source (hχs x) hχh
      (mem_chart_source ℂ x) (hχb x x (mem_chart_source ℂ x)) τ', _,
      inter_mem ((χ.open_source.inter hopen).mem_nhds ⟨mem_chart_source ℂ x, hx⟩)
        (eventually_mdifferentiableAt_coordinateDifferential (h.1 x hx) χ.open_source (hχs x) hχh
          (mem_chart_source ℂ x)), fun y hy => ?_⟩
    refine ((hF y hy.1.2).mul hy.2).congr_of_eventuallyEq ?_
    filter_upwards [χ.open_source.mem_nhds hy.1.1] with y' hy'
    exact (flowSpeed_fun_const _ _ _ _).trans (key χ y' (hχh y' hy'))
  · refine ((hFe i).mul_series (h.2 i)).of_eventuallyEq ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((c.insertion.coord i).open_target.mem_nhds
      (zero_mem_coord_target c.insertion i))] with s hs
    rw [Pi.mul_apply, flowSpeed_fun_const, flowSpeed_fun_const]
    exact (key (c.coord i) _
      ((contMDiffOn_of_mem_maximalAtlas (c.insertion.2 i).1).mdifferentiableOn (by simp) _ ((c.insertion.coord i).map_target hs) |>.mdifferentiableAt
        ((c.insertion.coord i).open_source.mem_nhds ((c.insertion.coord i).map_target hs)))).symm

end PointedCurve

/-- **A field off the half discs whose speeds match across the band moves the plumbed curve**:
with the series at the points of those of the normalised curve below them. -/
theorem IsBandCurve.exists_isMotion_const {G : S.Glueing p q g S'} {c : PointedCurve S m}
    {t δ : ℝ} {w : S'.surface.carrier → ℂ} {c' : PointedCurve S' m}
    (h : IsBandCurve G c t δ w c') {V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x}
    {ℓ : PointIndex S m → LaurentSeries ℂ} {φ : ℂ → ℂ}
    (hV : ∀ x ∉ range c.point ∪ (c.coordPreimage (Sum.inl p) (closedBall 0 (δ / 2)) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 (δ / 2))),
      ∃ z, PointedCurve.IsCoordinateFamilyAt (fun _ => c) z 0 x ∧
        ∃ W ∈ 𝓝 x, c.complexStructure.IsHolomorphicOn (PointedCurve.flowSpeed z 0 V) W)
    (hℓ : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → (ℓ i).IsExpansionAtZero
      fun z => PointedCurve.flowSpeed (fun _ => c.coord i) 0 V (c.coordInv i z))
    (hφ : DifferentiableOn ℂ φ {z | t / δ < ‖z‖ ∧ ‖z‖ < δ})
    (hl : ∀ z ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
      φ z = PointedCurve.flowSpeed (fun _ => c.coord (Sum.inl p)) 0 V (c.coordInv (Sum.inl p) z))
    (hr : ∀ z ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
      φ ((t : ℂ) / z) = -((t : ℂ) / z ^ 2 *
        PointedCurve.flowSpeed (fun _ => c.coord (Sum.inl q)) 0 V (c.coordInv (Sum.inl q) z)))
    (τ : ℝ) :
    ∃ V', PointedCurve.IsMotion (fun _ => c') τ V' fun i => ℓ (glueingPointIndex G i) := by
  classical
  set K : Set S.surface.carrier := c.coordPreimage (Sum.inl p) (closedBall 0 (δ / 2)) ∪
    c.coordPreimage (Sum.inl q) (closedBall 0 (δ / 2))
  set Bd : Set S'.surface.carrier := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
    c.coordPreimage (Sum.inl q) (ball 0 δ))
  have hδ : 0 < δ := h.radius.1
  have hoff : ∀ {y}, G.collapse y ∉ K → y ∉ range G.seam := fun {y} hy hs => hy (Or.inl (by
    rw [(G.mem_range_seam_iff y).1 hs]
    exact c.marked_mem_coordPreimage p (mem_closedBall_self (by linarith))))
  have hcover : ∀ y, G.collapse y ∈ K → y ∈ Bd := fun y hy =>
    hy.imp (fun h => ⟨h.1, closedBall_subset_ball (by linarith) h.2⟩)
      fun h => ⟨h.1, closedBall_subset_ball (by linarith) h.2⟩
  have hBo : IsOpen Bd := PointedCurve.isOpen_band G c hδ
  have hKc : ∀ i, closedBall (0 : ℂ) (δ / 2) ⊆ (c.insertion.coord i).target →
      IsClosed (c.coordPreimage i (closedBall 0 (δ / 2))) := fun i hi => by
    rw [show c.coordPreimage i (closedBall 0 (δ / 2)) =
      (c.insertion.coord i).symm '' closedBall 0 (δ / 2) from
        ((c.insertion.coord i).symm_image_eq_source_inter_preimage hi).symm]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((c.insertion.coord i).continuousOn_symm.mono hi)).isClosed
  have hKcl : IsClosed K :=
    (hKc _ ((closedBall_subset_closedBall (by linarith)).trans h.radius.2.1)).union
      (hKc _ ((closedBall_subset_closedBall (by linarith)).trans h.radius.2.2.1))
  have hext : ∀ {y}, G.collapse y ∉ K → ∀ᶠ y' in 𝓝 y, G.collapse y' ∉ K := fun {y} hy =>
    (G.contMDiffAt_collapse (hoff hy)).continuousAt.preimage_mem_nhds
      (hKcl.isOpen_compl.mem_nhds hy)
  -- the coordinate on the band is a chart
  have hwb : ∀ y ∈ Bd, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ w y ∧
      Function.Bijective (coordinateDifferential w y) := by
    intro y hy
    have : Nonempty S'.surface.carrier := ⟨y⟩
    obtain ⟨e, hes, -, hew, hsm, -, -⟩ :=
      PointedCurve.exists_bandChart c'.complexStructure hBo h.band_bijOn h.band_holomorphic
    have hev : ∀ {z}, z ∈ Bd → (w =ᶠ[𝓝 z] e) := fun {z} hz =>
      Filter.mem_of_superset (hBo.mem_nhds hz) fun z' hz' => (hew z' hz').symm
    refine ⟨(hsm.contMDiffAt (hBo.mem_nhds hy)).congr_of_eventuallyEq (hev hy), ?_⟩
    have hatlas := c'.complexStructure.mem_maximalAtlas_of_isHolomorphicOn (e := e) fun z hz =>
      (h.band_holomorphic z (show z ∈ Bd from hes ▸ hz)).congr_of_eventuallyEq
        (hev (show z ∈ Bd from hes ▸ hz)).symm
    rw [coordinateDifferential, (hev hy).mfderiv_eq]
    exact PointedCurve.bijective_mfderiv_of_mem_maximalAtlas c'.complexStructure hatlas
      (hes.symm ▸ hy)
  -- the field pulled back outside, given by the coordinate inside
  let V' : ∀ y : S'.surface.carrier, TangentSpace (𝓡 2) y := fun y =>
    if he : G.collapse y ∉ K then
      ((PointedCurve.bijective_mfderiv_collapse G (hoff he)).2 (V (G.collapse y))).choose
    else if hy : y ∈ Bd then ((hwb y hy).2.2 (φ (w y))).choose else 0
  have hV' : ∀ y, G.collapse y ∉ K →
      mfderiv (𝓡 2) (𝓡 2) G.collapse y (V' y) = V (G.collapse y) := fun y he => by
    simp only [V', dif_pos he]
    exact ((PointedCurve.bijective_mfderiv_collapse G (hoff he)).2
      (V (G.collapse y))).choose_spec
  have hcd : ∀ (f : S.surface.carrier → ℂ) (y : S'.surface.carrier), G.collapse y ∉ K →
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f (G.collapse y) →
      coordinateDifferential (f ∘ G.collapse) y (V' y) =
        coordinateDifferential f (G.collapse y) (V (G.collapse y)) := fun f y he hf => by
    rw [coordinateDifferential_comp_collapse G (hoff he) hf, hV' y he]
  have hcoord : ∀ i, ∀ x ∈ c.coordDomain i, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord i) x :=
    fun i x hx => ((c.contMDiffOn_coord i).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hspeed : ∀ y ∈ Bd, coordinateDifferential w y (V' y) = φ (w y) := by
    intro y hy
    by_cases he : G.collapse y ∈ K
    · have e : V' y = ((hwb y hy).2.2 (φ (w y))).choose := by
        simp only [V', dif_neg (not_not.2 he), dif_pos hy]
      rw [e]
      exact ((hwb y hy).2.2 (φ (w y))).choose_spec
    have hnear : ∀ i, G.collapse y ∈ c.coordPreimage i (ball 0 δ) →
        ∀ᶠ y' in 𝓝 y, G.collapse y' ∈ c.coordPreimage i (ball 0 δ) ∧ G.collapse y' ∉ K :=
      fun i hi => ((G.contMDiffAt_collapse (hoff he)).continuousAt.eventually
        (((c.insertion.coord i).isOpen_inter_preimage isOpen_ball).eventually_mem hi)).and (hext he)
    rcases hy with hp | hq
    · have hev : w =ᶠ[𝓝 y] c.coord (Sum.inl p) ∘ G.collapse :=
        (hnear _ hp).mono fun y' hy' => h.collar_left y'
          ⟨hy'.1.1, hy'.1.2, fun h' => hy'.2 (Or.inl ⟨hy'.1.1, h'⟩)⟩
      rw [coordinateDifferential, hev.mfderiv_eq]
      refine (hcd _ y he (hcoord _ _ hp.1)).trans ?_
      rw [h.collar_left y ⟨hp.1, hp.2, fun h' => he (Or.inl ⟨hp.1, h'⟩)⟩,
        hl _ ⟨hp.2, fun h' => he (Or.inl ⟨hp.1, h'⟩)⟩, PointedCurve.flowSpeed_fun_const,
        c.coordInv_coord hp.1]
    · have hev : w =ᶠ[𝓝 y] fun y' => (t : ℂ) / (c.coord (Sum.inl q) ∘ G.collapse) y' :=
        (hnear _ hq).mono fun y' hy' => h.collar_right y'
          ⟨hy'.1.1, hy'.1.2, fun h' => hy'.2 (Or.inr ⟨hy'.1.1, h'⟩)⟩
      have hout : c.coord (Sum.inl q) (G.collapse y) ∉ closedBall (0 : ℂ) (δ / 2) :=
        fun h' => he (Or.inr ⟨hq.1, h'⟩)
      have h0 : c.coord (Sum.inl q) (G.collapse y) ≠ 0 := fun h0 =>
        hout (h0 ▸ mem_closedBall_self (by linarith))
      have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (Sum.inl q) ∘ G.collapse) y :=
        (hcoord _ _ hq.1).comp y
          ((G.contMDiffAt_collapse (hoff he)).mdifferentiableAt (by simp))
      have h2 := (((hasDerivAt_inv h0).const_mul (t : ℂ)).complexToReal_fderiv.hasMFDerivAt.comp y
        hd.hasMFDerivAt)
      rw [coordinateDifferential, hev.mfderiv_eq]
      refine (DFunLike.congr_fun h2.mfderiv (V' y)).trans ?_
      rw [h.collar_right y ⟨hq.1, hq.2, hout⟩, hr _ ⟨hq.2, hout⟩,
        PointedCurve.flowSpeed_fun_const, c.coordInv_coord hq.1, ← hcd _ y he (hcoord _ _ hq.1)]
      show (t : ℂ) * -((c.coord (Sum.inl q) (G.collapse y)) ^ 2)⁻¹ *
          coordinateDifferential (c.coord (Sum.inl q) ∘ G.collapse) y (V' y) = _
      ring
  refine ⟨V', fun y hy => ?_, fun i => ?_⟩
  · by_cases he : G.collapse y ∈ K
    · have hyB := hcover y he
      refine ⟨fun _ => w, PointedCurve.isCoordinateFamilyAt_const c' hBo
        (fun z hz => (hwb z hz).1.contMDiffWithinAt) h.band_holomorphic hyB (hwb y hyB).2 τ,
        Bd, hBo.mem_nhds hyB, fun z hz => ?_⟩
      have ho : IsOpen {u : ℂ | t / δ < ‖u‖ ∧ ‖u‖ < δ} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      refine ((hφ.differentiableAt (ho.mem_nhds (h.band_bijOn.mapsTo hz))).mdifferentiableAt.comp
        (M := c'.complexStructure.Curve) z (h.band_holomorphic z hz)).congr_of_eventuallyEq ?_
      filter_upwards [hBo.mem_nhds hz] with z' hz'
      exact (PointedCurve.flowSpeed_fun_const w τ V' z').trans (hspeed z' hz')
    · have hx : G.collapse y ∉ range c.point ∪ K := by
        rintro (⟨i, hi⟩ | h')
        · refine hy ?_
          rcases i with x | k
          · have hx : G.collapse y = x := hi.symm.trans (c.point_inl x)
            exact ⟨Sum.inl ⟨y, (G.mem_points_iff y).2 ⟨hoff he, hx ▸ x.2⟩⟩,
              c'.point_inl ⟨y, _⟩⟩
          · exact ⟨Sum.inr k, G.bijOn_collapse.injOn (h.point (Sum.inr k)).1 (hoff he)
              ((h.point (Sum.inr k)).2.trans hi)⟩
        · exact he h'
      obtain ⟨z, hz, W, hW, hhol⟩ := hV _ hx
      obtain ⟨U, hU, hzs, hzh, hzb⟩ := id hz
      obtain ⟨U₁, hU₁, U₂, hU₂, hprod⟩ := mem_nhds_prod_iff.1 hU
      obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU₂
      have hmem : ∀ x ∈ O, ((0 : ℝ), x) ∈ U := fun x hx =>
        hprod ⟨mem_of_mem_nhds hU₁, hOU hx⟩
      have hfs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (z 0) O :=
        hzs.comp (contMDiffOn_const.prodMk contMDiffOn_id) hmem
      have hfh : c.complexStructure.IsHolomorphicOn (z 0) O := fun x hx => hzh 0 x (hmem x hx)
      have hfd : ∀ x ∈ O, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z 0) x := fun x hx =>
        (hfs.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
      obtain ⟨O', hO'sub, hO', hxO'⟩ := mem_nhds_iff.1 (inter_mem (hO.mem_nhds hxO)
        (PointedCurve.eventually_mdifferentiableAt_coordinateDifferential ⟨z, hz, W, hW, hhol⟩
          hO hfs hfh hxO))
      obtain ⟨N, hNsub, hN, hyN⟩ := mem_nhds_iff.1 ((hext he).and
        ((G.contMDiffAt_collapse (hoff he)).continuousAt.preimage_mem_nhds
          (hO'.mem_nhds hxO')))
      refine ⟨fun _ => z 0 ∘ G.collapse, PointedCurve.isCoordinateFamilyAt_const c' hN
        (fun a ha => ((hfs.contMDiffAt (hO.mem_nhds (hO'sub (hNsub ha).2).1)).comp a
          (G.contMDiffAt_collapse (hoff (hNsub ha).1))).contMDiffWithinAt)
        (fun a ha => (hfh _ (hO'sub (hNsub ha).2).1).comp (M := c'.complexStructure.Curve)
          (M' := c.complexStructure.Curve) a (h.collapse_holomorphic a (hNsub ha).1))
        hyN ?_ τ, N, hN.mem_nhds hyN, fun a ha => ?_⟩
      · rw [show (coordinateDifferential (z 0 ∘ G.collapse) y : _ → ℂ) =
            coordinateDifferential (z 0) (G.collapse y) ∘ mfderiv (𝓡 2) (𝓡 2) G.collapse y from
          funext (coordinateDifferential_comp_collapse G (hoff he) (hfd _ hxO))]
        exact hzb.comp (PointedCurve.bijective_mfderiv_collapse G (hoff he))
      · refine ((hO'sub (hNsub ha).2).2.comp (M := c'.complexStructure.Curve)
          (M' := c.complexStructure.Curve) a
          (h.collapse_holomorphic a (hNsub ha).1)).congr_of_eventuallyEq ?_
        filter_upwards [hN.mem_nhds ha] with b hb
        exact (PointedCurve.flowSpeed_fun_const _ τ V' b).trans
          (hcd _ b (hNsub hb).1 (hfd _ (hO'sub (hNsub hb).2).1))
  · obtain ⟨hi1, hi2⟩ := PointedCurve.glueingPointIndex_ne G i
    obtain ⟨hseam, hpc⟩ := h.point i
    set j := glueingPointIndex G i
    have hpK : G.collapse (c'.point i) ∉ K := fun h' => h.radius.2.2.2.2 j hi1 hi2 (hpc ▸
      h'.imp (fun h' => ⟨h'.1, closedBall_subset_closedBall (by linarith) h'.2⟩)
        fun h' => ⟨h'.1, closedBall_subset_closedBall (by linarith) h'.2⟩)
    have hev : ∀ᶠ y in 𝓝 (c'.point i),
        (G.collapse y ∉ K ∧ G.collapse y ∈ c.coordDomain j) ∧
          c'.coord i =ᶠ[𝓝 y] c.coord j ∘ G.collapse :=
      ((hext hpK).and ((G.contMDiffAt_collapse hseam).continuousAt.preimage_mem_nhds
        ((c.insertion.coord j).open_source.mem_nhds (hpc.symm ▸ (c.insertion.2 j).2.1)))).and
        (h.coord i).eventuallyEq_nhds
    have hcont : ContinuousAt (c'.coordInv i) 0 :=
      (c'.insertion.coord i).continuousAt_symm (zero_mem_coord_target c'.insertion i)
    refine (hℓ j hi1 hi2).of_eventuallyEq ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.preimage_mem_nhds
        (show _ ∈ 𝓝 (c'.coordInv i 0) by rw [PointedCurve.coordInv_zero]; exact hev)),
      mem_nhdsWithin_of_mem_nhds ((c'.insertion.coord i).open_target.mem_nhds
        (zero_mem_coord_target c'.insertion i))] with s ⟨⟨hK, hdom⟩, heq⟩ hs
    rw [PointedCurve.flowSpeed_fun_const, PointedCurve.flowSpeed_fun_const]
    have hs' : c.coord j (G.collapse (c'.coordInv i s)) = s :=
      heq.self_of_nhds.symm.trans ((c'.insertion.coord i).right_inv hs)
    rw [show coordinateDifferential (c'.coord i) (c'.coordInv i s) =
        coordinateDifferential (c.coord j ∘ G.collapse) (c'.coordInv i s) from heq.mfderiv_eq,
      hcd _ _ hK (hcoord j _ hdom)]
    conv_lhs => rw [← hs', c.coordInv_coord hdom]

end FarTopology.ConformalBlocks

end

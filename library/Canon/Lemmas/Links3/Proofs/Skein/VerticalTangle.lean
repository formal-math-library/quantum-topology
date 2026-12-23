import Canon.Bridge.Proofs.Skein.GermClass
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Lemmas.SharedLemmasB.SkeinTubes
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Skein.Algebra
import Canon.Skein.Surface.SimpleDiagram

/-!
# Vertically framed tangles and vertical framed links

A tangle over an oriented surface `F` without arcs, whose framing vectors point vertically upwards,
is the same as a framed link of `F × (-1, 1)`, given by tubes, whose bands stand vertically on `F`
and which points upwards at one point of each component.

## Main definition and result

* `Published3.Links.IsTubeLinkOf`: a framed link given by tubes runs along a tangle.
* `Published3.Links.isVertical_iff_exists_isVertical`
-/

noncomputable section

open Set Function Skein Skein.MarkedBridge Canon.Skein
open scoped Manifold ContDiff

namespace Published3.Links

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed link `L` of `F × (-1, 1)`, given by tubes, runs along the loops of the tangle `T` of
`F × (0, 1)`. The annuli of `L` are parametrised by smooth embedded bands `b i`, where the height
`h` of `F × (0, 1)` is read as the height `2h - 1`; the core of the band `b i` is the `i`-th loop of
`T`, and across its core the band points in the direction of the framing vectors of `T`. -/
def IsTubeLinkOf (T : Canon.Skein.Tangle F) (L : _root_.FramedLink (F × Ioo (-1 : ℝ) 1)) : Prop :=
  ∃ (e : Fin T.numLoops ≃ L.ι) (b : Fin T.numLoops → ℝ × ℝ → F × ℝ),
    IsBandFamily thickeningModel b ∧
    (∀ i t, ∃ c : ℝ, 0 < c ∧
      tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) ⟨(t, 0), ((0 : ℝ), c)⟩ = T.loop i t) ∧
    ∀ i (t : ℝ) (s : unitInterval),
      (L.toFun (e i) (Circle.exp (2 * Real.pi * t), FramedLink.band s,
        ⟨1 / 2, by norm_num, by norm_num⟩)).1 = (b i (t, 2 * s - 1)).1 ∧
      ((L.toFun (e i) (Circle.exp (2 * Real.pi * t), FramedLink.band s,
        ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) = 2 * (b i (t, 2 * s - 1)).2 - 1

/-- The height `h` of `F × (0, 1)` as a height of `F × ℝ`. -/
private def stretch (h : ℝ) : ℝ := Real.log (h / (1 - h))

private theorem sigmoid_stretch {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Real.sigmoid (stretch h) = h := sigmoid_log_div hh

private theorem contDiffAt_stretch {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ stretch h := by
  have h1 : (1 : ℝ) - h ≠ 0 := (sub_pos.2 hh.2).ne'
  exact (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) h1).log
    (div_pos hh.1 (sub_pos.2 hh.2)).ne'

/-- Bands standing vertically over the loops of a vertically framed tangle. -/
private theorem exists_bands {T : Canon.Skein.Tangle F} (hT : T.IsVertical) [T2Space F] :
    ∃ (B : Fin T.numLoops → ℝ × ℝ → F × ℝ) (ε : ℝ), 0 < ε ∧ IsBandFamily thickeningModel B ∧
      ∀ i, B i = verticalBand (fun t => (T.loop i t).proj.1)
        (fun t => stretch (T.loop i t).height) ε := by
  have hx : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => (T.loop i t).proj.1 := fun i =>
    contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)
  have hh : ∀ i, ContDiff ℝ ∞ fun t => (T.loop i t).height := fun i =>
    contMDiff_iff_contDiff.1 (contMDiff_height.comp (T.isTangleBand.loops.smooth i))
  have hs : ∀ i, ContDiff ℝ ∞ fun t => stretch (T.loop i t).height := fun i =>
    contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := stretch) t
      (contDiffAt_stretch (T.isTangleBand.loop_height i t)) (hh i).contDiffAt
  have hper : ∀ i t, T.loop i (t + 1) = T.loop i t := T.isTangleBand.loops.periodic
  have hne : ∀ i t, mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => (T.loop i t).proj.1) t ≠ 0 := fun i t he => by
    obtain ⟨c, hc, e⟩ := hT.loop i t
    have hv := curveVelocity_prodMk_fst ((hx i).mdifferentiableAt (x := t) (by simp))
      ((contMDiff_iff_contDiff.2 (hh i)).mdifferentiableAt (x := t) (by simp))
    refine fst_ne_zero_of_linearIndependent hc.ne' (e ▸ T.isTangleBand.loops.independent i t)
      (hv.trans ?_)
    exact congrArg (fun f => f (1 : ℝ)) he
  have hB : IsBandGerm thickeningModel fun i => verticalBand (fun t => (T.loop i t).proj.1)
      (fun t => stretch (T.loop i t).height) 1 := by
    refine ⟨fun i => contMDiff_verticalBand (hx i) (hs i) 1, fun i s t => ?_, fun i s =>
      mfderiv_verticalBand_injective one_ne_zero ((hx i).mdifferentiableAt (by simp))
        ((hs i).differentiable (by simp) _) (hne i s), fun i j s s' e => ?_, fun i s =>
      isInteriorPoint_prod_real_iff.2 (T.isTangleBand.loop_interior i s)⟩
    · simp only [verticalBand, hper]
    · have h1 : (T.loop i s).proj.1 = (T.loop j s').proj.1 := (congrArg Prod.fst e :)
      have h2 : stretch (T.loop i s).height = stretch (T.loop j s').height := by
        have := congrArg Prod.snd e
        simpa [verticalBand] using this
      have h3 : (T.loop i s).height = (T.loop j s').height := by
        rw [← sigmoid_stretch (T.isTangleBand.loop_height i s), h2,
          sigmoid_stretch (T.isTangleBand.loop_height j s')]
      exact T.isTangleBand.loops.injective i j s s' (Prod.ext h1 h3)
  obtain ⟨ε, hε, hfam⟩ := OtherBridge.exists_pos_forall_isBandFamily hB
  refine ⟨_, ε, hε, hfam ε hε le_rfl, fun i => funext fun p => ?_⟩
  obtain ⟨s, t⟩ := p
  rw [thinBand_apply]
  simp [verticalBand]

/-- The tubes around the vertical bands of a vertically framed tangle. -/
private theorem exists_tubeLink [T2Space F] (o : _root_.Manifold.Orientation (𝓡∂ 2) F)
    {T : Canon.Skein.Tangle F} (hT : T.IsVertical) :
    ∃ L : _root_.FramedLink (F × Ioo (-1 : ℝ) 1), IsTubeLinkOf T L ∧
      SurfaceFramedLink.IsVertical L := by
  obtain ⟨B, ε, hε, hB, hBe⟩ := exists_bands hT
  obtain ⟨f, hf, hfb⟩ := SharedLemmasB.exists_tubes (thickenedOrientation o) (by simp) hB
  have hmem : ∀ y : ℝ, 2 * Real.sigmoid y - 1 ∈ Ioo (-1 : ℝ) 1 := fun y =>
    ⟨by linarith [Real.sigmoid_pos y], by linarith [Real.sigmoid_lt_one y]⟩
  let g : C(F × ℝ, F × Ioo (-1 : ℝ) 1) := ⟨fun p => (p.1, ⟨2 * Real.sigmoid p.2 - 1, hmem p.2⟩), by
    have := contDiff_sigmoid.continuous
    fun_prop⟩
  have hg : Injective g := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 (Real.sigmoid_injective ?_)
    have := congrArg Subtype.val h2
    dsimp only at this
    linarith
  refine ⟨⟨Fin T.numLoops, fun i => g.comp (f i), fun p q h => hf (hg h)⟩,
    ⟨Equiv.refl _, fun i p => squashMap (B i p), ?_, fun i t => ?_, fun i t s => ?_⟩, ?_⟩
  · exact hB.comp_of_injOn contMDiff_squashMap injective_squashMap.injOn
      (fun x _ => (bijective_mfderiv_squashMap x).1) fun x hx => by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        have h := hB.2.2.2.2 i s t ht
        rw [isInteriorPoint_prod_real_iff] at h ⊢
        exact h
  · obtain ⟨d, hd, e⟩ := hT.loop i t
    have hk := squashSpeed_pos (stretch (T.loop i t).height)
    refine ⟨d / (ε * squashSpeed (stretch (T.loop i t).height)), by positivity, ?_⟩
    have h1 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := thickeningModel)
      (I'' := thickeningModel) (f := B i) (g := squashMap)
      ⟨(t, 0), ((0 : ℝ), d / (ε * squashSpeed (stretch (T.loop i t).height)))⟩
      (contMDiff_squashMap.mdifferentiableAt (by simp)) ((hB.1 i).mdifferentiableAt (by simp))
    refine h1.trans ?_
    rw [tangentMap_squashMap]
    have hx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun t => (T.loop i t).proj.1) t :=
      (contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)).mdifferentiableAt (by simp)
    have hs : DifferentiableAt ℝ (fun t => stretch (T.loop i t).height) t :=
      (ContDiffAt.comp (g := stretch) t (contDiffAt_stretch (T.isTangleBand.loop_height i t))
        (contMDiff_iff_contDiff.1 (contMDiff_height.comp
          (T.isTangleBand.loops.smooth i))).contDiffAt).differentiableAt (by simp)
    have h2 : (tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (B i)
        ⟨(t, 0), ((0 : ℝ), d / (ε * squashSpeed (stretch (T.loop i t).height)))⟩ : FramedPoint F) =
        ⟨((T.loop i t).proj.1, stretch (T.loop i t).height),
          ((0 : EuclideanSpace ℝ (Fin 2)), d / squashSpeed (stretch (T.loop i t).height))⟩ := by
      refine framedPoint_ext ?_ ?_
      · show B i (t, 0) = _
        rw [hBe]
        simp [verticalBand]
      · show mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (B i) (t, 0)
          ((0 : ℝ), d / (ε * squashSpeed (stretch (T.loop i t).height))) = _
        rw [hBe, mfderiv_verticalBand ε hx hs]
        refine Prod.ext (map_zero (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => (T.loop i t).proj.1) t)) ?_
        show deriv _ _ * (0 : ℝ) + ε * (d / (ε * squashSpeed (stretch (T.loop i t).height))) =
          d / squashSpeed (stretch (T.loop i t).height)
        field_simp
        ring
    rw [h2]
    refine framedPoint_ext (Prod.ext rfl (sigmoid_stretch (T.isTangleBand.loop_height i t))) ?_
    rw [e]
    exact Prod.ext rfl (mul_div_cancel₀ d hk.ne')
  · have h := hfb i t s
    constructor
    · show (f i _).1 = _
      rw [h]
      rfl
    · show 2 * Real.sigmoid (f i _).2 - 1 = _
      rw [h]
      rfl
  · intro i θ s
    obtain ⟨t, rfl⟩ := SharedLemmasB.exists_circleExp_eq θ
    have h := hfb i t s
    have h' := hfb i t ⟨1 / 2, by norm_num, by norm_num⟩
    have hb : FramedLink.band ⟨1 / 2, by norm_num, by norm_num⟩ =
        ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by norm_num [FramedLink.band])
    rw [hb] at h'
    show (f i _).1 = (f i _).1
    rw [h, h', hBe]
    rfl

/-- **Vertical framing.** Let `T` be a tangle over an oriented surface `F` that has no arcs. Its
framing vectors point vertically upwards everywhere exactly when some framed link of `F × (-1, 1)`
that runs along `T` is vertically framed, so that each of its framing segments lies over one point
of `F`, and the framing vector at the starting point of each loop points upwards. The second
condition is needed because bands that are vertical may point downwards as well as upwards. -/
theorem isVertical_iff_exists_isVertical [T2Space F] (o : _root_.Manifold.Orientation (𝓡∂ 2) F)
    {T : Canon.Skein.Tangle F} (hT : T.numArcs = 0) :
    T.IsVertical ↔ (∃ L : _root_.FramedLink (F × Ioo (-1 : ℝ) 1), IsTubeLinkOf T L ∧
      SurfaceFramedLink.IsVertical L) ∧ ∀ i, 0 < (T.loop i 0).vector.2 := by
  refine ⟨fun h => ⟨exists_tubeLink o h, fun i => ?_⟩, ?_⟩
  · obtain ⟨c, hc, e⟩ := h.loop i 0
    rw [e]
    exact hc
  rintro ⟨⟨L, ⟨e, b, hb, hbT, hbL⟩, hL⟩, hup⟩
  refine ⟨fun i t => ?_, fun i => (Fin.cast hT i).elim0⟩
  -- the bands stand on single points of the surface
  have hvert : ∀ i t (s : ℝ), |s| ≤ 1 → (b i (t, s)).1 = (b i (t, 0)).1 := fun i t s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    have h3 := (hbL i t ⟨(s + 1) / 2, by linarith, by linarith⟩).1
    have h4 := (hbL i t ⟨1 / 2, by norm_num, by norm_num⟩).1
    rw [hL] at h3 h4
    dsimp only at h3 h4
    rw [show 2 * ((s + 1) / 2) - 1 = s by ring] at h3
    rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by ring] at h4
    exact h3.symm.trans h4
  have hfst : ∀ i t, (T.loop i t).vector.1 = 0 := fun i t => by
    obtain ⟨c, -, h⟩ := hbT i t
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (t, u)) 0
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt
    have h2 := (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (b i (t, 0))).comp (0 : ℝ)
      (((hb.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) h1)
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u : ℝ => (b i (t, u)).1) 0
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      refine HasMFDerivAt.congr_of_eventuallyEq
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) ((b i (t, 0)).1) (0 : ℝ)) ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with u hu
      exact hvert i t u (by simpa using hu)
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) c
    rw [← h]
    exact h4
  have hne : ∀ i t, (T.loop i t).vector.2 ≠ 0 := fun i t h0 =>
    (T.isTangleBand.loops.independent i t).ne_zero 1 (Prod.ext (hfst i t) h0)
  have hcont : ∀ i, Continuous fun t => (T.loop i t).vector.2 := fun i =>
    (contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i)).continuous
  refine ⟨(T.loop i t).vector.2, ?_, Prod.ext (hfst i t) rfl⟩
  by_contra h
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (hcont i) ⟨t, not_lt.1 h⟩ ⟨0, (hup i).le⟩
  exact hne i s hs

end Published3.Links

end

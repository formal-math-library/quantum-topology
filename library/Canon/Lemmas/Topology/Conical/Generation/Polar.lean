/-
Maps of a basic given by smooth functions of the Euclidean coordinate and the radius.
-/
import Canon.Lemmas.Topology.Conical.Radial

/-!
# Polar maps of basics

A map `(p, c) ↦ (u (p, |c|), w (p, |c|) c)` of a basic, with `u` and `w` smooth on an open set of
pairs of a point and a real number and `w` positive, is conically smooth: its derivative along
the cone-locus is a map of the same kind.  This covers the changes of the Euclidean coordinate,
the changes of the radius and their mixtures, such as the projection to a sphere about a point of
the cone-locus.

## Main results

* `Topology.Conical.along_polar`, `Topology.Conical.smoothOn_polar`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology.Conical

variable {E F X : Type}

/-- The map `(p, c) ↦ (u (p, |c|), w (p, |c|) c)`. -/
def polarMap (u : E × ℝ → F) (w : E × ℝ → ℝ) (x : E × OpenCone X) : F × OpenCone X :=
  (u (x.1, (OpenCone.radius x.2 : ℝ)),
    OpenCone.scale (Real.toNNReal (w (x.1, (OpenCone.radius x.2 : ℝ)))) x.2)

/-- A point of a basic as a point of its Euclidean coordinate and a radius. -/
def polarCoord (x : E × OpenCone X) : E × ℝ :=
  (x.1, (OpenCone.radius x.2 : ℝ))

@[simp] theorem polarCoord_apex (p : E) : polarCoord (p, (OpenCone.apex : OpenCone X)) = (p, 0) := by
  simp [polarCoord]

@[simp] theorem polarMap_apex (u : E × ℝ → F) (w : E × ℝ → ℝ) (p : E) :
    polarMap u w (p, (OpenCone.apex : OpenCone X)) = (u (p, 0), OpenCone.apex) := by
  simp [polarMap]

theorem continuous_polarCoord [TopologicalSpace E] [TopologicalSpace X] :
    Continuous (polarCoord : E × OpenCone X → E × ℝ) :=
  continuous_fst.prodMk (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd))

theorem continuousOn_polarMap [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
    [CompactSpace X] {U : Set (E × OpenCone X)} {S : Set (E × ℝ)} {u : E × ℝ → F}
    {w : E × ℝ → ℝ} (hu : ContinuousOn u S) (hw : ContinuousOn w S)
    (hU : MapsTo polarCoord U S) : ContinuousOn (polarMap u w) U :=
  (hu.comp continuous_polarCoord.continuousOn hU).prodMk
    (continuous_scale₂.comp_continuousOn ((continuous_real_toNNReal.comp_continuousOn
      (hw.comp continuous_polarCoord.continuousOn hU)).prodMk continuousOn_snd))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [CompactSpace X]

/-- A polar map is `C^k` along the cone-locus for every `k`. -/
theorem along_polar {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone X)} {S : Set (E × ℝ)}
    {u : E × ℝ → F} {w : E × ℝ → ℝ}, IsOpen S → ContDiffOn ℝ (⊤ : ℕ∞) u S →
      ContDiffOn ℝ (⊤ : ℕ∞) w S → MapsTo polarCoord U S →
        ConicallyContDiffAlong k E F U (polarMap u w) := by
  induction k with
  | zero => exact fun _ hu hw hU => continuousOn_polarMap hu.continuousOn hw.continuousOn hU
  | succ k ih =>
    intro E F _ _ _ _ U S u w hS hu hw hU
    let π : (E × E) × ℝ → E × ℝ := fun y => (y.1.1, 0)
    let u' : (E × E) × ℝ → F × F := fun y =>
      (u (π y), fderiv ℝ u (π y) (y.1.2, y.2))
    let w' : (E × E) × ℝ → ℝ := fun y => w (π y)
    have hπ : ContDiff ℝ (⊤ : ℕ∞) π := contDiff_fst.fst.prodMk contDiff_const
    have hm : MapsTo π (π ⁻¹' S) S := mapsTo_preimage _ _
    have hu' : ContDiffOn ℝ (⊤ : ℕ∞) u' (π ⁻¹' S) :=
      (hu.comp hπ.contDiffOn hm).prodMk (((hu.fderiv_of_isOpen hS (by simp)).comp
        hπ.contDiffOn hm).clm_apply (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn)
    refine ⟨continuousOn_polarMap hu.continuousOn hw.continuousOn hU, fun p _ => by simp,
      polarMap u' w', ih (hS.preimage hπ.continuous) hu' (hw.comp hπ.contDiffOn hm) ?_,
      fun x hx => ⟨?_, ?_⟩⟩
    · intro y hy
      have := hU hy
      rw [polarCoord_apex] at this
      exact this
    · simp [polarMap, u', π]
    have h0 : (x.1.1, (0 : ℝ)) ∈ S := by
      have := hU hx
      rwa [polarCoord_apex] at this
    -- the coordinates along the ray
    let ray : ℝ≥0 × ((E × E) × OpenCone X) → E × ℝ :=
      fun q => (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, (q.1 : ℝ) * (OpenCone.radius q.2.2 : ℝ))
    have hray : ∀ q, polarCoord (coneRay q) = ray q := fun q => by
      simp [polarCoord, coneRay, ray, OpenCone.radius_scale]
    have hcoord : Continuous ray :=
      (continuous_snd.fst.fst.add ((NNReal.continuous_coe.comp continuous_fst).smul
        continuous_snd.fst.snd)).prodMk ((NNReal.continuous_coe.comp continuous_fst).mul
          (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd.snd)))
    have hray0 : Tendsto ray (𝓝[quotientDomain U] (0, x)) (𝓝 (x.1.1, 0)) :=
      (hcoord.tendsto' _ _ (by simp [ray])).mono_left inf_le_left
    have hscale : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone X) =>
        OpenCone.scale (Real.toNNReal (w (ray q))) q.2.2)
        (𝓝[quotientDomain U] (0, x)) (𝓝 (OpenCone.scale (Real.toNNReal (w (x.1.1, 0))) x.2)) :=
      (continuous_scale₂.tendsto (_, x.2)).comp
        (((continuous_real_toNNReal.tendsto _).comp
          ((hw.continuousOn.continuousAt (hS.mem_nhds h0)).tendsto.comp hray0)).prodMk_nhds
            ((continuous_snd.snd.tendsto' _ _ rfl).mono_left inf_le_left))
    have hdiff : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone X) =>
        (q.1 : ℝ)⁻¹ • (u (ray q) - u (q.2.1.1, 0)))
        (𝓝[quotientDomain U] (0, x))
        (𝓝 (fderiv ℝ u (x.1.1, 0) (x.1.2, (OpenCone.radius x.2 : ℝ)))) := by
      have hf := ((hu.contDiffAt (hS.mem_nhds h0)).hasStrictFDerivAt (by simp)).isLittleO
      set D := fderiv ℝ u (x.1.1, (0 : ℝ))
      let v : ℝ≥0 × ((E × E) × OpenCone X) → E × ℝ :=
        fun q => (q.2.1.2, (OpenCone.radius q.2.2 : ℝ))
      let b : ℝ≥0 × ((E × E) × OpenCone X) → E × ℝ := fun q => (q.2.1.1, 0)
      have hb : Tendsto b (𝓝[quotientDomain U] (0, x)) (𝓝 (x.1.1, 0)) :=
        ((continuous_snd.fst.fst.prodMk continuous_const).tendsto' _ _ rfl).mono_left inf_le_left
      have hv : Tendsto v (𝓝[quotientDomain U] (0, x))
          (𝓝 (x.1.2, (OpenCone.radius x.2 : ℝ))) :=
        ((continuous_snd.fst.snd.prodMk (NNReal.continuous_coe.comp
          (OpenCone.continuous_radius.comp continuous_snd.snd))).tendsto' _ _ rfl).mono_left
            inf_le_left
      have hsub : ∀ q, ray q - b q = (q.1 : ℝ) • v q := fun q => by
        simp [ray, b, v, Prod.smul_mk]
      have ho : (fun q => u (ray q) - u (b q) - D (ray q - b q)) =o[𝓝[quotientDomain U] (0, x)]
          fun q => ray q - b q := hf.comp_tendsto (hray0.prodMk_nhds hb)
      have ho' : (fun q => (q.1 : ℝ)⁻¹ • (u (ray q) - u (b q) - D (ray q - b q)))
          =o[𝓝[quotientDomain U] (0, x)] v := by
        refine ((Asymptotics.isBigO_refl (fun q : ℝ≥0 × ((E × E) × OpenCone X) =>
          ((q.1 : ℝ)⁻¹)) _).smul_isLittleO ho).congr' EventuallyEq.rfl ?_
        filter_upwards [self_mem_nhdsWithin] with q hq
        rw [hsub, inv_smul_smul₀ (NNReal.coe_pos.2 hq.1).ne']
      have hzero : Tendsto (fun q => (q.1 : ℝ)⁻¹ • (u (ray q) - u (b q) - D (ray q - b q)))
          (𝓝[quotientDomain U] (0, x)) (𝓝 0) :=
        (Asymptotics.isLittleO_one_iff ℝ).1 (ho'.trans_isBigO (hv.isBigO_one ℝ))
      have := hzero.add ((D.continuous.tendsto _).comp hv)
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [Function.comp_apply]
      rw [hsub, map_smul, smul_sub, inv_smul_smul₀ (NNReal.coe_pos.2 hq.1).ne', sub_add_cancel]
    refine (hdiff.prodMk_nhds hscale).congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
    refine Prod.ext ?_ ?_
    · show _ = (q.1 : ℝ)⁻¹ • (u (polarCoord (coneRay q)) - (polarMap u w (q.2.1.1, OpenCone.apex)).1)
      rw [hray, polarMap_apex]
    · show _ = OpenCone.scale q.1⁻¹
        (OpenCone.scale (Real.toNNReal (w (polarCoord (coneRay q)))) (coneRay q).2)
      rw [hray, show (coneRay q).2 = OpenCone.scale q.1 q.2.2 from rfl, OpenCone.scale_scale,
        OpenCone.scale_scale]
      rw [mul_comm (q.1⁻¹) _, mul_assoc, inv_mul_cancel₀ hq.1.ne', mul_one]

omit [TopologicalSpace X] [CompactSpace X] in
/-- A polar map with smooth data and positive factor is conically smooth. -/
theorem smoothOn_polar {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] {U : Set (E × OpenCone X.carrier)} {S : Set (E × ℝ)}
    {u : E × ℝ → F} {w : E × ℝ → ℝ} (hS : IsOpen S) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u S)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w S) (hw0 : ∀ z ∈ S, 0 < w z) (hU : MapsTo polarCoord U S) :
    conicallySmoothLevel.SmoothOn a a E F U (polarMap u w) := by
  -- the same map in the coordinates off the cone-locus
  let r : ∀ n, E × ℝ × EuclideanSpace ℝ (Fin n) → E × ℝ :=
    fun _ z => (z.1, Real.exp z.2.1)
  let v : ∀ n, E × ℝ × EuclideanSpace ℝ (Fin n) → F × ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n z => (u (r n z), Real.log (w (r n z) * Real.exp z.2.1), z.2.2)
  have hr : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (r n) := fun n =>
    contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd.fst)
  have hv : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (v n) (r n ⁻¹' S) := fun n => by
    have hmaps : MapsTo (r n) (r n ⁻¹' S) S := mapsTo_preimage _ _
    refine (hu.comp (hr n).contDiffOn hmaps).prodMk (ContDiffOn.prodMk ?_ contDiffOn_snd.snd)
    exact ((hw.comp (hr n).contDiffOn hmaps).mul
      (Real.contDiff_exp.comp contDiff_snd.fst).contDiffOn).log
        fun z hz => (mul_pos (hw0 _ hz) (Real.exp_pos _)).ne'
  have hcoord : ∀ (ψ : BasicChart ConicallySmoothStructure X)
      (y : (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) × OpenCone ψ.link.carrier),
      polarCoord (ψ.coneChart E y) = r ψ.dim y.1 := fun ψ y => by
    simp [polarCoord, BasicChart.coneChart, r, (Real.exp_pos _).le]
  have hkey : ∀ (ψ : BasicChart ConicallySmoothStructure X), ∀ y ∈ ψ.coneChart E ⁻¹' U,
      ψ.coneChart F (v ψ.dim y.1, y.2) = polarMap u w (ψ.coneChart E y) := by
    intro ψ y hy
    have hy' := hU hy
    rw [hcoord] at hy'
    have hp := hw0 _ hy'
    refine Prod.ext ?_ ?_
    · exact (congrArg u (hcoord ψ y)).symm
    · show OpenCone.mk (Real.toNNReal (Real.exp (Real.log _))) (ψ.map _) =
        OpenCone.scale (Real.toNNReal (w (polarCoord (ψ.coneChart E y)))) (ψ.coneChart E y).2
      rw [hcoord, Real.exp_log (mul_pos hp (Real.exp_pos _)), Real.toNNReal_mul hp.le]
      exact (OpenCone.scale_mk _ _ _).symm
  have hlift : ∀ ψ ∈ a.charts, conicallySmoothLevel.SmoothOn ψ.str ψ.str
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (F × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
      (ψ.coneChart E ⁻¹' U) fun y => (v ψ.dim y.1, y.2) := fun ψ hψ => by
    have := (a.isConicallySmoothAtlas_charts.2.1.1 ψ hψ).1
    refine smoothOn_base ψ.str (hS.preimage (hr _).continuous) (hv _) fun y hy => ?_
    have h' := hU hy
    rwa [hcoord] at h'
  have hcont := continuousOn_polarMap (X := X.carrier) hu.continuousOn hw.continuousOn hU
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hcont, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
    along_polar hS hu hw fun x hx => hU hx.1⟩, fun ψ hψ => ?_, fun χ hχ h hh => ?_⟩
  · exact ((smoothOn_coneChart a hψ F univ).comp (hlift ψ hψ) (mapsTo_univ _ _)).congr
      fun y hy => (hkey ψ y hy).symm
  · have hemb := isOpenEmbedding_coneChart χ (a.isOpenEmbedding_map hχ) F
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((hcont.mono inter_subset_left).congr hh)) (fun p hp => ?_) fun ψ hψ => ?_
    · refine χ.apex_notMem_range_coneChart (u (p, 0)) ?_
      simpa using hp.2
    · have hmem : ∀ y ∈ ψ.coneChart E ⁻¹' (U ∩ polarMap u w ⁻¹' range (χ.coneChart F)),
          ψ.coneChart F (v ψ.dim y.1, y.2) ∈ range (χ.coneChart F) :=
        fun y hy => (hkey ψ y hy.1).symm ▸ hy.2
      refine (((smoothOn_coneCoordinates a hψ hχ F (coneCoordinates χ (ψ.coneChart F))
        {w | ψ.coneChart F w ∈ range (χ.coneChart F)}
        fun w hw => eqOn_coneCoordinates χ _ hw).comp
        ((hlift ψ hψ).mono (preimage_mono inter_subset_left)) hmem)).congr
        fun y hy => hemb.injective ?_
      refine (hh hy).trans ((hkey ψ y hy.1).symm.trans ?_)
      exact (eqOn_coneCoordinates χ (ψ.coneChart F) (hmem y hy)).symm

end Topology.Conical

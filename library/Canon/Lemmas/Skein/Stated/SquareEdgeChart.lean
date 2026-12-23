import Canon.Skein.Stated.Basic
import Canon.Lemmas.Skein.Stated.AffineOrientedCharts
import Canon.Lemmas.Skein.Stated.Square
import Canon.Lemmas.Topology.BoundaryEdgeOrder

/-!
# An edge chart of the thickened square

The square `[-1,1]²` with one boundary edge, the middle half of its bottom side run from left to
right, and the cube chart standing on that edge. It is an edge chart for the product orientation
of the thickened square, and the edge runs along its bottom line. Every edge chart of that
orientation at that edge runs along it from left to right.
-/

noncomputable section

open Set unitInterval ThickenedOrientation
open scoped Manifold ContDiff

namespace SquareEdgeChart

attribute [local instance] fact_finrank fact_finrank_thick

/-- The point of parameters `(x, y)` of the chart: `(x/2, (y-1)/2)`. -/
def foot (x y : ℝ) : Square := (clamp (x / 2), clamp ((y - 1) / 2))

/-- The chart `(x, y, z) ↦ ((x/2, (y-1)/2), z)`, retracted onto the thickened square. -/
def chartMap (v : ℝ × ℝ × ℝ) : ThickenedSquare := (foot v.1 v.2.1, clamp v.2.2)

/-- The chart of the cube standing on the middle half of the bottom side. -/
def chart : C(SkeinCube, ThickenedSquare) :=
  ⟨fun p => chartMap p.1, by
    unfold chartMap foot
    exact (((continuous_clamp.comp (by fun_prop)).prodMk
      (continuous_clamp.comp (by fun_prop))).prodMk (continuous_clamp.comp (by fun_prop)))⟩

/-- The three coordinates of a point of the chart. -/
theorem chart_coord (p : SkeinCube) : ((chart p).1.1 : ℝ) = p.1.1 / 2 ∧
    ((chart p).1.2 : ℝ) = (p.1.2.1 - 1) / 2 ∧ ((chart p).2 : ℝ) = p.1.2.2 := by
  have h1 := p.2.1.1
  have h2 := p.2.1.2.1
  have h4 := p.2.2.1
  have h5 := p.2.2.2.1
  simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h4 h5
  exact ⟨coe_clamp ⟨by linarith, by linarith⟩, coe_clamp ⟨by linarith, by linarith⟩,
    coe_clamp ⟨p.2.1.2.2, p.2.2.2.2⟩⟩

/-- The square with the middle half of its bottom side, left to right, as its one edge. -/
def surface : ArcMarkedSurface model Square where
  Edge := Unit
  edge _ := ⟨fun t => foot (2 * (t : ℝ) - 1) (-1), by
    unfold foot
    exact (continuous_clamp.comp (by fun_prop)).prodMk continuous_const⟩
  injective := by
    rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩ h
    have h1 := congrArg (fun q : Square => (q.1 : ℝ)) h
    simp only [ContinuousMap.coe_mk, foot] at h1
    rw [coe_clamp ⟨by linarith [s.2.1], by linarith [s.2.2]⟩,
      coe_clamp ⟨by linarith [t.2.1], by linarith [t.2.2]⟩] at h1
    exact Prod.ext rfl (Subtype.ext (by linarith))
  edge_mem _ t := (mem_boundary _).2 (Or.inl (Or.inl ((coe_clamp
    ⟨by norm_num, by norm_num⟩).trans (by norm_num))))
  finrank_eq := Fact.out
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The edge runs along the bottom line of the chart. -/
theorem chart_bottomEdge (t : I) :
    (chart (SkeinCube.bottomEdge t)).1 = surface.edge () t :=
  rfl

/-- The chart is an embedding. -/
theorem isEmbedding_chart : Topology.IsEmbedding chart := by
  refine (chart.continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
  obtain ⟨hp1, hp2, hp3⟩ := chart_coord p
  obtain ⟨hq1, hq2, hq3⟩ := chart_coord q
  rw [h] at hp1 hp2 hp3
  exact Subtype.ext (Prod.ext (by linarith) (Prod.ext (by linarith) (hp3.symm.trans hq3)))

/-- Its half-size restriction is an oriented cube chart of the thickened square. -/
theorem chart_halfBall_mem :
    chart.comp SkeinCube.halfBall ∈ SkeinCube.orientedCharts squareOrientation := by
  let u : ℝˣ := Units.mk0 (2⁻¹ : ℝ) (by norm_num)
  let D : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.smulLeft u).prodCongr
      ((ContinuousLinearEquiv.smulLeft u).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  let T : ℝ × ℝ × ℝ → ThickenedSquare := fun v => chartMap (v.1 / 2, v.2.1 / 2, v.2.2 / 2)
  have hT : Continuous T := by
    unfold T chartMap foot
    exact (((continuous_clamp.comp (by fun_prop)).prodMk
      (continuous_clamp.comp (by fun_prop))).prodMk (continuous_clamp.comp (by fun_prop)))
  have hdet : 0 < LinearMap.det ((D.toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ) :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    have h : ((D.toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = LinearMap.prodMap ((u : ℝ) • LinearMap.id)
          (LinearMap.prodMap ((u : ℝ) • LinearMap.id) LinearMap.id) :=
      LinearMap.ext fun v => by simp [D, Units.smul_def]
    rw [h, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id]
    norm_num [u, Module.finrank_self]
  have key := ThickHalfPlane.mem_orientedCharts_ofAffineCharts_add squareCoord squareOffset
    squareSign extChartAt_thickenedSquare T hT
    (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2)
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    (fun v hv => by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hv
      simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩)
    ((toE 0, toE (-1 / 2)), toE 0) (D.trans squareIso) ?_
  · rw [show (D.trans squareIso).toLinearEquiv = D.toLinearEquiv.trans squareIso.toLinearEquiv
      from rfl, ← ManifoldOrientation.orientation_map_map,
      (Orientation.map_eq_iff_det_pos _ _ (by simp)).2 hdet] at key
    rw [show chart.comp SkeinCube.halfBall =
      ⟨fun q => T q.1, hT.comp continuous_subtype_val⟩ from ?_]
    · exact key
    ext1 p
    simp only [chart, T, SkeinCube.halfBall, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [div_eq_inv_mul]
  · rintro v ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hz, hz'⟩
    have e : ∀ a : ℝ, toEHalf a = toE (a / 2) := fun a => by
      simp [toEHalf, Units.smul_def, div_eq_inv_mul]
    simp only [squareCoord, T, chartMap, foot, squareIso, D, u, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodAssoc_symm_apply, e,
      ContinuousLinearEquiv.smulLeft_apply_apply, ContinuousLinearEquiv.coe_refl', id_eq,
      Units.smul_def, Units.val_mk0, smul_eq_mul, Prod.mk_add_mk, ← map_add]
    rw [coe_clamp ⟨by linarith, by linarith⟩, coe_clamp ⟨by linarith, by linarith⟩,
      coe_clamp ⟨by linarith, by linarith⟩]
    refine Prod.ext (Prod.ext (congrArg toE ?_) (congrArg toE ?_)) (congrArg toE ?_) <;> ring

/-- The chart is an edge chart at the edge. -/
theorem isEdgeChart :
    surface.IsEdgeChart squareOrientation () chart := by
  refine ⟨isEmbedding_chart, chart_halfBall_mem, fun p q => ⟨(chart_coord p).2.2,
    fun h1 h2 => ?_, ?_, fun h => ?_⟩⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [(chart_coord p).1, (chart_coord q).1, h1]
    · rw [(chart_coord p).2.1, (chart_coord q).2.1, h2]
  · obtain ⟨hp1, hp2, -⟩ := chart_coord p
    have a1 := p.2.1.1
    have a2 := p.2.1.2.1
    have a3 := p.2.2.1
    have a4 := p.2.2.2.1
    simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at a1 a2 a3 a4
    rw [mem_boundary, hp1, hp2]
    refine ⟨?_, fun h => Or.inl (Or.inl (by rw [h]; norm_num))⟩
    rintro ((h | h) | (h | h)) <;> linarith
  · refine ⟨⟨(p.1.1 + 1) / 2, ?_, ?_⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · have := p.2.1.1
      simp only [Prod.fst_neg, Prod.fst_one] at this
      linarith
    · have := p.2.2.1
      simp only [Prod.fst_one] at this
      linarith
    · rw [(chart_coord p).1]
      refine (coe_clamp ⟨?_, ?_⟩).trans ?_
      · have := p.2.1.1
        simp only [Prod.fst_neg, Prod.fst_one] at this
        linarith
      · have := p.2.2.1
        simp only [Prod.fst_one] at this
        linarith
      · ring
    · rw [(chart_coord p).2.1, h]
      exact (coe_clamp ⟨by norm_num, by norm_num⟩).trans rfl

/-- The edge follows the boundary orientation. -/
theorem isPositive_surface : surface.IsPositive squareOrientation := fun _ =>
  ⟨chart, isEmbedding_chart, chart_halfBall_mem,
    fun p q => ⟨(isEdgeChart.2.2 p q).1, (isEdgeChart.2.2 p q).2.1⟩, fun _ => rfl⟩

/-- A real point put back into the cube. -/
def cubeRetract (v : ℝ × ℝ × ℝ) : SkeinCube :=
  ⟨((clamp v.1 : ℝ), (clamp v.2.1 : ℝ), (clamp v.2.2 : ℝ)),
    ⟨⟨(clamp v.1).2.1, (clamp v.2.1).2.1, (clamp v.2.2).2.1⟩,
      ⟨(clamp v.1).2.2, (clamp v.2.1).2.2, (clamp v.2.2).2.2⟩⟩⟩

/-- The retraction of the cube is continuous. -/
theorem continuous_cubeRetract : Continuous cubeRetract := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_subtype_val.comp (continuous_clamp.comp continuous_fst)).prodMk
    (((continuous_subtype_val.comp (continuous_clamp.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_subtype_val.comp (continuous_clamp.comp (continuous_snd.comp continuous_snd)))))

/-- The retraction fixes the cube. -/
theorem cubeRetract_coe (p : SkeinCube) : cubeRetract p.1 = p :=
  Subtype.ext (Prod.ext (coe_clamp ⟨p.2.1.1, p.2.2.1⟩)
    (Prod.ext (coe_clamp ⟨p.2.1.2.1, p.2.2.2.1⟩) (coe_clamp ⟨p.2.1.2.2, p.2.2.2.2⟩)))

/-- The coordinates `(x, y, z)` of the model vector space. -/
def coords : (E1 × E1) × E1 →L[ℝ] ℝ × ℝ × ℝ :=
  (((toE.symm : E1 →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ E1 E1).comp
      (ContinuousLinearMap.fst ℝ (E1 × E1) E1))).prod
    ((((toE.symm : E1 →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ E1 E1).comp
      (ContinuousLinearMap.fst ℝ (E1 × E1) E1)))).prod
      ((toE.symm : E1 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (E1 × E1) E1))))

/-- `coords` on `squareCoord`. -/
theorem coords_squareCoord (w : ThickenedSquare) :
    coords (squareCoord w) = ((w.1.1 : ℝ), (w.1.2 : ℝ), (w.2 : ℝ)) := by
  simp [coords, squareCoord]

/-- **Every edge chart runs along the edge from left to right.** For an edge chart `T` of
`squareOrientation` at the edge, a point further along the bottom line of `T` lies further along
the edge. -/
theorem lt_of_isEdgeChart {T : C(SkeinCube, ThickenedSquare)}
    (hT : surface.IsEdgeChart squareOrientation () T) {p q : SkeinCube}
    (hp : p.1.2.1 = -1) (hq : q.1.2.1 = -1) (hpq : p.1.1 < q.1.1) {s t : I}
    (hs : surface.edge () s = (T p).1) (ht : surface.edge () t = (T q).1) : s < t := by
  obtain ⟨-, U, g, hU, hcube, hsmooth, -, hder, hg⟩ := hT.2.1
  have hgT (v : ℝ × ℝ × ℝ) (hv : v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1) :
      g v = T (cubeRetract ((1 / 2 : ℝ) • v)) := by
    have := hg (⟨v.1, hv.1.1, hv.2.1⟩, ⟨v.2.1, hv.1.2.1, hv.2.2.1⟩,
      ⟨v.2.2, hv.1.2.2, hv.2.2.2⟩)
    refine this.symm.trans ?_
    show T _ = T _
    refine congrArg T ?_
    exact (cubeRetract_coe _).symm.trans rfl
  have hz (p : SkeinCube) : ((T p).2 : ℝ) = p.1.2.2 := (hT.2.2 p p).1
  -- the planar map on the square of parameters
  let P : ℝ × ℝ → Square := fun v => (T (cubeRetract (v.1, v.2, 0))).1
  have hPeq (r : SkeinCube) : P (r.1.1, r.1.2.1) = (T r).1 := by
    refine (hT.2.2 _ r).2.1 ?_ ?_
    · exact coe_clamp ⟨r.2.1.1, r.2.2.1⟩
    · exact coe_clamp ⟨r.2.1.2.1, r.2.2.2.1⟩
  have hPc : Continuous P :=
    continuous_fst.comp (T.continuous.comp (continuous_cubeRetract.comp (by fun_prop)))
  let h : ℝ × ℝ → ℂ := fun v => ((P v).1 : ℝ) + ((P v).2 : ℝ) * Complex.I
  have hre (v : ℝ × ℝ) : (h v).re = ((P v).1 : ℝ) := by simp [h]
  have him (v : ℝ × ℝ) : (h v).im = ((P v).2 : ℝ) := by simp [h]
  have hcont : Continuous h := by
    have a1 : Continuous fun v => ((P v).1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp hPc)
    have a2 : Continuous fun v => ((P v).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp hPc)
    exact (Complex.continuous_ofReal.comp a1).add
      ((Complex.continuous_ofReal.comp a2).mul continuous_const)
  have hcl {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : (clamp a : ℝ) = a := coe_clamp ha
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinj : InjOn h BoundaryEdgeOrder.square := by
    intro v hv w hw e
    have e1 : (T (cubeRetract (v.1, v.2, 0))).1 = (T (cubeRetract (w.1, w.2, 0))).1 :=
      Prod.ext (Subtype.ext (by rw [← hre, ← hre, e])) (Subtype.ext (by rw [← him, ← him, e]))
    have e2 : (T (cubeRetract (v.1, v.2, 0))).2 = (T (cubeRetract (w.1, w.2, 0))).2 :=
      Subtype.ext (by rw [hz, hz]; rfl)
    have e3 := congrArg Subtype.val (hT.1.injective (Prod.ext e1 e2))
    simp only [cubeRetract, Prod.mk.injEq, hcl hv.1, hcl hv.2, hcl hw.1, hcl hw.2] at e3
    exact Prod.ext e3.1 e3.2.1
  have hbot : ∀ x ∈ Icc (-1 : ℝ) 1, (h (x, -1)).im = -1 := by
    intro x hx
    obtain ⟨a, ha⟩ := (hT.2.2 (cubeRetract (x, -1, 0)) (cubeRetract (x, -1, 0))).2.2.2
      (hcl ⟨le_rfl, by norm_num⟩)
    rw [him]
    refine (congrArg (fun w : Square => (w.2 : ℝ)) ha.symm).trans ?_
    exact (coe_clamp ⟨by norm_num, by norm_num⟩).trans (by norm_num)
  have habove : ∀ v ∈ BoundaryEdgeOrder.square, -1 < v.2 → -1 < (h v).im := by
    intro v hv hv2
    rw [him]
    refine lt_of_le_of_ne (P v).2.2.1 fun e => hv2.ne' ?_
    have := (hT.2.2 (cubeRetract (v.1, v.2, 0)) (cubeRetract (v.1, v.2, 0))).2.2.1.1
      ((mem_boundary _).2 (Or.inl (Or.inl e.symm)))
    simpa only [cubeRetract, hcl hv.2] using this
  -- the derivative at the centre
  have hc0 : (0 : ℝ × ℝ × ℝ) ∈ U := by
    exact hcube (⟨0, h0⟩, ⟨0, h0⟩, ⟨0, h0⟩)
  obtain ⟨e, he, heo⟩ := hder 0 hc0
  have hcentre : ((g 0).2 : ℝ) = 0 ∧ (g 0).1 = P (0, 0) := by
    rw [hgT 0 ⟨by norm_num [Prod.le_def], by norm_num [Prod.le_def]⟩, smul_zero]
    refine ⟨?_, rfl⟩
    rw [hz]
    exact hcl h0
  have hint : ((g 0).1.1 : ℝ) < 1 ∧ ((g 0).1.2 : ℝ) < 1 := by
    have hn : (g 0).1 ∉ model.boundary Square := by
      rw [hcentre.2]
      intro hb
      have := (hT.2.2 (cubeRetract (0, 0, 0)) (cubeRetract (0, 0, 0))).2.2.1.1 hb
      rw [show (cubeRetract (0, 0, 0)).1.2.1 = (clamp 0 : ℝ) from rfl, hcl h0] at this
      norm_num at this
    rw [mem_boundary] at hn
    exact ⟨lt_of_le_of_ne (g 0).1.1.2.2 fun e => hn (Or.inr (Or.inr e)),
      lt_of_le_of_ne (g 0).1.2.2.2 fun e => hn (Or.inl (Or.inr e))⟩
  have hsign : squareSign (g 0) = ContinuousLinearEquiv.refl ℝ _ := by
    refine ContinuousLinearEquiv.ext (funext fun w => ?_)
    simp [squareSign, chartSign, hint.1, hint.2, hcentre.1]
  have hfun : (fun y => extChartAt (model.prod (𝓡∂ 1)) (g 0) (g y)) =
      fun y => squareOffset + squareCoord (g y) := by
    funext y
    rw [extChartAt_thickenedSquare, hsign]
    rfl
  have hdiff : DifferentiableAt ℝ (fun y => extChartAt (model.prod (𝓡∂ 1)) (g 0) (g y)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (model.prod (𝓡∂ 1)) ∞ g 0 :=
      hsmooth.contMDiffAt (hU.mem_nhds hc0)
    exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_iff_target.1 h1).2).differentiableAt
      (by simp)
  have hfd : HasFDerivAt (fun y => coords (squareCoord (g y)))
      (coords.comp (e : (ℝ × ℝ × ℝ) →L[ℝ] (E1 × E1) × E1)) 0 := by
    have h1 := hdiff.hasFDerivAt
    rw [← he, hfun] at h1
    have h2 := h1.sub_const squareOffset
    simp only [add_sub_cancel_left] at h2
    exact coords.hasFDerivAt.comp 0 h2
  let L := coords.comp (e : (ℝ × ℝ × ℝ) →L[ℝ] (E1 × E1) × E1)
  have hnear : ∀ᶠ v : ℝ × ℝ × ℝ in nhds 0, v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) one_pos] with v hv
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      abs_lt] at hv
    exact ⟨⟨hv.1.1.le, hv.2.1.1.le, hv.2.2.1.le⟩, ⟨hv.1.2.le, hv.2.1.2.le, hv.2.2.2.le⟩⟩
  -- along the vertical line the planar point is fixed and the height is halved
  have hline : HasDerivAt (fun z : ℝ => coords (squareCoord (g (0, 0, z)))) (L (0, 0, 1)) 0 := by
    have hl : HasDerivAt (fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) (0, 0, 1) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
    exact hfd.comp_hasDerivAt_of_eq 0 hl rfl
  have hline' : HasDerivAt (fun z : ℝ => coords (squareCoord (g (0, 0, z))))
      (0, 0, 1 / 2) 0 := by
    have hl : HasDerivAt (fun z : ℝ => (((P (0, 0)).1 : ℝ), ((P (0, 0)).2 : ℝ), z / 2))
        (0, 0, 1 / 2) 0 :=
      (hasDerivAt_const 0 _).prodMk ((hasDerivAt_const 0 _).prodMk
        ((hasDerivAt_id 0).div_const 2))
    refine hl.congr_of_eventuallyEq ?_
    have ht : Filter.Tendsto (fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) (nhds 0) (nhds 0) :=
      (show Continuous fun z : ℝ => ((0 : ℝ), (0 : ℝ), z) by fun_prop).tendsto' _ _ rfl
    filter_upwards [ht.eventually hnear] with z hz1
    rw [coords_squareCoord, hgT _ hz1]
    have hz2 : z / 2 ∈ Icc (-1 : ℝ) 1 := by
      have := hz1.1.2.2; have := hz1.2.2.2
      simp only [Prod.snd_neg, Prod.snd_one] at *
      exact ⟨by linarith, by linarith⟩
    have e1 : (T (cubeRetract ((1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ), z)))).1 = P (0, 0) :=
      (hT.2.2 _ _).2.1 (by simp [cubeRetract]) (by simp [cubeRetract])
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun w : Square => (w.1 : ℝ)) e1
    · exact congrArg (fun w : Square => (w.2 : ℝ)) e1
    · rw [hz]
      refine (coe_clamp ?_).trans ?_ <;> simp [div_eq_inv_mul] at hz2 ⊢
      exact hz2
  have hvert : L (0, 0, 1) = (0, 0, 1 / 2) := hline.unique hline'
  let M : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := e.trans squareIso.symm
  have hMdet : 0 < LinearMap.det ((M.toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ) :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    refine (Orientation.map_eq_iff_det_pos Canon.Skein.StandardBall.orientation
      M.toLinearEquiv (by simp)).1 ?_
    have hmap : Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.map (Fin 3) squareIso.toLinearEquiv Canon.Skein.StandardBall.orientation := by
      rw [heo]
      show Orientation.reindex ℝ _ _ (Orientation.map _ (squareSign (g 0)).toLinearEquiv
        (Orientation.reindex ℝ _ _ (Orientation.map (Fin 3) squareIso.toLinearEquiv _))) = _
      rw [ThickHalfPlane.orientation_reindex_map,
        ThickHalfPlane.orientation_reindex_reindex_symm, hsign]
      exact ((ManifoldOrientation.orientation_map_map _ _ _).trans (by
        congr 1))
    rw [show M.toLinearEquiv = e.toLinearEquiv.trans squareIso.symm.toLinearEquiv from rfl,
      ← ManifoldOrientation.orientation_map_map, hmap, ManifoldOrientation.orientation_map_map,
      show squareIso.toLinearEquiv.trans squareIso.symm.toLinearEquiv =
        LinearEquiv.refl ℝ (ℝ × ℝ × ℝ) from LinearEquiv.ext fun v => squareIso.symm_apply_apply v,
      Orientation.map_refl]
    rfl
  have hML (v : ℝ × ℝ × ℝ) : M v = (2 : ℝ) • L v := by
    show squareIso.symm (e v) = (2 : ℝ) • coords (e v)
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have e' : ∀ a : ℝ, toEHalf a = toE (a / 2) := fun a => by
      simp [toEHalf, Units.smul_def, div_eq_inv_mul]
    simp [squareIso, coords, e']
  rw [det_of_vertical _ (by show (M (0, 0, 1)).1 = 0; simp [hML, hvert])
    (by show (M (0, 0, 1)).2.1 = 0; simp [hML, hvert])
    (by show (M (0, 0, 1)).2.2 = 1; simp [hML, hvert])] at hMdet
  change 0 < (M (1, 0, 0)).1 * (M (0, 1, 0)).2.1 - (M (1, 0, 0)).2.1 * (M (0, 1, 0)).1 at hMdet
  let J : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
  let K : ℝ × ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (1 : ℂ) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      Complex.I
  have hK (v : ℝ × ℝ × ℝ) : (K v).re = v.1 ∧ (K v).im = v.2.1 := by simp [K]
  have hD : HasFDerivAt h (K.comp (L.comp J)) 0 := by
    refine (K.hasFDerivAt.comp (0 : ℝ × ℝ) (HasFDerivAt.comp (0 : ℝ × ℝ) (f := J)
      (g := fun y => coords (squareCoord (g y))) ((map_zero J).symm ▸ hfd)
      J.hasFDerivAt)).congr_of_eventuallyEq ?_
    have ht : Filter.Tendsto J (nhds 0) (nhds 0) := J.continuous.tendsto' _ _ (map_zero J)
    filter_upwards [ht.eventually hnear] with v hv
    have e1 : (T (cubeRetract ((1 / 2 : ℝ) • J v))).1 = P v :=
      (hT.2.2 _ _).2.1 (by simp [cubeRetract, J]) (by simp [cubeRetract, J])
    refine Complex.ext ?_ ?_
    · rw [hre]
      show _ = (K (coords (squareCoord (g (J v))))).re
      rw [(hK _).1, coords_squareCoord, hgT _ hv, e1]
    · rw [him]
      show _ = (K (coords (squareCoord (g (J v))))).im
      rw [(hK _).2, coords_squareCoord, hgT _ hv, e1]
  have hJ : (J (1, 0) = (2 : ℝ) • (1, 0, 0)) ∧ (J (0, 1) = (2 : ℝ) • (0, 1, 0)) := by
    constructor <;> simp [J]
  have hdet : 0 < ((K.comp (L.comp J)) (1, 0)).re * ((K.comp (L.comp J)) (0, 1)).im -
      ((K.comp (L.comp J)) (1, 0)).im * ((K.comp (L.comp J)) (0, 1)).re := by
    simp only [ContinuousLinearMap.comp_apply, hJ.1, hJ.2, map_smul L, ← hML]
    rwa [(hK _).1, (hK _).1, (hK _).2, (hK _).2]
  have key := BoundaryEdgeOrder.re_lt_re h _ hcont.continuousOn hinj hD hdet hbot habove
    (x := p.1.1) (x' := q.1.1) ⟨p.2.1.1, p.2.2.1⟩ ⟨q.2.1.1, q.2.2.1⟩ hpq
  have ep : P (p.1.1, -1) = surface.edge () s :=
    (congrArg (fun a => P (p.1.1, a)) hp.symm).trans ((hPeq p).trans hs.symm)
  have eq' : P (q.1.1, -1) = surface.edge () t :=
    (congrArg (fun a => P (q.1.1, a)) hq.symm).trans ((hPeq q).trans ht.symm)
  rw [hre, hre, ep, eq'] at key
  change (clamp ((2 * (s : ℝ) - 1) / 2) : ℝ) < (clamp ((2 * (t : ℝ) - 1) / 2) : ℝ) at key
  rw [hcl ⟨by linarith [s.2.1], by linarith [s.2.2]⟩,
    hcl ⟨by linarith [t.2.1], by linarith [t.2.2]⟩] at key
  exact show (s : ℝ) < t by linarith

end SquareEdgeChart

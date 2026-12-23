import Canon.Models.AnnulusTwist.Raw
import Canon.Models.AnnulusTwist.Pieces
import Canon.Models.AnnulusTwist.CircleSign
import Canon.Skein.Surface.ThickenedOrientation

noncomputable section

namespace AnnulusTwist.Orientation

open AnnulusTwist AnnulusTwist.CircleSign
open Set Filter Topology
open scoped Manifold ContDiff

/-- The model vector space `(ℝ¹ × ℝ¹) × ℝ¹` of the thickened annulus. -/
abbrev EA : Type := (E1 × E1) × E1

/-- The thickened annulus `(Circle × [-1, 1]) × [-1, 1]`. -/
abbrev ThickAnnulus : Type := F × Icc (-1 : ℝ) 1

section Prod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N]

/-- The derivative of the extended chart of a product, at a point of the sources of both factor
charts, is the product of the derivatives of the factor charts. -/
theorem mfderiv_extChartAt_prod (p q : M × N) (hq1 : q.1 ∈ (chartAt H p.1).source)
    (hq2 : q.2 ∈ (chartAt H' p.2).source) :
    mfderiv (I.prod I') 𝓘(ℝ, E × E') (extChartAt (I.prod I') p) q =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) q.1).prodMap
        (mfderiv I' 𝓘(ℝ, E') (extChartAt I' p.2) q.2) := by
  have hf : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p.1) q.1 :=
    mdifferentiableAt_extChartAt hq1
  have hg : MDifferentiableAt I' 𝓘(ℝ, E') (extChartAt I' p.2) q.2 :=
    mdifferentiableAt_extChartAt hq2
  have hq' : q ∈ (chartAt (ModelProd H H') p).source := by
    rw [prodChartedSpace_chartAt]
    exact ⟨hq1, hq2⟩
  have hF : MDifferentiableAt (I.prod I') 𝓘(ℝ, E × E') (extChartAt (I.prod I') p) q :=
    mdifferentiableAt_extChartAt hq'
  have he1 : ⇑(ContinuousLinearMap.fst ℝ E E') ∘ (extChartAt (I.prod I') p : M × N → E × E') =
      (extChartAt I p.1) ∘ Prod.fst := by
    rw [extChartAt_prod]
    rfl
  have he2 : ⇑(ContinuousLinearMap.snd ℝ E E') ∘ (extChartAt (I.prod I') p : M × N → E × E') =
      (extChartAt I' p.2) ∘ Prod.snd := by
    rw [extChartAt_prod]
    rfl
  have h1 := mfderiv_comp q (ContinuousLinearMap.fst ℝ E E').mdifferentiableAt hF
  have h2 := mfderiv_comp q (ContinuousLinearMap.snd ℝ E E').mdifferentiableAt hF
  have h1' := mfderiv_comp q hf (mdifferentiableAt_fst (I := I) (I' := I'))
  have h2' := mfderiv_comp q hg (mdifferentiableAt_snd (I := I) (I' := I'))
  rw [ContinuousLinearMap.mfderiv_eq] at h1 h2
  have hA : (ContinuousLinearMap.fst ℝ E E').comp
      (mfderiv (I.prod I') 𝓘(ℝ, E × E') (extChartAt (I.prod I') p) q) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) q.1).comp (ContinuousLinearMap.fst ℝ E E') := by
    refine h1.symm.trans ?_
    rw [he1]
    refine h1'.trans ?_
    rw [mfderiv_fst]
    rfl
  have hB : (ContinuousLinearMap.snd ℝ E E').comp
      (mfderiv (I.prod I') 𝓘(ℝ, E × E') (extChartAt (I.prod I') p) q) =
      (mfderiv I' 𝓘(ℝ, E') (extChartAt I' p.2) q.2).comp (ContinuousLinearMap.snd ℝ E E') := by
    refine h2.symm.trans ?_
    rw [he2]
    refine h2'.trans ?_
    rw [mfderiv_snd]
    rfl
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · exact DFunLike.congr_fun hA v
  · exact DFunLike.congr_fun hB v

end Prod

/-- The derivative of the extended chart of `[-1, 1]` at `a`, at a point `b` of its source, is
the linear part of the chart at `a` after the inverse of the linear part of the chart at `b`. -/
theorem mfderiv_extChartAt_Icc (a b : Icc (-1 : ℝ) 1)
    (hb : b ∈ (chartAt (EuclideanHalfSpace 1) a).source) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, E1) (extChartAt (𝓡∂ 1) a) b =
      (((ThickenedOrientation.chartSign b).symm.trans (ThickenedOrientation.chartSign a) :
        E1 ≃L[ℝ] E1) : E1 →L[ℝ] E1) :=
  (ManifoldOrientation.hasMFDerivAt_extChartAt_of_affine
    (fun z : Icc (-1 : ℝ) 1 => ThickenedOrientation.toE z)
    (ThickenedOrientation.toE 1) ThickenedOrientation.chartSign
    (fun x z => ThickenedOrientation.extChartAt_Icc x z) a b hb).mfderiv

/-- The linear parts of the charts of the two interval factors at `p`, with the identity on the
circle factor. -/
def intervalSign (p : ThickAnnulus) : EA ≃L[ℝ] EA :=
  ((ContinuousLinearEquiv.refl ℝ E1).prodCongr (ThickenedOrientation.chartSign p.1.2)).prodCongr
    (ThickenedOrientation.chartSign p.2)

/-- The derivative of the chart of the circle factor, with the identity on the two interval
factors. -/
def circleBlock (A : E1 →L[ℝ] E1) : EA →L[ℝ] EA :=
  (A.prodMap (ContinuousLinearMap.id ℝ E1)).prodMap (ContinuousLinearMap.id ℝ E1)

/-- The derivative of the extended chart of the thickened annulus at `p`, at a point `q` of the
sources of the three factor charts: the derivative of the chart of the circle, conjugated by the
linear parts of the interval charts at `p` and at `q`. -/
theorem mfderiv_extChartAt_annulus (p q : ThickAnnulus)
    (h1 : q.1.1 ∈ (chartAt E1 p.1.1).source)
    (h2 : q.1.2 ∈ (chartAt (EuclideanHalfSpace 1) p.1.2).source)
    (h3 : q.2 ∈ (chartAt (EuclideanHalfSpace 1) p.2).source) :
    mfderiv (model.prod (𝓡∂ 1)) 𝓘(ℝ, EA) (extChartAt (model.prod (𝓡∂ 1)) p) q =
      ((intervalSign p : EA →L[ℝ] EA).comp (circleBlock (circleChartD p.1.1 q.1.1))).comp
        ((intervalSign q).symm : EA →L[ℝ] EA) := by
  have h12 : q.1 ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      p.1).source := by
    rw [prodChartedSpace_chartAt]
    exact ⟨h1, h2⟩
  rw [mfderiv_extChartAt_prod p q h12 h3, mfderiv_extChartAt_prod p.1 q.1 h1 h2,
    mfderiv_extChartAt_Icc _ _ h2, mfderiv_extChartAt_Icc _ _ h3]
  rfl

/-- The determinant of the block of `A` on the circle factor is the value of `A` on `e₁`. -/
theorem det_circleBlock (A : E1 →L[ℝ] E1) :
    LinearMap.det ((circleBlock A : EA →L[ℝ] EA) : EA →ₗ[ℝ] EA) = A e1 0 := by
  have hA : A = A e1 0 • ContinuousLinearMap.id ℝ E1 := by
    ext1 v
    conv_lhs => rw [eq_smul_e1 v, map_smul]
    rw [eq_smul_e1 (A e1)]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    conv_rhs => rw [eq_smul_e1 v]
    rw [smul_smul, smul_smul, mul_comm]
    simp only [e1, Fin.isValue, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  have h : ((circleBlock A : EA →L[ℝ] EA) : EA →ₗ[ℝ] EA) =
      LinearMap.prodMap (LinearMap.prodMap (A e1 0 • LinearMap.id) LinearMap.id)
        LinearMap.id := by
    unfold circleBlock
    conv_lhs => rw [hA]
    rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id]
  simp only [Fin.isValue, finrank_euclideanSpace, Fintype.card_unique, pow_one, mul_one]

/-- The standard orientation of `(ℝ¹ × ℝ¹) × ℝ¹`: the image of the standard orientation of `ℝ³`
under `(x, y, z) ↦ ((x/2, y/2), z/2)`, indexed by `Fin (finrank ℝ EA)`. -/
def stdOrientation : Orientation ℝ EA (Fin (Module.finrank ℝ EA)) :=
  Orientation.reindex ℝ EA (finCongr ThickenedOrientation.finrank_thickenedSquare).symm
    (Orientation.map (Fin 3) ThickenedOrientation.squareIso.toLinearEquiv
      Canon.Skein.StandardBall.orientation)

/-- The standard orientation of the model space where the sign number of the circle at `x` is
positive, its opposite where it is negative. -/
def circleOrient (x : Circle) : Orientation ℝ EA (Fin (Module.finrank ℝ EA)) := by
  classical
  exact if 0 < circleSign x then stdOrientation else -stdOrientation

/-- The value of the orientation of the thickened annulus at `p`, read in the chart at `p`:
`circleOrient p.1.1` carried by the linear parts of the interval charts at `p`. -/
def oFun (p : ThickAnnulus) : Orientation ℝ EA (Fin (Module.finrank ℝ EA)) :=
  Orientation.map _ (intervalSign p).toLinearEquiv (circleOrient p.1.1)

/-- Two bases of opposite orientations have a negative determinant, one in the other. -/
theorem det_neg_of_orientation_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b b' : Module.Basis ι ℝ EA) (h : b.orientation = -b'.orientation) : b.det b' < 0 := by
  rcases lt_trichotomy (b.det b') 0 with hlt | heq | hgt
  · exact hlt
  · exact absurd heq (b.isUnit_det b').ne_zero
  · have h' := (b.orientation_eq_iff_det_pos b').2 hgt
    rw [h'] at h
    exact absurd h (Module.Ray.ne_neg_self _)

/-- A basis whose orientation is `oFun p`, carried back by the linear parts of the interval
charts at `p`, has orientation `circleOrient p.1.1`. -/
theorem orientation_map_symm (p : ThickAnnulus) (b : Module.Basis (Fin (Module.finrank ℝ EA)) ℝ EA)
    (hb : b.orientation = oFun p) :
    (b.map (intervalSign p).toLinearEquiv.symm).orientation = circleOrient p.1.1 := by
  rw [Module.Basis.orientation_map, hb, oFun, ← Orientation.map_symm]
  exact Equiv.symm_apply_apply _ _

/-- The determinant of the block-diagonal derivative against two bases, read after the interval
signs are carried back. -/
theorem det_conj (p q : ThickAnnulus) (A : E1 →L[ℝ] E1)
    (b b' : Module.Basis (Fin (Module.finrank ℝ EA)) ℝ EA) :
    (b.det fun i => (((intervalSign p : EA →L[ℝ] EA).comp (circleBlock A)).comp
        ((intervalSign q).symm : EA →L[ℝ] EA)) (b' i)) =
      A e1 0 * (b.map (intervalSign p).toLinearEquiv.symm).det
        (b'.map (intervalSign q).toLinearEquiv.symm) := by
  rw [Module.Basis.det_map, ← det_circleBlock A, ← Module.Basis.det_comp]
  congr 1

/-- The condition `ManifoldOrientation.eventually_det_pos` for `oFun`. -/
theorem oFun_eventually (p : ThickAnnulus) : ∀ᶠ q in 𝓝 p,
    ∀ b b' : Module.Basis (Fin (Module.finrank ℝ EA)) ℝ EA,
      b.orientation = oFun p → b'.orientation = oFun q →
        0 < b.det fun i ↦ mfderiv (model.prod (𝓡∂ 1)) 𝓘(ℝ, EA)
          (extChartAt (model.prod (𝓡∂ 1)) p) q (b' i) := by
  set cp := circleSign p.1.1 with hcp
  have hcp0 : cp ≠ 0 := circleSign_ne_zero p.1.1
  have hcont : ContinuousAt
      (fun q : ThickAnnulus ↦ circleEta p.1.1 (extChartAt (𝓡 1) p.1.1 q.1.1) * cp) p :=
    (((continuous_circleEta p.1.1).continuousAt).comp
      (ContinuousAt.comp (x := p) (continuousAt_extChartAt p.1.1)
        (by fun_prop : Continuous fun q : ThickAnnulus => q.1.1).continuousAt)).mul
      continuousAt_const
  have hval : circleEta p.1.1 (extChartAt (𝓡 1) p.1.1 p.1.1) * cp = cp * cp := by
    rw [← circleSign_eq_eta]
  have hev : ∀ᶠ q in 𝓝 p, 0 < circleEta p.1.1 (extChartAt (𝓡 1) p.1.1 q.1.1) * cp :=
    hcont.eventually_mem (Ioi_mem_nhds (by rw [hval]; exact mul_self_pos.2 hcp0))
  have hs1 : ∀ᶠ q in 𝓝 p, q.1.1 ∈ (chartAt E1 p.1.1).source :=
    (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((chartAt E1 p.1.1).open_source.mem_nhds (mem_chart_source E1 p.1.1))
  have hs2 : ∀ᶠ q in 𝓝 p, q.1.2 ∈ (chartAt (EuclideanHalfSpace 1) p.1.2).source :=
    (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace 1) p.1.2).open_source.mem_nhds
        (mem_chart_source (EuclideanHalfSpace 1) p.1.2))
  have hs3 : ∀ᶠ q in 𝓝 p, q.2 ∈ (chartAt (EuclideanHalfSpace 1) p.2).source :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace 1) p.2).open_source.mem_nhds
        (mem_chart_source (EuclideanHalfSpace 1) p.2))
  filter_upwards [hev, hs1, hs2, hs3] with q hq hq1 hq2 hq3 b b' hb hb'
  rw [mfderiv_extChartAt_annulus p q hq1 hq2 hq3]
  show 0 < b.det fun i => (((intervalSign p : EA →L[ℝ] EA).comp
    (circleBlock (circleChartD p.1.1 q.1.1))).comp ((intervalSign q).symm : EA →L[ℝ] EA)) (b' i)
  rw [det_conj]
  have hc := orientation_map_symm p b hb
  have hc' := orientation_map_symm q b' hb'
  set c := b.map (intervalSign p).toLinearEquiv.symm
  set c' := b'.map (intervalSign q).toLinearEquiv.symm
  have hcq := circleSign_chain p.1.1 q.1.1 hq1
  set d := circleChartD p.1.1 q.1.1 e1 0
  set η := circleEta p.1.1 (extChartAt (𝓡 1) p.1.1 q.1.1)
  set cq := circleSign q.1.1 with hcq'
  have hcq0 : cq ≠ 0 := circleSign_ne_zero q.1.1
  unfold circleOrient at hc hc'
  rcases lt_or_gt_of_ne hcp0 with hp | hp <;> rcases lt_or_gt_of_ne hcq0 with hq' | hq'
  · rw [if_neg (not_lt.2 hp.le)] at hc
    rw [if_neg (not_lt.2 hq'.le)] at hc'
    have hdet := (c.orientation_eq_iff_det_pos c').1 (hc.trans hc'.symm)
    have hη : η < 0 := by nlinarith
    have hd : 0 < d := by nlinarith
    exact mul_pos hd hdet
  · rw [if_neg (not_lt.2 hp.le)] at hc
    rw [if_pos hq'] at hc'
    have hdet := det_neg_of_orientation_eq_neg c c' (by rw [hc, hc'])
    have hη : η < 0 := by nlinarith
    have hd : d < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hd hdet
  · rw [if_pos hp] at hc
    rw [if_neg (not_lt.2 hq'.le)] at hc'
    have hdet := det_neg_of_orientation_eq_neg c c'
      (by rw [hc, hc']; exact (neg_neg stdOrientation).symm)
    have hη : 0 < η := by nlinarith
    have hd : d < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hd hdet
  · rw [if_pos hp] at hc
    rw [if_pos hq'] at hc'
    have hdet := (c.orientation_eq_iff_det_pos c').1 (hc.trans hc'.symm)
    have hη : 0 < η := by nlinarith
    have hd : 0 < d := by nlinarith
    exact mul_pos hd hdet

/-- **The orientation of the thickened annulus** `(Circle × [-1, 1]) × [-1, 1]`: the product, in
the order of the type, of the counter-clockwise orientation of the circle and the standard
orientations of the two intervals. Read in the chart at `p` it is `oFun p`: the standard
orientation of `(ℝ¹ × ℝ¹) × ℝ¹`, reversed where the sign number of the chart of the circle is
negative, carried by the linear parts `±1` of the two interval charts. -/
def annulusOrientation : ManifoldOrientation (model.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1) where
  toFun := oFun
  eventually_det_pos := oFun_eventually

/-- The thickened annulus is not empty. -/
instance nonempty_thickAnnulus : Nonempty ThickAnnulus :=
  ⟨((1 : Circle), ⟨0, by norm_num, by norm_num⟩), ⟨0, by norm_num, by norm_num⟩⟩

theorem orientation_holds : AnnulusTwist.owed_orientation :=
  ⟨annulusOrientation, SkeinCube.orientedCharts_nonempty annulusOrientation⟩

/-- The open box `(-2, 2)³`, on which the cube chart is given. -/
def annulusBox : Set (ℝ × ℝ × ℝ) := Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2

/-- The box `(-2, 2)³` is open. -/
theorem isOpen_annulusBox : IsOpen annulusBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The cube `[-1, 1]³` lies in the box `(-2, 2)³`. -/
theorem cube_subset_annulusBox : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ annulusBox := by
  intro p hp
  obtain ⟨⟨lx, ly, lz⟩, ux, uy, uz⟩ := hp
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at lx ly lz ux uy uz
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- On `(-2, 2)` the retraction onto `[-1, 1]` does nothing to `t / 2`. -/
theorem clamp_half_coe (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
    (ThickenedOrientation.clamp (t / 2) : ℝ) = t / 2 := by
  rw [ThickenedOrientation.clamp, Set.coe_projIcc, min_eq_right (by linarith [ht.2]),
    max_eq_right (by linarith [ht.1])]

/-- The coordinate map `ℝ ≃ ℝ¹` sends `x` to `x e₁`. -/
theorem toE_eq_smul (x : ℝ) : ThickenedOrientation.toE x = x • e1 := by
  ext i
  fin_cases i
  simp [ThickenedOrientation.toE, e1]

/-- Halving into `ℝ¹`: `toEHalf t = toE (t / 2)`. -/
theorem toEHalf_eq (t : ℝ) : ThickenedOrientation.toEHalf t = ThickenedOrientation.toE (t / 2) := by
  simp [ThickenedOrientation.toEHalf, Units.smul_def, div_eq_inv_mul]

/-- At a point other than the right end the chart of `[-1, 1]` has linear part the identity. -/
theorem chartSign_of_lt (a : Icc (-1 : ℝ) 1) (h : (a : ℝ) < 1) :
    ThickenedOrientation.chartSign a = ContinuousLinearEquiv.refl ℝ E1 := by
  simp [ThickenedOrientation.chartSign, h]

/-- The map `(x, y, z) ↦ ((e^{ix/4}, y/2), z/2)` of `ℝ³` to the thickened annulus, the two
heights retracted onto `[-1, 1]` (no retraction happens on the box `(-2, 2)³`). -/
def annulusMap (y : ℝ × ℝ × ℝ) : ThickAnnulus :=
  ((Circle.exp (y.1 / 4), ThickenedOrientation.clamp (y.2.1 / 2)),
    ThickenedOrientation.clamp (y.2.2 / 2))

/-- `annulusMap` is continuous. -/
theorem continuous_annulusMap : Continuous annulusMap := by
  unfold annulusMap
  have hangle : Continuous fun y : ℝ × ℝ × ℝ => y.1 / 4 := by fun_prop
  have hwidth : Continuous fun y : ℝ × ℝ × ℝ => y.2.1 / 2 := by fun_prop
  have hheight : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 / 2 := by fun_prop
  exact ((Circle.exp.continuous.comp hangle).prodMk
    (ThickenedOrientation.continuous_clamp.comp hwidth)).prodMk
    (ThickenedOrientation.continuous_clamp.comp hheight)

/-- The cube chart `(x, y, z) ↦ ((e^{ix/4}, y/2), z/2)` of the thickened annulus: the cube
`[-1, 1]³` onto an arc of angle `1/2` of the circle times the half-size square of heights. -/
def annulusChart : C(SkeinCube, AnnulusTwist.F × Icc (-1 : ℝ) 1) :=
  ⟨fun q => annulusMap q.1, continuous_annulusMap.comp continuous_subtype_val⟩

/-- The halved height `t ↦ t / 2`, retracted onto `[-1, 1]`, is smooth at every `t ∈ (-2, 2)`
as a map into the interval. -/
theorem contMDiffAt_clampHalf {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun s : ℝ => ThickenedOrientation.clamp (s / 2)) t := by
  rw [contMDiffAt_iff_target]
  refine ⟨(ThickenedOrientation.continuous_clamp.comp
    (continuous_id.div_const 2)).continuousAt, ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E1) ∞ (fun s : ℝ => ThickenedOrientation.toE 1 +
      ThickenedOrientation.chartSign (ThickenedOrientation.clamp (t / 2))
        (ThickenedOrientation.toE (s / 2))) t := by
    rw [contMDiffAt_iff_contDiffAt]
    exact (contDiff_const.add ((ThickenedOrientation.chartSign _).contDiff.comp
      (ThickenedOrientation.toE.contDiff.comp (contDiff_id.div_const 2)))).contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  simp only [Function.comp_apply, ThickenedOrientation.extChartAt_Icc]
  rw [clamp_half_coe s hs]

/-- The determinant of `diag (c, 1, 1)` on `ℝ³` is `c`. -/
theorem det_diag (c : ℝ) (hc : c ≠ 0) :
    LinearMap.det ((((LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))).toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) = c := by
  have h : ((((LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))).toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) = LinearMap.prodMap (c • LinearMap.id) LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
  simp only [Module.finrank_self, pow_one, mul_one]

/-- **The cube chart is an oriented cube chart** of `annulusOrientation`: on the box `(-2, 2)³`
the map `annulusMap` is smooth and injective, and its derivative carries the standard
orientation of `ℝ³` to the orientation (the velocity of `t ↦ e^{it}` in the chart of the circle
and the sign number of the circle have the same sign). -/
theorem annulusChart_mem : annulusChart ∈ SkeinCube.orientedCharts annulusOrientation := by
  refine ⟨inferInstance, annulusBox, annulusMap, isOpen_annulusBox,
    fun q => cube_subset_annulusBox (SkeinCube.ofStandardBall q).2, ?_, ?_, ?_, fun q => rfl⟩
  ·
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 1) ∞
        (fun y : ℝ × ℝ × ℝ => Circle.exp (y.1 / 4)) p :=
      (contMDiff_circleExp.comp (contDiff_fst.div_const (4 : ℝ)).contMDiff).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun y : ℝ × ℝ × ℝ => ThickenedOrientation.clamp (y.2.1 / 2)) p :=
      ContMDiffAt.comp (f := fun y : ℝ × ℝ × ℝ => y.2.1) p (contMDiffAt_clampHalf hp.2.1)
        (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun y : ℝ × ℝ × ℝ => ThickenedOrientation.clamp (y.2.2 / 2)) p :=
      ContMDiffAt.comp (f := fun y : ℝ × ℝ × ℝ => y.2.2) p (contMDiffAt_clampHalf hp.2.2)
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
    exact (h1.prodMk h2).prodMk h3
  ·
    rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' h
    simp only [annulusMap, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hA := ha.1
    have hA' := ha'.1
    simp only [Set.mem_Ioo] at hA hA'
    have hm0 : m = 0 := by
      have hpi := Real.two_le_pi
      rcases lt_trichotomy m 0 with hlt | heq | hgt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · exact heq
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        nlinarith
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    have e2 := congrArg Subtype.val h2
    have e3 := congrArg Subtype.val h3
    rw [clamp_half_coe b ha.2.1, clamp_half_coe b' ha'.2.1] at e2
    rw [clamp_half_coe c ha.2.2, clamp_half_coe c' ha'.2.2] at e3
    have : a = a' := by linarith
    exact Prod.ext this (Prod.ext (by linarith) (by linarith))
  ·
    intro p hp
    set t := p.1 / 4 with ht
    set cs := circleSign (Circle.exp t) with hcs
    set a := circleVelocity t 0 with ha
    have hac : a * cs = 1 := velocity_mul_circleSign t
    have ha0 : a / 2 ≠ 0 := by
      intro h0
      have : a = 0 := by linarith
      rw [this, zero_mul] at hac
      exact zero_ne_one hac
    set diag : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
      (LinearEquiv.smulOfNeZero ℝ ℝ (a / 2) ha0).toContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) with hdiag
    have hlt2 : ((ThickenedOrientation.clamp (p.2.1 / 2) : Icc (-1 : ℝ) 1) : ℝ) < 1 := by
      rw [clamp_half_coe _ hp.2.1]
      linarith [hp.2.1.2]
    have hlt3 : ((ThickenedOrientation.clamp (p.2.2 / 2) : Icc (-1 : ℝ) 1) : ℝ) < 1 := by
      rw [clamp_half_coe _ hp.2.2]
      linarith [hp.2.2.2]
    refine ⟨diag.trans ThickenedOrientation.squareIso, ?_, ?_⟩
    · have hfun : (fun y : ℝ × ℝ × ℝ => extChartAt (model.prod (𝓡∂ 1)) (annulusMap p)
          (annulusMap y)) =ᶠ[𝓝 p] fun y => ((extChartAt (𝓡 1) (Circle.exp t) (Circle.exp (y.1 / 4)),
            ThickenedOrientation.toE 1 + ThickenedOrientation.toEHalf y.2.1),
            ThickenedOrientation.toE 1 + ThickenedOrientation.toEHalf y.2.2) := by
        filter_upwards [isOpen_annulusBox.mem_nhds hp] with y hy
        simp only [annulusMap, ThickenedOrientation.extChartAt_Icc, extChartAt_prod,
          PartialEquiv.prod_coe]
        rw [chartSign_of_lt _ hlt2, chartSign_of_lt _ hlt3, clamp_half_coe _ hy.2.1,
          clamp_half_coe _ hy.2.2, toEHalf_eq, toEHalf_eq]
        rfl
      have hq : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.1 / 4)
          ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := by
        have := ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
          smul_eq_mul]
        ring
      have hφ := (hasFDerivAt_extChartAt_exp t).comp p hq
      have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => ThickenedOrientation.toE 1 +
          ThickenedOrientation.toEHalf y.2.1)
          ((ThickenedOrientation.toEHalf : ℝ →L[ℝ] E1).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
        (((ThickenedOrientation.toEHalf : ℝ →L[ℝ] E1).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt).const_add _
      have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => ThickenedOrientation.toE 1 +
          ThickenedOrientation.toEHalf y.2.2)
          ((ThickenedOrientation.toEHalf : ℝ →L[ℝ] E1).comp
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
        (((ThickenedOrientation.toEHalf : ℝ →L[ℝ] E1).comp
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt).const_add _
      have hD : HasFDerivAt (fun y : ℝ × ℝ × ℝ =>
          ((extChartAt (𝓡 1) (Circle.exp t) (Circle.exp (y.1 / 4)),
            ThickenedOrientation.toE 1 + ThickenedOrientation.toEHalf y.2.1),
            ThickenedOrientation.toE 1 + ThickenedOrientation.toEHalf y.2.2)) _ p :=
        (hφ.prodMk h2).prodMk h3
      rw [hfun.fderiv_eq, hD.fderiv]
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext (Prod.ext ?_ rfl) rfl
      show ThickenedOrientation.toEHalf (a / 2 * v.1) = (1 / 4 * v.1) • circleVelocity t
      rw [toEHalf_eq, toE_eq_smul, eq_smul_e1 (circleVelocity t), smul_smul, ← ha]
      congr 1
      ring
    · have hI : (intervalSign (annulusMap p)).toLinearEquiv = LinearEquiv.refl ℝ EA := by
        refine LinearEquiv.ext fun v => ?_
        simp only [intervalSign, annulusMap]
        rw [chartSign_of_lt _ hlt2, chartSign_of_lt _ hlt3]
        rfl
      have hstd : Orientation.reindex ℝ EA (finCongr (Fact.out : Module.finrank ℝ EA = 3))
          stdOrientation = Orientation.map (Fin 3)
            ThickenedOrientation.squareIso.toLinearEquiv Canon.Skein.StandardBall.orientation :=
        (Orientation.reindex ℝ EA
          (finCongr ThickenedOrientation.finrank_thickenedSquare)).apply_symm_apply _
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
        simp only [Fintype.card_fin, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
      have hmap : (diag.trans ThickenedOrientation.squareIso).toLinearEquiv =
          diag.toLinearEquiv.trans ThickenedOrientation.squareIso.toLinearEquiv := rfl
      rw [hmap, ← ManifoldOrientation.orientation_map_map]
      change _ = Orientation.reindex ℝ EA _ (oFun (annulusMap p))
      rw [oFun, hI, Orientation.map_refl, Equiv.refl_apply]
      change _ = Orientation.reindex ℝ EA _ (circleOrient (Circle.exp t))
      unfold circleOrient
      rcases lt_or_gt_of_ne (circleSign_ne_zero (Circle.exp t)) with hneg | hpos
      · have han : a / 2 < 0 := by nlinarith
        rw [if_neg (not_lt.2 hneg.le)]
        have hd : Orientation.map (Fin 3) diag.toLinearEquiv Canon.Skein.StandardBall.orientation =
            -Canon.Skein.StandardBall.orientation :=
          (Orientation.map_eq_neg_iff_det_neg _ _ hcard).2 (by rw [det_diag]; exact han)
        rw [hd, Orientation.map_neg, ← hstd]
        exact (Module.Ray.map_neg _ _).symm
      · have hap : 0 < a / 2 := by nlinarith
        rw [if_pos hpos]
        have hd : Orientation.map (Fin 3) diag.toLinearEquiv Canon.Skein.StandardBall.orientation =
            Canon.Skein.StandardBall.orientation :=
          (Orientation.map_eq_iff_det_pos _ _ hcard).2 (by rw [det_diag]; exact hap)
        rw [hd, ← hstd]

end AnnulusTwist.Orientation

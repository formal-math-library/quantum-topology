import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Canon.Models.MobiusBand
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The open Möbius band as a surface with corners, without orientation sign

The open Möbius band, charted on the quadrant `ℝ²_{≥0}` by its strip charts followed by
`(t, y) ↦ (exp t, exp y)`. It is a Hausdorff paracompact smooth surface whose changes of charts
reverse the orientation on one of the two pieces of an overlap, so it carries no orientation sign
in the sense of `OrientedMfldCorners`.
-/

open Set Topology Filter
open scoped ContDiff Manifold

noncomputable section

namespace Canon.Models.MobiusBandCorners

open Canon.Models.MobiusBand

/-- The plane `ℝ²`, the model vector space of the quadrant. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The model with corners of the quadrant. -/
abbrev quadrantModel : ModelWithCorners ℝ Plane (EuclideanQuadrant 2) :=
  modelWithCornersEuclideanQuadrant 2

/-- `(t, y) ↦ (exp t, exp y)`, a point of the plane. -/
def expVec (p : ℝ × ℝ) : Plane := WithLp.toLp 2 ![Real.exp p.1, Real.exp p.2]

/-- `(t, y) ↦ (exp t, exp y)`, a chart of the plane onto the open quadrant. -/
def expPair : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanQuadrant 2) where
  toFun p := ⟨expVec p, fun i => by fin_cases i <;> exact (Real.exp_pos _).le⟩
  invFun x := (Real.log (x.1 0), Real.log (x.1 1))
  source := univ
  target := {x | 0 < x.1 0 ∧ 0 < x.1 1}
  map_source' p _ := ⟨Real.exp_pos _, Real.exp_pos _⟩
  map_target' _ _ := trivial
  left_inv' p _ := Prod.ext (Real.log_exp _) (Real.log_exp _)
  right_inv' x hx := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact Real.exp_log hx.1
    · exact Real.exp_log hx.2
  open_source := isOpen_univ
  open_target :=
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))
  continuousOn_toFun := by
    refine (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _).continuousOn
    fin_cases i
    · exact Real.continuous_exp.comp continuous_fst
    · exact Real.continuous_exp.comp continuous_snd
  continuousOn_invFun := by
    refine ContinuousOn.prodMk (Real.continuousOn_log.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn
      fun x hx => hx.1.ne') (Real.continuousOn_log.comp
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousOn
      fun x hx => hx.2.ne')

/-- The chart of the band on the strip at `a`, read in the open quadrant. -/
def qchart (a : ℝ) : OpenPartialHomeomorph Band (EuclideanQuadrant 2) :=
  (chart a).trans expPair

/-- The domain of the chart at `a` is the image of the strip at `a`. -/
theorem qchart_source (a : ℝ) : (qchart a).source = mk '' strip a := by
  change (chart a).source ∩ chart a ⁻¹' univ = _
  rw [preimage_univ, inter_univ]
  rfl

/-- The Möbius band is charted on the quadrant. -/
instance chartedSpace : ChartedSpace (EuclideanQuadrant 2) Band where
  atlas := range qchart
  chartAt q := qchart (Quotient.out q).1
  mem_chart_source q := by
    rw [qchart_source]
    exact ⟨Quotient.out q, ⟨⟨by linarith, by linarith⟩, trivial⟩, Quotient.out_eq q⟩
  chart_mem_atlas q := mem_range_self _

/-- Two points of the band lie in one strip. -/
theorem exists_mem_source (q q' : Band) :
    ∃ a : ℝ, q ∈ (qchart a).source ∧ q' ∈ (qchart a).source := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  obtain ⟨p', rfl⟩ := Quotient.exists_rep q'
  have hc : ((range fun n : ℤ => p.1 + n + 1/2) ∪ range fun n : ℤ => p'.1 + n + 1/2).Countable :=
    (countable_range _).union (countable_range _)
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).1
    fun h => Cardinal.not_countable_real (hc.mono h.symm.subset)
  have key : ∀ r : ℝ × ℝ, a ∉ range (fun n : ℤ => r.1 + n + 1/2) →
      mk r ∈ (qchart a).source := by
    intro r hr
    rw [qchart_source]
    refine ⟨deck (-⌊r.1 - (a - 1/2)⌋) r, ⟨⟨?_, ?_⟩, trivial⟩,
      (mk_eq_mk.2 ⟨_, rfl⟩).symm⟩
    · have h1 := Int.floor_le (r.1 - (a - 1/2))
      rcases h1.lt_or_eq with h | h
      · simp only [deck, Int.cast_neg]; linarith
      · exact absurd ⟨-⌊r.1 - (a - 1/2)⌋, by simp only [Int.cast_neg]; linarith⟩ hr
    · have h2 := Int.lt_floor_add_one (r.1 - (a - 1/2))
      simp only [deck, Int.cast_neg]; linarith
  rw [mem_union, not_or] at ha
  exact ⟨a, key p ha.1, key p' ha.2⟩

/-- The Möbius band is Hausdorff: two points lie in one chart. -/
instance : T2Space Band := ⟨fun q q' hne => by
  obtain ⟨a, hq, hq'⟩ := exists_mem_source q q'
  let c := qchart a
  have : T2Space (EuclideanQuadrant 2) :=
    inferInstanceAs (T2Space {x : Plane // ∀ i, 0 ≤ x i})
  obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ :=
    t2_separation fun h => hne (c.injOn hq hq' h)
  exact ⟨_, _, c.isOpen_inter_preimage hU, c.isOpen_inter_preimage hV, ⟨hq, hqU⟩, ⟨hq', hqV⟩,
    (hUV.preimage c).mono inter_subset_right inter_subset_right⟩⟩

/-- The Möbius band is second countable. -/
instance : SecondCountableTopology Band :=
  (show IsQuotientMap mk from isQuotientMap_quotient_mk').secondCountableTopology isOpenMap_mk

/-- The Möbius band is paracompact. -/
instance : ParacompactSpace Band := by
  have : LocallyCompactSpace Band := ChartedSpace.locallyCompactSpace (ℝ × ℝ) Band
  infer_instance

/-- The change of strip charts at index `n`, read in the open quadrant. -/
def transition (n : ℤ) (w : Plane) : Plane := expVec (deck n (Real.log (w 0), Real.log (w 1)))

/-- Where both coordinates are positive, a change of charts is near a point a deck map read in
the quadrant. -/
theorem eventually_transition {a b : ℝ} {w : Plane} (hw : 0 < w 0 ∧ 0 < w 1)
    (hb : mk (Real.log (w 0), Real.log (w 1)) ∈ (qchart b).source) :
    ∃ n : ℤ, chart b (mk (Real.log (w 0), Real.log (w 1))) =
        deck n (Real.log (w 0), Real.log (w 1)) ∧
      (quadrantModel ∘ qchart b ∘ (qchart a).symm ∘ quadrantModel.symm) =ᶠ[𝓝 w] transition n := by
  obtain ⟨n, hn, hev⟩ := eventually_chart_mk b (p := (Real.log (w 0), Real.log (w 1))) hb.1
  have hL : ContinuousAt (fun v : Plane => (Real.log (v 0), Real.log (v 1))) w :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousAt (x := w)).log
      hw.1.ne').prodMk
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousAt (x := w)).log hw.2.ne')
  refine ⟨n, hn, ?_⟩
  filter_upwards [hL.preimage_mem_nhds hev,
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))).mem_nhds hw] with v hv hpos
  have hsymm : (quadrantModel.symm v).1 = v :=
    quadrantModel.right_inv ⟨⟨v, fun i => by fin_cases i <;> [exact hpos.1.le; exact hpos.2.le]⟩, rfl⟩
  change expVec (chart b ((chart a).symm
    (Real.log ((quadrantModel.symm v).1 0), Real.log ((quadrantModel.symm v).1 1)))) = _
  rw [hsymm]
  exact congrArg expVec hv

/-- A change of charts is smooth on the open quadrant. -/
theorem contDiffAt_transition (n : ℤ) {w : Plane} (hw : 0 < w 0 ∧ 0 < w 1) :
    ContDiffAt ℝ ∞ (transition n) w := by
  have h0 : ContDiffAt ℝ ∞ (fun v : Plane => Real.log (v 0)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.log hw.1.ne'
  have h1 : ContDiffAt ℝ ∞ (fun v : Plane => Real.log (v 1)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.log hw.2.ne'
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact (h0.add contDiffAt_const).exp
  · exact (contDiffAt_const.mul h1).exp

/-- The Möbius band is a smooth surface with corners. -/
instance : IsManifold quadrantModel ∞ Band := isManifold_of_contDiffOn _ _ _ (by
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ w ⟨⟨hw1, hw2⟩, hwr⟩
  have hsymm : (quadrantModel.symm w).1 = w := quadrantModel.right_inv hwr
  have hpos : 0 < w 0 ∧ 0 < w 1 := by
    have h := hw1.1
    change 0 < (quadrantModel.symm w).1 0 ∧ 0 < (quadrantModel.symm w).1 1 at h
    rwa [hsymm] at h
  have hb : mk (Real.log (w 0), Real.log (w 1)) ∈ (qchart b).source := by
    have h := hw2
    change mk (Real.log ((quadrantModel.symm w).1 0), Real.log ((quadrantModel.symm w).1 1)) ∈
      (qchart b).source at h
    rwa [hsymm] at h
  obtain ⟨n, -, hev⟩ := eventually_transition (a := a) hpos hb
  exact (contDiffAt_transition n hpos).contDiffWithinAt.congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds)

/-- The diagonal map `(u, v) ↦ (α u, β v)` of the plane. -/
def diag (α β : ℝ) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) α) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) β)

/-- The determinant of `(u, v) ↦ (α u, β v)` is `α β`. -/
theorem det_diag (α β : ℝ) : (diag α β).det = α * β := by
  change LinearMap.det (diag α β : Plane →ₗ[ℝ] Plane) = α * β
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, diag]

/-- A change of charts of index `n` has Jacobian sign `(-1)ⁿ`. -/
theorem exists_hasFDerivAt_transition (n : ℤ) {w : Plane} (hw : 0 < w 0 ∧ 0 < w 1) :
    ∃ α β : ℝ, HasFDerivAt (transition n) (diag α β) w ∧
      0 < α ∧ 0 < (-1 : ℝ) ^ n * β := by
  have h0 : HasFDerivAt (fun v : Plane => Real.exp (Real.log (v 0) + n))
      ((Real.exp (Real.log (w 0) + n) * (w 0)⁻¹) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) w := by
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)).log
      hw.1.ne').add_const (n : ℝ) |>.exp
    simpa [smul_smul] using h
  have h1 : HasFDerivAt (fun v : Plane => Real.exp ((-1 : ℝ) ^ n * Real.log (v 1)))
      ((Real.exp ((-1 : ℝ) ^ n * Real.log (w 1)) * ((-1 : ℝ) ^ n * (w 1)⁻¹)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) w := by
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)).log
      hw.2.ne').const_mul ((-1 : ℝ) ^ n) |>.exp
    simpa [smul_smul] using h
  refine ⟨Real.exp (Real.log (w 0) + n) * (w 0)⁻¹,
    Real.exp ((-1 : ℝ) ^ n * Real.log (w 1)) * ((-1 : ℝ) ^ n * (w 1)⁻¹),
    (hasFDerivWithinAt_univ.1 <| (hasFDerivWithinAt_piLp 2).2 fun i => ?_),
    mul_pos (Real.exp_pos _) (inv_pos.2 hw.1), ?_⟩
  rotate_left
  · have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
      rw [← mul_zpow]; norm_num
    rw [mul_left_comm, ← mul_assoc ((-1 : ℝ) ^ n), hsq, one_mul]
    exact mul_pos (Real.exp_pos _) (inv_pos.2 hw.2)
  · fin_cases i
    · exact (h0.congr_fderiv (by ext v; simp [diag]; ring)).hasFDerivWithinAt
    · exact (h1.congr_fderiv (by ext v; simp [diag]; ring)).hasFDerivWithinAt

/-- The sign of the parity of an index. -/
def paritySign (n : ℤ) : SignType := if Even n then 1 else -1

/-- The parity signs multiply. -/
theorem paritySign_add (m n : ℤ) : paritySign (m + n) = paritySign m * paritySign n := by
  unfold paritySign
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [Int.even_add, hm, hn]

/-- At a point `x` of the chart at `a`, the Jacobian sign of that chart, read in the preferred
chart, is the parity of the deck index from the preferred representative to the chart. -/
theorem exists_cornerJacobianSign_qchart (a : ℝ) {x : Band} (hx : x ∈ (qchart a).source) :
    ∃ n : ℤ, chart a x = deck n (Quotient.out x) ∧
      cornerJacobianSign (qchart a) x = paritySign n := by
  set p := Quotient.out x with hp
  set z : Plane := expVec p with hz
  have hpos : 0 < z 0 ∧ 0 < z 1 := ⟨Real.exp_pos _, Real.exp_pos _⟩
  have hlog : (Real.log (z 0), Real.log (z 1)) = p :=
    Prod.ext (Real.log_exp _) (Real.log_exp _)
  have hpstrip : p ∈ strip p.1 := ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hmk : mk p = x := Quotient.out_eq x
  have hchart : quadrantModel (qchart p.1 x) = z := by
    change expVec (chart p.1 x) = _
    rw [← hmk, chart_mk _ hpstrip]
  obtain ⟨n, hn, hev⟩ := eventually_transition (a := p.1) (b := a) hpos
    (by rw [hlog, hmk]; exact hx)
  rw [hlog, hmk] at hn
  obtain ⟨α, β, hd, hα, hβ⟩ := exists_hasFDerivAt_transition n hpos
  have hm : HasMFDerivAt quadrantModel quadrantModel (qchart a) x (diag α β) := by
    refine ⟨(qchart a).continuousAt hx, ?_⟩
    have hext : extChartAt quadrantModel x x = z := hchart
    rw [hext]
    refine (hd.congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [hev] with v hv
    rw [← hv]
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rfl
  refine ⟨n, hn, ?_⟩
  unfold cornerJacobianSign paritySign
  rw [hm.mfderiv]
  refine (congrArg SignType.sign (det_diag α β)).trans ?_
  rw [sign_mul, sign_pos hα, one_mul]
  rcases Int.even_or_odd n with h | h
  · rw [if_pos h]
    rw [h.neg_one_zpow, one_mul] at hβ
    exact sign_pos hβ
  · rw [if_neg (Int.not_even_iff_odd.2 h)]
    rw [h.neg_one_zpow, neg_one_mul] at hβ
    exact sign_neg (neg_pos.1 hβ)

/-- The Möbius band carries no orientation sign: a function of nonzero signs that is locally
constant against every chart of the band does not exist. -/
theorem not_exists_sign :
    ¬ ∃ sign : Band → SignType, (∀ x, sign x ≠ 0) ∧
      ∀ e ∈ atlas (EuclideanQuadrant 2) Band, ∀ x ∈ e.source,
        ∀ᶠ y in 𝓝 x, sign y * cornerJacobianSign e y = sign x * cornerJacobianSign e x := by
  rintro ⟨sign, hne, hlaw⟩
  have hconst : ∀ a : ℝ, ∀ x ∈ (qchart a).source, ∀ y ∈ (qchart a).source,
      sign x * cornerJacobianSign (qchart a) x = sign y * cornerJacobianSign (qchart a) y := by
    intro a x hx y hy
    have hpre : IsPreconnected (qchart a).source := by
      rw [qchart_source]
      exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ continuous_mk.continuousOn
    have : PreconnectedSpace (qchart a).source := Subtype.preconnectedSpace hpre
    have h : IsLocallyConstant fun z : (qchart a).source =>
        sign z * cornerJacobianSign (qchart a) z :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
        continuous_subtype_val.continuousAt.eventually (hlaw _ (mem_range_self a) z.1 z.2)
    exact h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  -- the two pieces of the overlap of the charts at `0` and at `1 / 2`
  have hpiece : ∀ (p : ℝ × ℝ) (d : ℤ), p ∈ strip 0 → deck d p ∈ strip (1/2) →
      mk p ∈ (qchart 0).source ∧ mk p ∈ (qchart (1/2)).source ∧
        sign (mk p) * cornerJacobianSign (qchart (1/2)) (mk p) =
          sign (mk p) * cornerJacobianSign (qchart 0) (mk p) * paritySign d := by
    intro p d h0 h1
    have e : mk p = mk (deck d p) := mk_eq_mk.2 ⟨d, rfl⟩
    have s0 : mk p ∈ (qchart 0).source := by rw [qchart_source]; exact mem_image_of_mem _ h0
    have s1 : mk p ∈ (qchart (1/2)).source := by
      rw [qchart_source, e]; exact mem_image_of_mem _ h1
    obtain ⟨m, hm, hm'⟩ := exists_cornerJacobianSign_qchart 0 s0
    obtain ⟨k, hk, hk'⟩ := exists_cornerJacobianSign_qchart (1/2) s1
    rw [chart_mk 0 h0] at hm
    rw [e, chart_mk _ h1] at hk
    have hkm : k = m + d := by
      refine deck_inj (p := Quotient.out (mk p)) ?_
      rw [← e] at hk
      exact hk.symm.trans ((congrArg (deck d) hm).trans (deck_deck _ _ _))
    exact ⟨s0, s1, by rw [hk', hm', hkm, paritySign_add, mul_assoc]⟩
  obtain ⟨u0, u1, hu⟩ := hpiece (1/4, 0) 0
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    ⟨⟨by norm_num [deck], by norm_num [deck]⟩, trivial⟩
  obtain ⟨v0, v1, hv⟩ := hpiece (-1/4, 0) 1
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    ⟨⟨by norm_num [deck], by norm_num [deck]⟩, trivial⟩
  have hnz : sign (mk (1/4, 0)) * cornerJacobianSign (qchart 0) (mk (1/4, 0)) ≠ 0 := by
    obtain ⟨m, -, hm⟩ := exists_cornerJacobianSign_qchart 0 u0
    rw [hm]
    exact mul_ne_zero (hne _) (by unfold paritySign; split_ifs <;> decide)
  rw [hconst _ _ u1 _ v1, hv, ← hconst 0 _ u0 _ v0] at hu
  generalize sign (mk (1/4, 0)) * cornerJacobianSign (qchart 0) (mk (1/4, 0)) = s at hu hnz
  simp [paritySign] at hu
  revert hu hnz
  revert s
  decide

end Canon.Models.MobiusBandCorners

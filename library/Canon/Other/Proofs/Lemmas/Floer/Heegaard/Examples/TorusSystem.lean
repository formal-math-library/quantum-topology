import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.Grid
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface

/-!
# Coordinate circles on the flat torus

Coordinate circles of the flat torus are smoothly embedded, and charts of the plane give positive
charts of the torus. The two axes and a base point off them form a system with one crossing and one
region.
-/

noncomputable section

open Metric Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.Examples

/-- The flat torus of dimension two. -/
abbrev T2 : Type := FlatTorus.Space 2

/-- The circle through the image of `a` on which only the coordinate `j` varies. -/
def axisCircle (a : E2) (j : Fin 2) (q : Circle) : T2 := fun i =>
  if i = j then (AddCircle.homeomorphCircle one_ne_zero).symm q else FlatTorus.quot a i

theorem axisCircle_exp (a : E2) (j : Fin 2) (t : ℝ) :
    axisCircle a j (Circle.exp (2 * Real.pi * t)) =
      FlatTorus.quot (a + EuclideanSpace.single j (t - a j)) := by
  have h : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * t)) =
      (t : UnitAddCircle) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  funext i
  simp only [axisCircle, FlatTorus.quot, h]
  split_ifs with hi <;> simp [hi]

theorem continuous_axisCircle (a : E2) (j : Fin 2) : Continuous (axisCircle a j) :=
  continuous_pi fun i => by
    by_cases hi : i = j
    · simpa [axisCircle, hi] using (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
    · simpa [axisCircle, hi] using continuous_const

theorem injective_axisCircle (a : E2) (j : Fin 2) : Injective (axisCircle a j) := fun p q h =>
  (AddCircle.homeomorphCircle one_ne_zero).symm.injective
    (by simpa [axisCircle] using congrFun h j)

theorem range_axisCircle (a : E2) (j : Fin 2) :
    range (axisCircle a j) = {x : T2 | ∀ i, i ≠ j → x i = FlatTorus.quot a i} := by
  refine Set.ext fun x => ⟨fun ⟨q, hq⟩ i hi => hq ▸ if_neg hi, fun hx => ?_⟩
  refine ⟨AddCircle.homeomorphCircle one_ne_zero (x j), funext fun i => ?_⟩
  by_cases hi : i = j
  · simp [axisCircle, hi]
  · simp [axisCircle, hi, hx i hi]

/-- The line coordinate centred at `c`, as a chart of the tangent line of the circle. -/
def angleChart (c : ℝ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) where
  toFun u := !₂[c + Real.arctan (u 0) / (2 * Real.pi)]
  invFun s := !₂[Real.tan (2 * Real.pi * (s 0 - c))]
  source := univ
  target := {s | |s 0 - c| < 1 / 4}
  map_source' u _ := by
    have h1 := Real.neg_pi_div_two_lt_arctan (u 0)
    have h2 := Real.arctan_lt_pi_div_two (u 0)
    have hp := Real.pi_pos
    show |(!₂[c + Real.arctan (u 0) / (2 * Real.pi)] : EuclideanSpace ℝ (Fin 1)) 0 - c| < 1 / 4
    simp only [Matrix.cons_val_fin_one, add_sub_cancel_left]
    rw [abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  map_target' _ _ := trivial
  left_inv' u _ := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  right_inv' s hs := by
    have hs : |s 0 - c| < 1 / 4 := hs
    have hp := Real.pi_pos
    rw [abs_lt] at hs
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Matrix.cons_val_fin_one]
    rw [Real.arctan_tan (by nlinarith [hs.1]) (by nlinarith [hs.2])]
    field_simp
    ring
  open_source := isOpen_univ
  open_target := isOpen_lt ((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs continuous_const
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    refine Real.continuousOn_tan_Ioo.comp (by fun_prop) fun s hs => ?_
    have hp := Real.pi_pos
    have hs := abs_lt.1 (show |s 0 - c| < 1 / 4 from hs)
    constructor <;> nlinarith [hs.1, hs.2]

theorem contDiff_angleChart (c : ℝ) : ContDiff ℝ ∞ (angleChart c) :=
  (contDiff_piLp 2).2 fun i => by
    fin_cases i
    exact contDiff_const.add
      ((Real.contDiff_arctan.comp (contDiff_piLp_apply (p := 2))).div_const _)

theorem contDiffOn_angleChart_symm (c : ℝ) :
    ContDiffOn ℝ ∞ (angleChart c).symm (angleChart c).target :=
  (contDiffOn_piLp 2).2 fun i s hs => by
    fin_cases i
    have hp := Real.pi_pos
    have hs := abs_lt.1 (show |s 0 - c| < 1 / 4 from hs)
    have hcos : Real.cos (2 * Real.pi * (s 0 - c)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩).ne'
    have h : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) => 2 * Real.pi * (x 0 - c)) s :=
      contDiffAt_const.mul ((contDiff_piLp_apply (p := 2)).contDiffAt.sub contDiffAt_const)
    exact (((Real.contDiffAt_tan.2 hcos).comp s h).contDiffWithinAt :)

/-- The coordinate circles are smoothly embedded. -/
theorem isSmoothEmbedding_axisCircle (a : E2) (j : Fin 2) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (axisCircle a j) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun q => ?_⟩,
    ((continuous_axisCircle a j).isClosedEmbedding (injective_axisCircle a j)).isEmbedding⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective q
  obtain ⟨c, rfl⟩ : ∃ c, θ = 2 * Real.pi * c :=
    ⟨θ / (2 * Real.pi), (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)).symm⟩
  set e := circleFrame (Circle.exp (2 * Real.pi * c))
  have hrepr : ∀ t : ℝ, e.repr (Circle.exp (2 * Real.pi * t) : ℂ) 0 =
      Real.cos (2 * Real.pi * (t - c)) ∧ e.repr (Circle.exp (2 * Real.pi * t) : ℂ) 1 =
      Real.sin (2 * Real.pi * (t - c)) := fun t => by
    constructor <;>
      simp [e, OrthonormalBasis.repr_apply_apply, circleFrame_zero, circleFrame_one,
        Complex.inner, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_sub, Real.cos_sub,
        Real.sin_sub]
  let b : E2 := a + EuclideanSpace.single j (c - a j)
  let k : Fin 2 := j + 1
  have hk : k ≠ j := by fin_cases j <;> decide
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => EuclideanSpace.single j (p.1 0) + EuclideanSpace.single k p.2
        invFun := fun v => (!₂[v j], v k)
        left_inv := fun p => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i; simp [hk.symm]
          · simp [hk]
        right_inv := fun v => by ext i; fin_cases j <;> fin_cases i <;> simp [k]
        map_add' := fun p p' => by ext i; fin_cases j <;> fin_cases i <;> simp [k]
        map_smul' := fun r p => by ext i; fin_cases j <;> fin_cases i <;> simp [k] }
  have hdom : gnomonicChart e ≫ₕ angleChart c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    (gnomonicChart e ≫ₕ angleChart c).mem_maximalAtlas_of_contMDiffOn
      ((contDiff_angleChart c).contMDiff.comp_contMDiffOn
        ((contMDiffOn_gnomonicChart e).mono inter_subset_left))
      ((contMDiff_gnomonicSymm e).comp_contMDiffOn
        ((contDiffOn_angleChart_symm c).contMDiffOn.mono inter_subset_left))
  have hb : FlatTorus.chart b ∈ IsManifold.maximalAtlas (𝓡 2) ∞ T2 :=
    IsManifold.subset_maximalAtlas ⟨b, rfl⟩
  have hcod : FlatTorus.chart b ≫ₕ
      (Homeomorph.subRight (a - EuclideanSpace.single j (a j))).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ T2 :=
    (FlatTorus.chart b ≫ₕ _).mem_maximalAtlas_of_contMDiffOn
      ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hb).mono inter_subset_left))
      ((contMDiffOn_symm_of_mem_maximalAtlas hb).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => hz.2)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (continuous_axisCircle a j).continuousAt L (gnomonicChart e ≫ₕ angleChart c)
    (FlatTorus.chart b ≫ₕ (Homeomorph.subRight (a - EuclideanSpace.single j (a
        j))).toOpenPartialHomeomorph)
    ?_ ?_ hdom
    hcod fun u hu => ?_
  · refine ⟨?_, trivial⟩
    show 0 < e.repr (Circle.exp (2 * Real.pi * c) : ℂ) 0
    rw [(hrepr c).1]
    simp
  · rw [axisCircle_exp]
    exact ⟨⟨_, fun i => by simp [b], rfl⟩, trivial⟩
  · have hu : |u 0 - c| < 1 / 4 := by
      simp at hu
      exact hu.1
    have hc : 0 < Real.cos (2 * Real.pi * (u 0 - c)) := by
      have hp := Real.pi_pos
      obtain ⟨a, b⟩ := abs_lt.1 hu
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have hsymm : gnomonicSymm e (!₂[Real.tan (2 * Real.pi * (u 0 - c))]) =
        Circle.exp (2 * Real.pi * u 0) := by
      have hmem : (Circle.exp (2 * Real.pi * u 0) : Circle) ∈ (gnomonicChart e).source := by
        show 0 < e.repr _ 0
        rw [(hrepr (u 0)).1]
        exact hc
      have hval : gnomonicChart e (Circle.exp (2 * Real.pi * u 0)) =
          !₂[Real.tan (2 * Real.pi * (u 0 - c))] := by
        refine PiLp.ext fun i => ?_
        fin_cases i
        show e.repr _ 1 / e.repr _ 0 = _
        rw [(hrepr (u 0)).1, (hrepr (u 0)).2, ← Real.tan_eq_sin_div_cos]
        simp
      rw [← hval]
      exact (gnomonicChart e).left_inv hmem
    show FlatTorus.chart b
        (axisCircle a j (gnomonicSymm e (!₂[Real.tan (2 * Real.pi * (u 0 - c))]))) -
      (a - EuclideanSpace.single j (a j)) = L (u, 0)
    rw [hsymm, axisCircle_exp, FlatTorus.chart_quot]
    · ext i
      by_cases hi : i = j <;> simp [L, hi]
    · intro i
      by_cases hi : i = j
      · simp [b, hi]; linarith
      · simp [b, hi]

/-- The interval `(-1/2, 1/2)` stretched onto the line. -/
def halfLineChart : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph ≫ₕ lineChart 0

theorem mem_source_halfLineChart {t : ℝ} : t ∈ halfLineChart.source ↔ |t| < 1 / 2 := by
  simp [halfLineChart, mem_source_lineChart, abs_lt]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem halfLineChart_eq_zero_iff {t : ℝ} (ht : t ∈ halfLineChart.source) :
    halfLineChart t = 0 ↔ t = 0 := by
  show lineChart 0 (2 * t) = 0 ↔ _
  have h2 : 2 * t ∈ (lineChart 0).source := ht.2
  rw [lineChart_eq_zero_iff h2]
  simp

theorem halfLineChart_target : halfLineChart.target = univ := by
  simp [halfLineChart, lineChart]

theorem isPositiveChart_halfBox : IsPositiveChart plane (boxChart halfLineChart halfLineChart) :=
  have h1 : ContDiffOn ℝ ∞ halfLineChart halfLineChart.source :=
    (contDiffOn_lineChart 0).comp (contDiff_const.mul contDiff_id).contDiffOn fun _ h => h.2
  have h2 : ContDiffOn ℝ ∞ halfLineChart.symm halfLineChart.target :=
    (contDiff_const.mul contDiff_id).comp_contDiffOn
      ((contDiffOn_lineChart_symm 0).mono inter_subset_left)
  have h3 : ∀ t ∈ halfLineChart.source, ∃ a, 0 < a ∧ HasDerivAt halfLineChart a t := fun t ht => by
    obtain ⟨a, ha, hd⟩ := hasDerivAt_lineChart ht.2
    exact ⟨a * (2 * 1), by positivity, hd.comp t ((hasDerivAt_id t).const_mul 2)⟩
  isPositiveChart_boxChart h1 h1 h2 h2 h3 h3

/-- A positive chart of the plane, read in a flat chart, is a positive chart of the torus. -/
theorem isPositiveChart_chart_trans (a : E2) {f : OpenPartialHomeomorph E2 E2}
    (hf : IsPositiveChart plane f) :
    IsPositiveChart (FlatTorus.orientation 2) (FlatTorus.chart a ≫ₕ f) := by
  set c := FlatTorus.chart a
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ T2 := IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  refine ⟨(c ≫ₕ f).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hf.1).comp
        ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left) fun z hz => hz.2)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.1).mono inter_subset_left) fun z hz => hz.2),
    fun z hz => ?_⟩
  have hd : mfderiv (𝓡 2) (𝓡 2) c z = ContinuousLinearMap.id ℝ E2 := by
    rw [((contMDiffAt_of_mem_maximalAtlas hc hz.1).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, chartAt_self_eq]
    have e : FlatTorus.quot (FlatTorus.chart (FlatTorus.lift z) z) = z :=
      (FlatTorus.chart (FlatTorus.lift z)).left_inv (mem_chart_source E2 z)
    have h := FlatTorus.chart_change_eventuallyEq (b := a)
      ((FlatTorus.chart (FlatTorus.lift z)).map_source (mem_chart_source E2 z))
      (by rw [e]; exact hz.1)
    rw [fderivWithin_univ]
    show fderiv ℝ (fun w => FlatTorus.chart a (FlatTorus.quot w))
      (FlatTorus.chart (FlatTorus.lift z) z) = _
    rw [h.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) (f ∘ c) z).toLinearMap _ _
  have hf' : MDifferentiableAt (𝓡 2) (𝓡 2) f (c z) :=
    (contMDiffAt_of_mem_maximalAtlas hf.1 hz.2).mdifferentiableAt (by simp)
  have hD : mfderiv (𝓡 2) (𝓡 2) (f ∘ c) z = mfderiv (𝓡 2) (𝓡 2) f (c z) := by
    rw [mfderiv_comp z hf' ((contMDiffAt_of_mem_maximalAtlas hc hz.1).mdifferentiableAt (by simp)),
      hd]
    exact ContinuousLinearMap.comp_id _
  rw [hD]
  exact hf.2 _ hz.2

/-- The two coordinate circles of the torus and a base point off them. -/
def torusSystem : CurveSystem T2 1 1 :=
  ⟨fun _ => {x | x 1 = 0}, fun _ => {x | x 0 = 0}, fun _ => FlatTorus.quot !₂[1 / 2, 1 / 2]⟩

theorem alphaUnion_torusSystem : torusSystem.alphaUnion = {x | x 1 = 0} := iUnion_const _

theorem betaUnion_torusSystem : torusSystem.betaUnion = {x | x 0 = 0} := iUnion_const _

theorem quot_apply_eq_zero_iff {y : E2} (i : Fin 2) :
    FlatTorus.quot y i = 0 ↔ ∃ m : ℤ, y i = m := by
  show (y i : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  exact exists_congr fun m => by simp [eq_comm]

theorem crossings_torusSystem : torusSystem.crossings = {FlatTorus.quot 0} := by
  rw [CurveSystem.crossings, alphaUnion_torusSystem, betaUnion_torusSystem]
  refine Set.ext fun x => ⟨fun h => funext fun i => ?_, ?_⟩
  · fin_cases i
    · exact h.2.trans (by simp [FlatTorus.quot])
    · exact h.1.trans (by simp [FlatTorus.quot])
  · rintro rfl
    constructor <;> simp [FlatTorus.quot]

/-- The crossing chart of the torus at its origin. -/
theorem nonempty_crossingChart_torus :
    Nonempty (torusSystem.CrossingChart (FlatTorus.orientation 2) (FlatTorus.quot 0)) := by
  set f := boxChart halfLineChart halfLineChart
  set c := FlatTorus.chart (0 : E2)
  have hbox : ∀ v : E2, v ∈ f.source ↔ v ∈ FlatTorus.box (0 : E2) := fun v => by
    simp [f, boxChart, mem_source_halfLineChart, FlatTorus.box, Fin.forall_fin_two]
  have hsrc : ∀ z ∈ c.source, c z ∈ f.source := fun z hz =>
    (hbox _).2 (FlatTorus.chart_target (0 : E2) ▸ c.map_source hz)
  refine ⟨⟨c ≫ₕ f, isPositiveChart_chart_trans 0 isPositiveChart_halfBox, ?_, ?_, ?_,
    fun z hz => ?_, fun z hz => ?_⟩⟩
  · have h0 : FlatTorus.quot (0 : E2) ∈ c.source :=
      ⟨0, fun i => by simp, rfl⟩
    exact ⟨h0, hsrc _ h0⟩
  · show f (c (FlatTorus.quot 0)) = 0
    rw [FlatTorus.chart_quot (fun i => by simp : (0 : E2) ∈ FlatTorus.box 0)]
    ext i
    fin_cases i <;> simp [f, boxChart_apply, halfLineChart, lineChart_apply]
  · refine eq_univ_of_forall fun v => ⟨⟨?_, ?_⟩, ?_⟩
    · simp [halfLineChart_target]
    · simp [halfLineChart_target]
    · exact FlatTorus.chart_target (0 : E2) ▸ (hbox _).1 (f.map_target
        ⟨by simp [halfLineChart_target], by simp [halfLineChart_target]⟩)
  all_goals
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ FlatTorus.box (0 : E2), FlatTorus.quot y = z := hz.1
    simp only [alphaUnion_torusSystem, betaUnion_torusSystem, mem_ofPred_eq,
      OpenPartialHomeomorph.coe_trans, comp_apply, c, FlatTorus.chart_quot hy, f, boxChart_apply,
      quot_apply_eq_zero_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [halfLineChart_eq_zero_iff (mem_source_halfLineChart.2 (by simpa using hy _))]
    refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
    have hb : |(m : ℝ)| < 1 / 2 := by rw [← hm]; simpa using hy _
    have hb' : |m| < 1 := by exact_mod_cast hb.trans (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hm]
    simpa using abs_lt.1 hb' |>.elim fun a b => (by omega : m = 0)

/-- The open unit square. -/
def openSquare : Set E2 := {y | ∀ i, y i ∈ Ioo (0 : ℝ) 1}

theorem isPreconnected_image_of_convex {V : Set E2} (hV : Convex ℝ V) :
    IsPreconnected (FlatTorus.quot '' V) :=
  hV.isPreconnected.image _ FlatTorus.isOpenQuotientMap_quot.continuous.continuousOn

theorem compl_circle_eq (i : Fin 2) :
    {x : T2 | x i = 0}ᶜ = FlatTorus.quot '' {y : E2 | y i ∈ Ioo (0 : ℝ) 1} := by
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
    have hne : ¬ ∃ m : ℤ, y i = m := fun h => hx ((quot_apply_eq_zero_iff i).2 h)
    refine ⟨y - EuclideanSpace.single i (⌊y i⌋ : ℝ), ⟨?_, ?_⟩,
      FlatTorus.quot_eq_iff.2 fun l => ?_⟩
    · simpa [Int.fract_pos] using fun e => hne ⟨⌊y i⌋, e⟩
    · simp [Int.fract_lt_one]
    · by_cases hl : l = i
      · exact ⟨-⌊y i⌋, by simp [hl, ← sub_eq_add_neg]⟩
      · exact ⟨0, by simp [hl]⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩ h
    obtain ⟨m, hm⟩ := (quot_apply_eq_zero_iff i).1 h
    rw [hm] at ha hb
    have h1 : (0 : ℤ) < m := by exact_mod_cast ha
    have h2 : m < 1 := by exact_mod_cast hb
    omega

theorem complement_torusSystem : torusSystem.complement = FlatTorus.quot '' openSquare := by
  rw [CurveSystem.complement, alphaUnion_torusSystem, betaUnion_torusSystem]
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
    have hne : ∀ i : Fin 2, ¬ ∃ m : ℤ, y i = m := fun i h =>
      hx (by
        have := (quot_apply_eq_zero_iff i).2 h
        fin_cases i
        · exact Or.inr this
        · exact Or.inl this)
    refine ⟨WithLp.toLp 2 fun i => y i - ⌊y i⌋, fun i => ⟨?_, ?_⟩,
      FlatTorus.quot_eq_iff.2 fun i => ⟨-⌊y i⌋, by simp [← sub_eq_add_neg]⟩⟩
    · simpa [Int.fract_pos] using fun e => hne i ⟨⌊y i⌋, e⟩
    · simp [Int.fract_lt_one]
  · rintro ⟨y, hy, rfl⟩ h
    rcases h with h | h
    · exact (compl_circle_eq (1 : Fin 2)).symm ▸ (mem_image_of_mem FlatTorus.quot (hy 1)) <| h
    · exact (compl_circle_eq (0 : Fin 2)).symm ▸ (mem_image_of_mem FlatTorus.quot (hy 0)) <| h

theorem base_mem_complement_torus (i : Fin 1) : torusSystem.base i ∈ torusSystem.complement :=
  complement_torusSystem ▸ ⟨!₂[1 / 2, 1 / 2], fun j => by fin_cases j <;> norm_num, rfl⟩

theorem existsUnique_base_torus {U : Set T2} (hU : IsPreconnected U)
    (hb : torusSystem.base 0 ∈ U) {z : T2} (hz : z ∈ U) :
    ∃! i, torusSystem.base i ∈ connectedComponentIn U z :=
  ⟨0, by rw [hU.connectedComponentIn hz]; exact hb, fun _ _ => Subsingleton.elim _ _⟩

theorem isSurfaceOfType_flatTorus : IsSurfaceOfType 1 0 T2 :=
  isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm

theorem subsingleton_region_torusSystem : Subsingleton torusSystem.Region :=
  have : PreconnectedSpace torusSystem.complement := Subtype.preconnectedSpace (by
    rw [complement_torusSystem]
    refine isPreconnected_image_of_convex ?_
    rw [openSquare, ofPred_forall]
    exact convex_iInter fun i =>
      (convex_Ioo 0 1).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).toLinearMap)
  inferInstance

theorem eq_zero_of_base_torusSystem {φ : torusSystem.Chain}
    (h : ∀ i, torusSystem.mult φ (torusSystem.base i) = 0) : φ = 0 := funext fun R => by
  have := subsingleton_region_torusSystem
  have h0 := h 0
  rw [CurveSystem.mult, dif_pos (base_mem_complement_torus 0)] at h0
  exact Subsingleton.elim R _ ▸ h0

end Canon.Floer.Heegaard.Examples

end

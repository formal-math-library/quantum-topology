/-
Stokes' formula on the cone over a smooth edge in the half-plane.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Stokes' formula on cones

The cone with vertex `b` over an edge `e` in the half-plane is parametrised by the square; the
integral of `∂̄q` over it, with sign, is the integral of `q dz` along its boundary.

## Main results

* `LowDimensionalTopology.TwistedHodge.IsEdge.cone_stokes`
-/

open Complex Set MeasureTheory Filter intervalIntegral
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate Topology MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

/-- A continuously differentiable path in the half-plane. -/
structure IsEdge (e e' : ℝ → ℂ) : Prop where
  /-- The velocity is continuous. -/
  continuous_deriv : Continuous e'
  /-- The velocity is the derivative. -/
  hasDerivAt : ∀ t, HasDerivAt e (e' t) t
  /-- The path lies in the half-plane. -/
  mem : ∀ t, e t ∈ upperHalfPlaneSet

/-- The integral of `q dz` along a path. -/
def edgeIntegral (q : ℂ → ℂ) (e e' : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, q (e t) * e' t

/-- The integral of `q dz` along the segment from `b` to `a`. -/
def rayIntegral (b : ℂ) (q : ℂ → ℂ) (a : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, q (b + (s : ℂ) * (a - b)) * (a - b)

/-- The point of the cone over a path with given parameters. -/
def conePoint (b : ℂ) (e : ℝ → ℂ) (t s : ℝ) : ℂ :=
  b + (s : ℂ) * (e t - b)

/-- The signed area density of the cone. -/
def coneWeight (b : ℂ) (e e' : ℝ → ℂ) (t s : ℝ) : ℝ :=
  s * (conj (e t - b) * e' t).im

/-- The signed integral of a density over the cone. -/
def coneIntegral (b : ℂ) (e e' : ℝ → ℂ) (η : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
    (coneWeight b e e' t s : ℂ) * η (conePoint b e t s)

/-- The segment between two points of the half-plane lies in it. -/
theorem add_mul_sub_mem {b a : ℂ} (hb : b ∈ upperHalfPlaneSet) (ha : a ∈ upperHalfPlaneSet) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : b + (s : ℂ) * (a - b) ∈ upperHalfPlaneSet := by
  simpa [Complex.real_smul] using
    (convex_halfSpace_im_gt 0).add_smul_sub_mem (show 0 < b.im from hb) (show 0 < a.im from ha) hs

variable {b : ℂ} {e e' : ℝ → ℂ}

/-- An integral with a parameter of a function continuous on the strip is continuous. -/
theorem continuous_integral_strip {F : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 1)) :
    Continuous fun t => ∫ s in (0 : ℝ)..1, F t s := by
  have h1 : Continuous (Function.uncurry fun t s => F t (projIcc (0 : ℝ) 1 zero_le_one s)) :=
    hF.comp_continuous (continuous_fst.prodMk
      (continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one)).comp continuous_snd)))
      fun p => ⟨mem_univ _, (projIcc (0 : ℝ) 1 zero_le_one p.2).2⟩
  refine (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) h1 0 1).congr
    fun t => integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  simp only [projIcc_of_mem _ hs]

/-- An integral with a parameter is differentiated under the sign of integration. -/
theorem hasDerivAt_integral_strip {F F' : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 1))
    (hF' : ContinuousOn (Function.uncurry F') (univ ×ˢ Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, HasDerivAt (fun x => F x s) (F' t s) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..1, F t s) (∫ s in (0 : ℝ)..1, F' t₀ s) t₀ := by
  have hsub : ∀ {G : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry G) (univ ×ˢ Icc 0 1) → ∀ t,
      ContinuousOn (G t) (Icc 0 1) := fun hG t =>
    hG.comp (f := fun s => (t, s)) (Continuous.continuousOn (by fun_prop))
      fun s hs => ⟨mem_univ _, hs⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hF'.mono (prod_mono (subset_univ _) Subset.rfl))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Icc_mem_nhds (show t₀ - 1 < t₀ by linarith) (show t₀ < t₀ + 1 by linarith))
    (Eventually.of_forall fun t => ?_) ((hsub hF t₀).intervalIntegrable_of_Icc zero_le_one)
    ?_ (Eventually.of_forall fun s hs x hx => ?_) intervalIntegrable_const
    (Eventually.of_forall fun s hs x _ => ?_)).2
  · rw [uIoc_of_le zero_le_one]
    exact ((hsub hF t).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    exact ((hsub hF' t₀).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one] at hs
    exact hC (x, s) ⟨hx, Ioc_subset_Icc_self hs⟩
  · rw [uIoc_of_le zero_le_one] at hs
    exact hd s (Ioc_subset_Icc_self hs) x

/-- The parametrisation of the cone is continuous. -/
theorem IsEdge.continuous_conePoint (he : IsEdge e e') :
    Continuous (Function.uncurry (conePoint b e)) := by
  have : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  unfold Function.uncurry conePoint
  fun_prop

/-- The cone lies in the half-plane. -/
theorem IsEdge.mapsTo_conePoint (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet) :
    MapsTo (Function.uncurry (conePoint b e)) (univ ×ˢ Icc 0 1) upperHalfPlaneSet :=
  fun p hp => add_mul_sub_mem hb (he.mem p.1) hp.2

/-- The integrand of a continuous density is continuous. -/
theorem IsEdge.continuousOn_integrand (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet) {η : ℂ → ℂ}
    (hη : ContinuousOn η upperHalfPlaneSet) :
    ContinuousOn (Function.uncurry fun t s => (coneWeight b e e' t s : ℂ) * η (conePoint b e t s))
      (univ ×ˢ Icc 0 1) := by
  have : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have := he.continuous_deriv
  refine ContinuousOn.mul ?_ (hη.comp he.continuous_conePoint.continuousOn
    (he.mapsTo_conePoint hb))
  simp only [coneWeight]
  exact Continuous.continuousOn (by fun_prop)

/-- The part of the cone over the unit interval. -/
def coneSet (b : ℂ) (e : ℝ → ℂ) : Set ℂ :=
  Function.uncurry (conePoint b e) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- The cone over the unit interval is compact. -/
theorem IsEdge.isCompact_coneSet (he : IsEdge e e') : IsCompact (coneSet b e) :=
  (isCompact_Icc.prod isCompact_Icc).image he.continuous_conePoint

/-- The cone over the unit interval lies in the half-plane. -/
theorem IsEdge.coneSet_subset (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet) :
    coneSet b e ⊆ upperHalfPlaneSet :=
  image_subset_iff.2 fun p hp => he.mapsTo_conePoint hb (mk_mem_prod (mem_univ p.1) hp.2)

/-- Densities equal on the cone have equal integrals. -/
theorem coneIntegral_congr {η η' : ℂ → ℂ} (h : EqOn η η' (coneSet b e)) :
    coneIntegral b e e' η = coneIntegral b e e' η' :=
  integral_congr fun t ht => integral_congr fun s hs => by
    rw [uIcc_of_le zero_le_one] at ht hs
    simp only [h (show conePoint b e t s ∈ coneSet b e from ⟨(t, s), ⟨ht, hs⟩, rfl⟩)]

/-- The inner integrand of a continuous density is integrable. -/
theorem IsEdge.intervalIntegrable_integrand (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet)
    {η : ℂ → ℂ}
    (hη : ContinuousOn η upperHalfPlaneSet) (t : ℝ) :
    IntervalIntegrable (fun s => (coneWeight b e e' t s : ℂ) * η (conePoint b e t s)) volume 0 1 :=
  ((he.continuousOn_integrand hb hη).comp (f := fun s => (t, s))
    (Continuous.continuousOn (by fun_prop))
    fun s hs => ⟨mem_univ _, hs⟩).intervalIntegrable_of_Icc zero_le_one

/-- The integral over the cone is additive. -/
theorem IsEdge.coneIntegral_add (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet) {η η' : ℂ → ℂ}
    (hη : ContinuousOn η upperHalfPlaneSet) (hη' : ContinuousOn η' upperHalfPlaneSet) :
    coneIntegral b e e' (fun z => η z + η' z) =
      coneIntegral b e e' η + coneIntegral b e e' η' := by
  simp only [coneIntegral, mul_add]
  rw [← integral_add
    ((continuous_integral_strip (he.continuousOn_integrand hb hη)).intervalIntegrable
      0 1) ((continuous_integral_strip (he.continuousOn_integrand hb hη')).intervalIntegrable 0 1)]
  exact integral_congr fun t _ => integral_add (he.intervalIntegrable_integrand hb hη t)
    (he.intervalIntegrable_integrand hb hη' t)

/-- The integral over the cone commutes with multiples. -/
theorem coneIntegral_const_mul (c : ℂ) (η : ℂ → ℂ) :
    coneIntegral b e e' (fun z => c * η z) = c * coneIntegral b e e' η := by
  simp only [coneIntegral, mul_left_comm _ c, intervalIntegral.integral_const_mul]

/-- The integral over the cone commutes with conjugation. -/
theorem coneIntegral_conj (η : ℂ → ℂ) :
    coneIntegral b e e' (fun z => conj (η z)) = conj (coneIntegral b e e' η) := by
  simp only [coneIntegral, integral_of_le zero_le_one, ← integral_conj, map_mul,
      Complex.conj_ofReal]

/-- The integral over the cone is bounded by the supremum of the density there. -/
theorem IsEdge.exists_norm_coneIntegral_le (he : IsEdge e e') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℂ → ℂ) (M : ℝ), (∀ z ∈ coneSet b e, ‖η z‖ ≤ M) →
      ‖coneIntegral b e e' η‖ ≤ C * M := by
  have : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have := he.continuous_deriv
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (s := Icc (0 : ℝ) 1)).exists_bound_of_continuousOn (f := Function.uncurry (coneWeight b e e'))
    (by unfold Function.uncurry coneWeight; exact Continuous.continuousOn (by fun_prop))
  refine ⟨max C 0, le_max_right _ _, fun η M hM => ?_⟩
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, ‖∫ s in (0 : ℝ)..1,
      (coneWeight b e e' t s : ℂ) * η (conePoint b e t s)‖ ≤ max C 0 * M := fun t ht => by
    refine (norm_integral_le_of_norm_le_const (C := max C 0 * M) fun s hs => ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul ((hC (t, s) ⟨ht, Ioc_subset_Icc_self hs⟩).trans (le_max_left _ _))
      (hM _ ⟨(t, s), ⟨ht, Ioc_subset_Icc_self hs⟩, rfl⟩) (norm_nonneg _) (le_max_right _ _)
  refine (norm_integral_le_of_norm_le_const (C := max C 0 * M) fun t ht => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  exact hI t (Ioc_subset_Icc_self ht)

/-- **Stokes' formula on a cone.** -/
theorem IsEdge.cone_stokes (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet) {q : ℂ → ℂ}
    (hq : ContDiffOn ℝ 1 q upperHalfPlaneSet) :
    2 * I * coneIntegral b e e' (dzbar q) =
      edgeIntegral q e e' + rayIntegral b q (e 0) - rayIntegral b q (e 1) := by
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have hec' := he.continuous_deriv
  have hqc := hq.continuousOn
  have hDq := continuousOn_dz isOpen_upperHalfPlaneSet hq
  have hpc := (he.continuous_conePoint (b := b)).continuousOn (s := univ ×ˢ Icc (0 : ℝ) 1)
  have hpm := he.mapsTo_conePoint hb
  have hqd : ∀ z ∈ upperHalfPlaneSet, HasFDerivAt q (fderiv ℝ q z) z := fun z hz =>
    ((hq.differentiableOn one_ne_zero).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt
  set F : ℝ → ℝ → ℂ := fun t s => q (conePoint b e t s) * (e t - b) with hF
  set U' : ℝ → ℝ → ℂ := fun t s =>
    (dz q (conePoint b e t s) * (e t - b) + dzbar q (conePoint b e t s) * conj (e t - b)) *
      ((s : ℂ) * e' t) + q (conePoint b e t s) * e' t with hU'
  set F' : ℝ → ℝ → ℂ := fun t s =>
    (dz q (conePoint b e t s) * ((s : ℂ) * e' t) +
      dzbar q (conePoint b e t s) * conj ((s : ℂ) * e' t)) * (e t - b) +
      q (conePoint b e t s) * e' t with hF'
  set W : ℝ → ℝ → ℂ := fun t s =>
    (coneWeight b e e' t s : ℂ) * dzbar q (conePoint b e t s) with hW
  have hlin : ∀ G : ℝ × ℝ → ℂ, Continuous G → ContinuousOn G (univ ×ˢ Icc (0 : ℝ) 1) :=
    fun G hG => hG.continuousOn
  have hA := hlin (fun p => e p.1 - b) (by fun_prop)
  have hA' := hlin (fun p => conj (e p.1 - b)) (Complex.continuous_conj.comp (by fun_prop))
  have hE := hlin (fun p => (p.2 : ℂ) * e' p.1) (by fun_prop)
  have hE' := hlin (fun p => conj ((p.2 : ℂ) * e' p.1)) (Complex.continuous_conj.comp (by fun_prop))
  have he1 := hlin (fun p => e' p.1) (by fun_prop)
  have hq1 := hqc.comp hpc hpm
  have hq2 := hDq.1.comp hpc hpm
  have hq3 := hDq.2.comp hpc hpm
  have hFc : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 1) := hq1.mul hA
  have hWc : ContinuousOn (Function.uncurry W) (univ ×ˢ Icc 0 1) :=
    he.continuousOn_integrand hb hDq.2
  have hF'c : ContinuousOn (Function.uncurry F') (univ ×ˢ Icc 0 1) :=
    (((hq2.mul hE).add (hq3.mul hE')).mul hA).add (hq1.mul he1)
  have hU'c : ContinuousOn (Function.uncurry U') (univ ×ˢ Icc 0 1) :=
    (((hq2.mul hA).add (hq3.mul hA')).mul hE).add (hq1.mul he1)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, HasDerivAt (fun x => F x s) (F' t s) t := fun s hs t => by
    have h1 : HasDerivAt (fun x => conePoint b e x s) ((s : ℂ) * e' t) t :=
      (((he.hasDerivAt t).sub_const b).const_mul _).const_add b
    have hm : conePoint b e t s ∈ upperHalfPlaneSet := add_mul_sub_mem hb (he.mem t) hs
    have h2 : HasDerivAt (fun x => q (conePoint b e x s))
        (fderiv ℝ q (conePoint b e t s) ((s : ℂ) * e' t)) t :=
      (hqd (conePoint b e t s) hm).comp_hasDerivAt t h1
    refine (h2.mul ((he.hasDerivAt t).sub_const b)).congr_deriv ?_
    rw [fderiv_apply_eq_dz, smul_eq_mul, smul_eq_mul, hF']
    ring
  have hR : ∀ t, HasDerivAt (fun x => rayIntegral b q (e x))
      (q (e t) * e' t - 2 * I * ∫ s in (0 : ℝ)..1, W t s) t := fun t => by
    refine (hasDerivAt_integral_strip hFc hF'c hd t).congr_deriv ?_
    have hsl : ∀ {G : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry G) (univ ×ˢ Icc 0 1) →
        IntervalIntegrable (G t) volume 0 1 := fun hG =>
      (hG.comp (f := fun s => (t, s)) (Continuous.continuousOn (by fun_prop))
        fun s hs => ⟨mem_univ _, hs⟩).intervalIntegrable_of_Icc zero_le_one
    have hu : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => q (conePoint b e t x) * ((x : ℂ) * e' t)) (U' t s) s := by
      intro s hs
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      have h1 : HasDerivAt (fun x : ℝ => conePoint b e t x) (1 * (e t - b)) s :=
        (h0.mul_const _).const_add b
      have hm : conePoint b e t s ∈ upperHalfPlaneSet := add_mul_sub_mem hb (he.mem t) hs
      have h2 : HasDerivAt (fun x : ℝ => q (conePoint b e t x))
          (fderiv ℝ q (conePoint b e t s) (1 * (e t - b))) s :=
        (hqd (conePoint b e t s) hm).comp_hasDerivAt s h1
      refine (h2.mul (h0.mul_const (e' t))).congr_deriv ?_
      rw [fderiv_apply_eq_dz, smul_eq_mul, smul_eq_mul, hU']
      simp only [one_mul]
      ring
    have hU := integral_eq_sub_of_hasDerivAt
      (fun s hs => hu s (by rwa [uIcc_of_le zero_le_one] at hs)) (hsl hU'c)
    rw [integral_congr (g := fun s => U' t s - 2 * I * W t s) fun s _ => ?_,
      integral_sub (hsl hU'c) ((hsl hWc).const_mul _), hU, intervalIntegral.integral_const_mul]
    · simp [conePoint]
    · simp only [hU', hF', hW, coneWeight]
      apply Complex.ext <;> simp <;> ring
  have hWi : Continuous fun t => ∫ s in (0 : ℝ)..1, W t s := continuous_integral_strip hWc
  have hqe : Continuous fun t => q (e t) * e' t :=
    (hqc.comp_continuous hec he.mem).mul hec'
  have hT := integral_eq_sub_of_hasDerivAt (fun t _ => hR t)
    ((hqe.sub (continuous_const.mul hWi)).intervalIntegrable 0 1)
  have hWj : IntervalIntegrable (fun t => 2 * I * ∫ s in (0 : ℝ)..1, W t s) volume 0 1 :=
    (hWi.intervalIntegrable 0 1).const_mul _
  rw [integral_sub (hqe.intervalIntegrable 0 1) hWj, intervalIntegral.integral_const_mul] at hT
  simp only [edgeIntegral, coneIntegral]
  linear_combination -hT

end LowDimensionalTopology.TwistedHodge

/-
The uniform taming of the cylindrical almost complex structures on the resolved conifold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.Geometry.Conifold.TangentVelocity
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalMaslov

/-!
# Uniform taming on the resolved conifold

The symplectic form of the resolved conifold bounds the squares of the lengths, in the coordinates,
of the vectors in complex lines, for each almost complex structure for which curves are counted.  On
a compact part this is continuity.  Near infinity the radial flow preserves the almost complex
structure, and it expands the form like the cone form, and lengths at most by the square root of
that factor.

## Main results

* `StatementNotions.CurveArea.exists_mul_norm_le`: the bound on a compact set.
* `StatementNotions.CurveArea.exists_abs_sub_le`: a form that is asymptotic to the cone form, near
  infinity.
* `StatementNotions.exists_uniform_tame`: the bound on the whole resolved conifold.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace StatementNotions

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest SkeinCount

namespace CurveArea

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : X → V}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] in
/-- Near a point the differential of a smooth map and an almost complex structure are, in
coordinates, continuous families of linear maps. -/
theorem exists_coordinates (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hJ : IsAlmostComplexStructure J)
    (x₀ : X) : ∃ (D : X → E →L[ℝ] V) (J' : X → E →L[ℝ] E), ContinuousAt D x₀ ∧
      ContinuousAt J' x₀ ∧ (∀ u : E, D x₀ u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x₀ u ∧
        D x₀ (J' x₀ u) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x₀ (J x₀ u)) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) x, ∃ u : E,
        D x u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v ∧
        D x (J' x u) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let C : X → E →L[ℝ] E := fun x =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x₀) (achart E x) x
  let C' : X → E →L[ℝ] E := fun x =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x) (achart E x₀) x
  let D : X → E →L[ℝ] V := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, V) id e
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e) x₀
  let J' : X → E →L[ℝ] E := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J x₀
  have hx₀ := mem_chart_source E x₀
  have hC : ∀ x ∈ (chartAt E x₀).source, ∀ u, C x (C' x u) = u := fun x hx u =>
    ((tangentBundleCore 𝓘(ℝ, E) X).coordChange_comp (achart E x) (achart E x₀) (achart E x) x
      ⟨⟨mem_chart_source E x, hx⟩, mem_chart_source E x⟩ u).trans
      ((tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x) x (mem_chart_source E x) u)
  have hD : ∀ x ∈ (chartAt E x₀).source, ∀ u, D x u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (C x u) := fun x hx u => by
    refine (congrArg (fun L => L u) (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) id e
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e) (x₀ := x₀) (x := x) hx (mem_univ _))).trans ?_
    rw [tangentBundleCore_coordChange_model_space]
    rfl
  have hJ' : ∀ x ∈ (chartAt E x₀).source, ∀ u : E, D x (J' x u) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x (C x u)) := fun x hx u =>
    (hD x hx _).trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x) ((congrArg (C x)
      (congrArg (fun L => L u) (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id J
        (x₀ := x₀) (x := x) hx hx))).trans (hC x hx (J x (C x u)))))
  have hC₀ : ∀ u, C x₀ u = u := fun u =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x₀) x₀ hx₀ u
  refine ⟨D, J', ((he x₀).mfderiv_const (m := ∞) (by simp)).continuousAt,
    ((contMDiffAt_hom_bundle _).1 (hJ.contMDiff x₀)).2.continuousAt, fun u => ⟨?_, ?_⟩, ?_⟩
  · exact (hD x₀ hx₀ u).trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x₀) (hC₀ u))
  · exact (hJ' x₀ hx₀ u).trans
      (congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x₀ (J x₀ w)) (hC₀ u))
  · filter_upwards [(chartAt E x₀).open_source.mem_nhds hx₀] with x hx v
    exact ⟨C' x v, (hD x hx _).trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x) (hC x hx v)),
      (hJ' x hx _).trans
        (congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x w)) (hC x hx v))⟩

/-- A two-form that is positive on the complex lines over a compact set is uniformly positive
there. -/
theorem exists_mul_norm_le (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hJ : IsAlmostComplexStructure J)
    {β : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β) {K : Set X} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < β (e x)
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v)]) :
    ∃ c > 0, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      c * ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v)‖ *
        ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v))‖ ≤ β (e x)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v)] := by
  refine hK.induction_on (p := fun s => ∃ c > 0, ∀ x ∈ s, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      c * ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v)‖ *
        ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v))‖ ≤ β (e x)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x (J x v)])
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, fun x hx => h x (hst hx)⟩) ?_ ?_
  · rintro s t ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    refine ⟨min c d, lt_min hc hd, fun x hx v => ?_⟩
    obtain hx | hx := hx
    · refine le_trans ?_ (h x hx v)
      gcongr
      exact min_le_left c d
    · refine le_trans ?_ (h' x hx v)
      gcongr
      exact min_le_right c d
  · intro x₀ hx₀
    obtain ⟨D, J', hD, hJ', h₀, hnear⟩ := exists_coordinates he hJ x₀
    let f : X × E → ℝ := fun p => β (e p.1) ![D p.1 p.2, D p.1 (J' p.1 p.2)]
    let g : X × E → ℝ := fun p => ‖D p.1 p.2‖ * ‖D p.1 (J' p.1 p.2)‖
    suffices h : ∃ c > 0, ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : E) 1, c * g (x, u) ≤ f (x, u) by
      obtain ⟨c, hc, h⟩ := h
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (h.and hnear), c, hc, fun x hx v => ?_⟩
      obtain ⟨u, hu, hu'⟩ := hx.2 v
      rw [← hu, ← hu']
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [map_zero, norm_zero, mul_zero, zero_mul]
        exact (ContinuousAlternatingMap.map_coord_zero _ 0 rfl).ge
      · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
        have h1 := hx.1 (‖u‖⁻¹ • u) (by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
        have hf : f (x, ‖u‖⁻¹ • u) = ‖u‖⁻¹ ^ 2 * β (e x) ![D x u, D x (J' x u)] := by
          have := (β (e x)).map_smul_univ (fun _ => ‖u‖⁻¹) ![D x u, D x (J' x u)]
          rw [Fin.prod_univ_two, ← pow_two, smul_eq_mul] at this
          rw [← this]
          refine congrArg (β (e x)) (funext fun i => ?_)
          fin_cases i <;> simp
        have hg : g (x, ‖u‖⁻¹ • u) = ‖u‖⁻¹ ^ 2 * (‖D x u‖ * ‖D x (J' x u)‖) := by
          simp only [g, map_smul, norm_smul, norm_inv, norm_norm]
          ring
        rw [hf, hg] at h1
        have h2 : 0 < ‖u‖⁻¹ ^ 2 := by positivity
        refine le_of_mul_le_mul_left ?_ h2
        linarith
    refine (isCompact_sphere (0 : E) 1).induction_on
      (p := fun T => ∃ c > 0, ∀ᶠ x in 𝓝 x₀, ∀ u ∈ T, c * g (x, u) ≤ f (x, u))
      ⟨1, one_pos, by simp⟩ (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, h.mono fun x hx u hu =>
        hx u (hst hu)⟩) ?_ ?_
    · rintro s t ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      refine ⟨min c d, lt_min hc hd, ?_⟩
      filter_upwards [h, h'] with x hx hx' u hu
      have hg : 0 ≤ g (x, u) := by positivity
      obtain hu | hu := hu
      · exact (mul_le_mul_of_nonneg_right (min_le_left c d) hg).trans (hx u hu)
      · exact (mul_le_mul_of_nonneg_right (min_le_right c d) hg).trans (hx' u hu)
    · intro u₀ hu₀
      have hf₀ : 0 < f (x₀, u₀) := by
        have := hpos x₀ hx₀ u₀ (ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩)
        rwa [← (h₀ u₀).1, ← (h₀ u₀).2] at this
      have hg₀ : 0 ≤ g (x₀, u₀) := by positivity
      have hDu : ContinuousAt (fun p : X × E => D p.1 p.2) (x₀, u₀) :=
        (ContinuousAt.comp (f := Prod.fst) (x := (x₀, u₀)) hD continuousAt_fst).clm_apply
          continuousAt_snd
      have hJu : ContinuousAt (fun p : X × E => D p.1 (J' p.1 p.2)) (x₀, u₀) :=
        (ContinuousAt.comp (f := Prod.fst) (x := (x₀, u₀)) hD continuousAt_fst).clm_apply
          ((ContinuousAt.comp (f := Prod.fst) (x := (x₀, u₀)) hJ' continuousAt_fst).clm_apply
            continuousAt_snd)
      have hfc : ContinuousAt f (x₀, u₀) :=
        ContinuousAt.eval (hβ.continuousAt.comp (he.continuous.continuousAt.comp continuousAt_fst))
          (continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨hDu, hJu⟩))
      have hgc : ContinuousAt g (x₀, u₀) := hDu.norm.mul hJu.norm
      have hlt : f (x₀, u₀) / (g (x₀, u₀) + 1) * g (x₀, u₀) < f (x₀, u₀) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      have hev := (hgc.const_mul (f (x₀, u₀) / (g (x₀, u₀) + 1))).eventually_lt hfc hlt
      rw [nhds_prod_eq, eventually_prod_iff] at hev
      obtain ⟨pa, hpa, pb, hpb, h⟩ := hev
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hpb, _, div_pos hf₀ (by positivity),
        hpa.mono fun x hx u hu => (h hx hu).le⟩

end Compact

/-- The tangent vectors of the resolved conifold off its zero section come from the cotangent
bundle of the sphere. -/
theorem fderiv_conifoldInverse_mem {y w : Coord} (hy : y ∈ resolvedConifold) (h0 : y.2 ≠ 0)
    (hw : w ∈ resolvedConifoldTangent y) :
    fderiv ℝ conifoldInverse y w ∈ cotangentSphereTangent (conifoldInverse y) ∧
      fderiv ℝ conifoldMap (conifoldInverse y) (fderiv ℝ conifoldInverse y w) = w := by
  obtain ⟨c, rfl, hc, hcv⟩ := (mem_resolvedConifoldTangent_iff_exists_curve hy w).1 hw
  have hi := ((contDiffAt_conifoldInverse h0).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ resolvedConifold \ zeroSection := by
    filter_upwards [hc, (continuousAt_snd.comp hcv.continuousAt).eventually_ne h0] with t h h'
    exact ⟨h, fun h1 => h' h1.2⟩
  have hd := hi.comp_hasDerivAt 0 hcv
  have hm := (conifoldMap_conifoldInverse hev.self_of_nhds)
  constructor
  · have := fderiv_mem_cotangentSphereTangent hd.differentiableAt
      (hev.mono fun t ht => (conifoldMap_conifoldInverse ht).1) 1
    rwa [fderiv_apply_one_eq_deriv, hd.deriv] at this
  · have h1 := ((contDiffAt_conifoldMap hm.1 hm.2.1).differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp_hasDerivAt 0 hd).congr_of_eventuallyEq (hev.mono fun t ht =>
      (conifoldMap_conifoldInverse ht).2.2.symm)).unique hcv

/-- The radial flow maps tangent vectors to tangent vectors. -/
theorem flow_mem_tangent {y v : Coord} (hv : v ∈ resolvedConifoldTangent y) (s : ℝ) :
    conifoldFlow s v ∈ resolvedConifoldTangent (conifoldFlow s y) := by
  refine ⟨flow_mem hv.1 s, hv.2.1, ?_⟩
  have h (A W : Matrix (Fin 2) (Fin 2) ℂ) :
      A * (Real.exp (s / 2) • W) = Real.exp (s / 2) • (A * W) :=
    Matrix.mul_smul A _ W
  exact (congrArg₂ (· + ·) (h _ _) (h _ _)).trans ((smul_add _ _ _).symm.trans
    (congrArg (Real.exp (s / 2) • ·) hv.2.2))

/-- The radial flow is a flow. -/
theorem flow_flow (s t : ℝ) (y : Coord) :
    conifoldFlow s (conifoldFlow t y) = conifoldFlow (s + t) y :=
  Prod.ext rfl (by simp [conifoldFlow, smul_smul, ← Real.exp_add, add_div])

/-- The radial flow for a time that is not negative expands by at most the square root of the factor
of the cone form. -/
theorem norm_flow_le {s : ℝ} (hs : 0 ≤ s) (v : Coord) :
    ‖conifoldFlow s v‖ ≤ Real.exp (s / 2) * ‖v‖ := by
  refine max_le ?_ ?_
  · exact (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (by positivity)))
  · rw [conifoldFlow, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    exact norm_snd_le v

/-- The radial flow multiplies the cone form by `e ^ s`. -/
theorem coneForm_flow (s : ℝ) (v w : Coord) :
    coneForm ![conifoldFlow s v, conifoldFlow s w] = Real.exp s * coneForm ![v, w] := by
  have h : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [coneForm_apply, coneForm_apply, h]
  simp only [conifoldFlow]
  generalize Real.exp (s / 2) = r
  simp [Fin.sum_univ_two]
  ring

/-- Far out a form that is asymptotic to the cone form is close to it, up to the factor by which
the radial flow expands: the case of the unit covectors. -/
theorem exists_abs_sub_le_two {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsAsymptoticToConeForm η) : ∃ ε > 0, ∃ C ≥ 0, ∀ y ∈ resolvedConifold, level y = 2 →
      ∀ v ∈ resolvedConifoldTangent y, ∀ w ∈ resolvedConifoldTangent y, ∀ s ≥ 0,
        |η (conifoldFlow s y) ![conifoldFlow s v, conifoldFlow s w] -
          Real.exp s * coneForm ![v, w]| ≤ C * Real.exp ((1 - ε) * s) * (‖v‖ * ‖w‖) := by
  obtain ⟨ε, hε, h⟩ := hη
  obtain ⟨C, hC⟩ := h 0
  have hK : IsCompact {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
    refine ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).of_isClosed_subset ?_
      (fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2⟩)
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hcont : ContinuousOn (fun a => ‖fderiv ℝ conifoldInverse (conifoldMap a)‖)
      {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := fun a ha => by
    have h0 : a.2 ≠ 0 := fun h => by simpa [h] using ha.2
    have hm := conifoldMap_mem ha.1 h0
    exact ((((contDiffAt_conifoldInverse fun e => hm.2 ⟨hm.1, e⟩).fderiv_right (m := 0)
      (by simp)).continuousAt.comp
        (contDiffAt_conifoldMap ha.1 h0).continuousAt).norm).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  refine ⟨ε, hε, |C| * M ^ 2, by positivity, fun y hy hl v hv w hw s hs => ?_⟩
  have hy0 : y.2 ≠ 0 := fun h => by simp [level, h] at hl
  obtain ⟨ha, ha0, hay⟩ := conifoldMap_conifoldInverse (x := y) ⟨hy, fun h => hy0 h.2⟩
  obtain ⟨hu, huv⟩ := fderiv_conifoldInverse_mem hy hy0 hv
  obtain ⟨hu', huw⟩ := fderiv_conifoldInverse_mem hy hy0 hw
  have ha2 : ‖(conifoldInverse y).2‖ = 1 := by
    have := sum_normSq_conifoldMap ha ha0
    rw [hay] at this
    rw [level, this] at hl
    linarith
  have hM' : ‖fderiv ℝ conifoldInverse y‖ ≤ M := by
    simpa only [hay] using hM (mem_image_of_mem _ ⟨ha, ha2⟩)
  generalize conifoldInverse y = a at ha ha0 hay hu huv hu' huw ha2
  have hs1 : liouvilleFlow s a ∈ cotangentSphere :=
    ⟨ha.1, by simp [liouvilleFlow, real_inner_smul_right, ha.2]⟩
  have hs0 : (liouvilleFlow s a).2 ≠ 0 := smul_ne_zero (Real.exp_pos s).ne' ha0
  have ht : ∀ u ∈ cotangentSphereTangent a,
      liouvilleFlow s u ∈ cotangentSphereTangent (liouvilleFlow s a) := fun u hu => ⟨hu.1, by
    simp only [liouvilleFlow, real_inner_smul_right, ← mul_add, hu.2, mul_zero]⟩
  have key := conifoldDiscrepancy_tangent η hs1 hs0 (ht _ hu) (ht _ hu')
  rw [← coneForm_conifoldMap _ _ _ hs1 hs0 (ht _ hu) (ht _ hu'),
    fderiv_conifoldMap_liouvilleFlow s ha ha0, fderiv_conifoldMap_liouvilleFlow s ha ha0,
    conifoldMap_liouvilleFlow, hay, huv, huw, coneForm_flow] at key
  let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (Real.exp s • ContinuousLinearMap.snd ℝ _ _)
  have hL : ∀ b, liouvilleFlow s b = fderiv ℝ (liouvilleFlow s) a b := fun b =>
    (DFunLike.congr_fun (L.hasFDerivAt (x := a)).fderiv b).symm
  rw [← key, hL (fderiv ℝ conifoldInverse y v), hL (fderiv ℝ conifoldInverse y w),
    ← pullbackTwoForm_apply, ← Real.norm_eq_abs]
  refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
  have h1 := hC s hs a ha ha2
  rw [norm_iteratedFDeriv_zero] at h1
  rw [Fin.prod_univ_two]
  have h2 (v : Coord) : ‖fderiv ℝ conifoldInverse y v‖ ≤ M * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  refine (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
    (mul_le_mul (h2 v) (h2 w) (norm_nonneg _) ((norm_nonneg _).trans (h2 v))) (by positivity)
    (by positivity)).trans_eq (by ring)

/-- Far out a form that is asymptotic to the cone form is close to it, up to the factor by which
the radial flow expands. -/
theorem exists_abs_sub_le {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsAsymptoticToConeForm η)
    {R : ℝ} (hR : 2 ≤ R) : ∃ ε > 0, ∃ C ≥ 0, ∀ y ∈ resolvedConifold, level y = R →
      ∀ v ∈ resolvedConifoldTangent y, ∀ w ∈ resolvedConifoldTangent y, ∀ s ≥ 0,
        |η (conifoldFlow s y) ![conifoldFlow s v, conifoldFlow s w] -
          Real.exp s * coneForm ![v, w]| ≤ C * Real.exp ((1 - ε) * s) * (‖v‖ * ‖w‖) := by
  obtain ⟨ε, hε, C, hC0, hC⟩ := exists_abs_sub_le_two hη
  obtain ⟨t, ht, rfl⟩ : ∃ t ≥ 0, Real.exp t * 2 = R :=
    ⟨Real.log (R / 2), Real.log_nonneg (by linarith), by
      rw [Real.exp_log (by linarith), div_mul_cancel₀ _ two_ne_zero]⟩
  refine ⟨ε, hε, C * Real.exp ((1 - ε) * t), by positivity, fun y hy hl v hv w hw s hs => ?_⟩
  have key := hC (conifoldFlow (-t) y) (flow_mem hy _)
    (by rw [level_flow, hl, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    _ (flow_mem_tangent hv _) _ (flow_mem_tangent hw _) (s + t) (by positivity)
  rw [coneForm_flow, flow_flow, flow_flow, flow_flow, add_neg_cancel_right, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel_right] at key
  have h (v : Coord) : ‖conifoldFlow (-t) v‖ ≤ ‖v‖ := by
    refine max_le (norm_fst_le v) ?_
    rw [conifoldFlow, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans
      (norm_snd_le v)
  refine key.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (h v) (h w) (norm_nonneg _)
    (norm_nonneg _)) (by positivity)).trans_eq ?_)
  rw [mul_add, Real.exp_add]
  ring

/-- A Hermitian form that is not negative is positive on the vectors that are not in its kernel. -/
theorem pos_of_nonneg {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {b : V →L[ℝ] V →L[ℝ] ℝ} {D : E →L[ℝ] V}
    {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v) (halt : ∀ v w, b v w = -b w v)
    (hinv : ∀ v w, b (D (A v)) (D (A w)) = b (D v) (D w)) (hnn : ∀ v, 0 ≤ b (D v) (D (A v)))
    {v u : E} (h : b (D v) (D u) ≠ 0) : 0 < b (D v) (D (A v)) := by
  refine (hnn v).lt_of_ne fun h0 => ?_
  have h1 : b (D (A u)) (D (A v)) = -b (D v) (D u) := by rw [hinv, halt]
  have h2 (t : ℝ) : b (D (A u + t • v)) (D (A (A u + t • v))) =
      b (D (A u)) (D (A (A u))) - 2 * t * b (D v) (D u) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, ← h0, hA, map_neg]
    ring
  have h3 := h2 ((b (D (A u)) (D (A (A u))) + 1) / (2 * b (D v) (D u))) ▸ hnn _
  rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, div_mul_cancel₀ _ h] at h3
  linarith

/-- The level bounds the length of the matrix. -/
theorem norm_snd_sq_le (y : Coord) : ‖y.2‖ ^ 2 ≤ 2 * level y := by
  refine (Real.le_sqrt (norm_nonneg _) (mul_nonneg two_pos.le (level_nonneg y))).1
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_)
  rw [level, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, ← Complex.normSq_eq_norm_sq]
  exact (Finset.single_le_sum (f := fun j => Complex.normSq (y.2 i j))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (y.2 i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

section Conifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsAsymptoticToConeForm η) {e : X → Coord}
  {σ : SymplecticForm 𝓘(ℝ, E) X} (he : IsResolvedConifold η e σ)
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

include he in
/-- The radial flow moves a vector at a point of the resolved conifold to one at another point. -/
theorem exists_flow (x : X) (s : ℝ) : ∃ y, e y = conifoldFlow s (e x) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x, ∃ w : TangentSpace 𝓘(ℝ, E) y,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y w =
        conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨y, hy⟩ := he.range_eq.ge (flow_mem (he.range_eq.le (mem_range_self x)) s)
  refine ⟨y, hy, fun v => (range_mfderiv_eq he.isSmoothEmbedding he.range_eq y).ge ?_⟩
  rw [hy]
  exact flow_mem_tangent
    ((range_mfderiv_eq he.isSmoothEmbedding he.range_eq x).le (mem_range_self v)) s

include hη he in
/-- Near infinity the cone form is positive on the complex lines. -/
theorem coneForm_pos (hJ : IsConifoldStructure e σ J) {x : X} (hl : 2 ≤ level (e x))
    (hx : ∀ s ≥ 0, ∀ y, e y = conifoldFlow s (e x) → ∀ v w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y w = conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y (J y w) =
          conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)))
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) :
    0 < coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)] := by
  have hm (v : TangentSpace 𝓘(ℝ, E) x) :=
    (range_mfderiv_eq he.isSmoothEmbedding he.range_eq x).le (mem_range_self v)
  have hex := he.range_eq.le (mem_range_self x)
  obtain ⟨ε, hε, C, hC0, hC⟩ := exists_abs_sub_le hη hl
  have hlim (v w : TangentSpace 𝓘(ℝ, E) x) : Tendsto (fun s => Real.exp (-s) *
      η (conifoldFlow s (e x)) ![conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v),
        conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w)]) atTop
      (𝓝 (coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w])) := by
    have h0 : Tendsto (fun s => C * Real.exp (-(ε * s)) *
        (‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ *
          ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w)‖)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
      simpa using (h1.const_mul C).mul_const _
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun s =>
      norm_nonneg _) ?_ h0)
    filter_upwards [eventually_ge_atTop 0] with s hs
    have h2 := hC (e x) hex rfl _ (hm v) _ (hm w) s hs
    generalize η (conifoldFlow s (e x)) ![conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v),
      conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w)] = a at h2 ⊢
    generalize coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w] = b at h2 ⊢
    have h3 : Real.exp (-s) * a - b = Real.exp (-s) * (a - Real.exp s * b) := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h3, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
    rw [show -(ε * s) = -s + (1 - ε) * s by ring, Real.exp_add]
    ring
  let D : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x
  let A : E →L[ℝ] E := J x
  obtain ⟨u, hu⟩ := (range_mfderiv_eq he.isSmoothEmbedding he.range_eq x).ge
    (complexStructure_mem_tangent (hm v))
  have h := pos_of_nonneg (b := pairing (fun _ => coneForm) (e x)) (D := D) (A := A)
    (fun v => DFunLike.congr_fun (hJ.comp_self x) v) (pairing_swap _ _) (fun v w => ?_)
    (fun v => ?_) (v := v) (u := u) ?_
  · rwa [pairing_apply] at h
  · rw [pairing_apply, pairing_apply]
    refine tendsto_nhds_unique_of_eventuallyEq (hlim (J x v) (J x w)) (hlim v w) ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    obtain ⟨y, hy, hyv⟩ := exists_flow he x s
    obtain ⟨v', hv'⟩ := hyv v
    obtain ⟨w', hw'⟩ := hyv w
    have h1 := hJ.form_apply y v' w'
    rw [he.form_apply, he.form_apply, hx s hs y hy v v' hv', hx s hs y hy w w' hw', hv', hw',
      hy] at h1
    rw [h1]
  · rw [pairing_apply]
    refine ge_of_tendsto (hlim v (J x v)) ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    obtain ⟨y, hy, hyv⟩ := exists_flow he x s
    obtain ⟨v', hv'⟩ := hyv v
    have h1 : 0 ≤ σ.toFun y ![v', J y v'] := by
      rcases eq_or_ne v' 0 with h | h
      · rw [h]
        exact (ContinuousAlternatingMap.map_coord_zero _ 0 rfl).ge
      · exact (hJ.isTamed y v' h).le
    rw [he.form_apply, hx s hs y hy v v' hv', hv', hy] at h1
    exact mul_nonneg (Real.exp_pos _).le h1
  · rw [pairing_apply, show D u = complexStructure (e x) (D v) from hu,
      show coneForm ![D v, complexStructure (e x) (D v)] = level (D v) by
        rw [coneForm_apply]
        simp [level, complexStructure, Complex.normSq_apply]]
    intro h0
    have h1 := norm_snd_sq_le (D v)
    rw [h0, mul_zero] at h1
    refine hv (he.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) x
      ((eq_zero_of_snd_eq_zero (fun h => ?_) (hm v) (norm_eq_zero.1 ((pow_eq_zero_iff
        two_ne_zero).1 (h1.antisymm (sq_nonneg _))))).trans (map_zero _).symm))
    simp [level, h] at hl
    linarith

end Conifold

end CurveArea

open CurveArea

/-- **Uniform taming**: the symplectic form of the resolved conifold bounds the product of the
lengths of a vector and its multiple by `J`, for each almost complex structure `J` for which curves
are counted. -/
theorem exists_uniform_tame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsAsymptoticToConeForm η) {e : X → Coord} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold η e σ)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsConifoldStructure e σ J) : ∃ c > 0, ∀ x v,
    c * ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ *
      ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v))‖ ≤ σ.toFun x ![v, J x v] := by
  have hs := he.isSmoothEmbedding
  have hc : Continuous fun x => level (e x) :=
    contDiff_level.continuous.comp hs.isEmbedding.continuous
  obtain ⟨K, hK, hKJ⟩ := hJ.exists_isCompact
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
  obtain ⟨R, hR, hBR⟩ : ∃ R ≥ 2, B < R :=
    ⟨max 2 (B + 1), le_max_left _ _, (lt_add_one B).trans_le (le_max_right _ _)⟩
  have hout : ∀ x, level (e x) = R → x ∉ K := fun x hx hxK => by
    linarith [hB (mem_image_of_mem _ hxK)]
  have hcomp (r : ℝ) : IsCompact {x | level (e x) ≤ r} := by
    refine (isCompact_preimage_closedBall hs he.range_eq (1 + 2 * r)).of_isClosed_subset
      (isClosed_le hc continuous_const) fun x hx => mem_closedBall_zero_iff.2 ?_
    have h1 := norm_fst_le_one (he.range_eq.le (mem_range_self x))
    have h2 := norm_snd_sq_le (e x)
    have h3 := level_nonneg (e x)
    have h4 : level (e x) ≤ r := hx
    exact max_le (by linarith) (by nlinarith [sq_nonneg (‖(e x).2‖ - 1)])
  obtain ⟨c₁, hc₁, h₁⟩ := exists_mul_norm_le hs.contMDiff hJ.toIsAlmostComplexStructure
    (β := fun _ => coneForm) continuous_const
    ((hcomp R).of_isClosed_subset (isClosed_eq hc continuous_const) fun x hx => hx.le)
    fun x hx v hv => coneForm_pos hη he hJ (hR.trans_eq hx.symm) (hKJ x (hout x hx)) hv
  obtain ⟨ε, hε, C, hC0, hC⟩ := exists_abs_sub_le hη hR
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s ≥ s₀, C * Real.exp (-(ε * s)) ≤ c₁ / 2 ∧ 0 ≤ s := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hε)).const_mul C
    rw [mul_zero] at h
    exact eventually_atTop.1 ((h.eventually_le_const (half_pos hc₁)).and (eventually_ge_atTop 0))
  obtain ⟨c₂, hc₂, h₂⟩ := exists_mul_norm_le hs.contMDiff hJ.toIsAlmostComplexStructure
    he.isKahlerForm.1.continuous (hcomp (Real.exp s₀ * R)) fun x _ v hv =>
      (hJ.isTamed x v hv).trans_eq (he.form_apply x v (J x v))
  refine ⟨min (c₁ / 2) c₂, lt_min (half_pos hc₁) hc₂, fun x v => ?_⟩
  rcases le_or_gt (level (e x)) (Real.exp s₀ * R) with hl | hl
  · rw [he.form_apply]
    refine le_trans ?_ (h₂ x hl v)
    gcongr
    exact min_le_right _ _
  obtain ⟨s, hss, hls⟩ : ∃ s ≥ s₀, level (e x) = Real.exp s * R := by
    have hR0 : 0 < R := by linarith
    have hx0 : 0 < level (e x) := (by positivity : 0 < Real.exp s₀ * R).trans hl
    exact ⟨Real.log (level (e x) / R), (Real.le_log_iff_exp_le (by positivity)).2
      ((le_div_iff₀ hR0).2 hl.le), by
        rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hR0.ne']⟩
  obtain ⟨hCs, hs0⟩ := hs₀ s hss
  obtain ⟨y, hy, hyv⟩ := exists_flow he x (-s)
  obtain ⟨w, hw⟩ := hyv v
  have hly : level (e y) = R := by
    rw [hy, level_flow, hls, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hinv (z : Coord) : conifoldFlow s (conifoldFlow (-s) z) = z := by
    simpa only [neg_neg] using flow_neg_flow (-s) z
  have hxy : e x = conifoldFlow s (e y) := by rw [hy, hinv]
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v =
      conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y w) :=
    (hinv _).symm.trans (congrArg (conifoldFlow s) hw.symm)
  have hJv := hKJ y (hout y hly) s hs0 x hxy w v hv
  have hm (v : TangentSpace 𝓘(ℝ, E) y) :=
    (range_mfderiv_eq hs he.range_eq y).le (mem_range_self v)
  have h3 := hC (e y) (he.range_eq.le (mem_range_self y)) hly _ (hm w) _ (hm (J y w)) s hs0
  have h4 := h₁ y hly w
  have key (ξ ζ : Coord) (a b : ℝ) (ha : |a - Real.exp s * b| ≤
      C * Real.exp ((1 - ε) * s) * (‖ξ‖ * ‖ζ‖)) (hb : c₁ * ‖ξ‖ * ‖ζ‖ ≤ b) :
      min (c₁ / 2) c₂ * ‖conifoldFlow s ξ‖ * ‖conifoldFlow s ζ‖ ≤ a := by
    have h5 : C * Real.exp ((1 - ε) * s) * (‖ξ‖ * ‖ζ‖) ≤
        Real.exp s * (c₁ / 2 * (‖ξ‖ * ‖ζ‖)) := by
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCs
        (by positivity : 0 ≤ ‖ξ‖ * ‖ζ‖)) (Real.exp_pos s).le)
      rw [show (1 - ε) * s = s + -(ε * s) by ring, Real.exp_add]
      ring
    have h6 : Real.exp s * (c₁ * ‖ξ‖ * ‖ζ‖) ≤ Real.exp s * b := by gcongr
    have h7 : min (c₁ / 2) c₂ * ‖conifoldFlow s ξ‖ * ‖conifoldFlow s ζ‖ ≤
        c₁ / 2 * (Real.exp (s / 2) * ‖ξ‖) * (Real.exp (s / 2) * ‖ζ‖) := by
      gcongr
      · exact min_le_left _ _
      · exact norm_flow_le hs0 ξ
      · exact norm_flow_le hs0 ζ
    have h8 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
      rw [← Real.exp_add, add_halves]
    have h9 := (abs_le.1 ha).1
    rw [← h8] at h5 h6 h9
    nlinarith
  rw [he.form_apply, hv, hJv, hxy]
  exact key _ _ _ _ h3 h4

end StatementNotions

/-
Strictly plurisubharmonic functions from functions with pseudoconvex levels.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.Manifold.CurveSmoothing
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold3.SteinFillable.CriticalLevi
import Canon.Lemmas.Manifold3.SteinFillable.LeviChart

/-!
# Functions with pseudoconvex levels

A Morse function on a compact complex surface with boundary, whose levels are strictly pseudoconvex
away from the critical points, becomes strictly plurisubharmonic by a small change near the critical
points and the composition with an exponential function.

## Main results

* `Manifold3.SteinFillable.eventually_isStrictlyPlurisubharmonicAt_exp`
* `Manifold3.SteinFillable.eventually_isLeviPositiveAt_add_mul`
* `Manifold3.SteinFillable.exists_isSteinDomain`
-/

open scoped Manifold Topology ContDiff
open Set Filter FurtherNotions.VanishingExt

namespace Manifold3.SteinFillable

/-- The Levi form of the exponential of a function. -/
theorem fderiv_fderiv_exp {g : ℂ × ℂ → ℝ} {z : ℂ × ℂ} (hg : ContDiffAt ℝ 2 g z) (K : ℝ)
    (v : ℂ × ℂ) : fderiv ℝ (fderiv ℝ fun y => Real.exp (K * g y)) z v v =
      K * Real.exp (K * g z) * (fderiv ℝ (fderiv ℝ g) z v v + K * fderiv ℝ g z v ^ 2) := by
  have h1 : fderiv ℝ (fun y => Real.exp (K * g y)) =ᶠ[𝓝 z]
      fun y => (K * Real.exp (K * g y)) • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by simp)] with y hy
    refine ((hy.differentiableAt two_ne_zero).hasFDerivAt.const_mul K).exp.fderiv.trans ?_
    rw [smul_smul, mul_comm]
  have h2 := ((hg.differentiableAt two_ne_zero).hasFDerivAt.const_mul K).exp.const_mul K
  have h3 := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  rw [h1.fderiv_eq, (h2.fun_smul h3).fderiv]
  simp
  ring

/-- The first two derivatives of the sum of a function and a multiple of another one. -/
theorem fderiv_add_const_mul {g r : ℂ × ℂ → ℝ} {z : ℂ × ℂ} (hg : ContDiffAt ℝ 2 g z)
    (hr : ContDiffAt ℝ 2 r z) (ε : ℝ) :
    fderiv ℝ (fun y => g y + ε * r y) z = fderiv ℝ g z + ε • fderiv ℝ r z ∧
      fderiv ℝ (fderiv ℝ fun y => g y + ε * r y) z =
        fderiv ℝ (fderiv ℝ g) z + ε • fderiv ℝ (fderiv ℝ r) z := by
  have h1 : fderiv ℝ (fun y => g y + ε * r y) =ᶠ[𝓝 z] fun y => fderiv ℝ g y + ε • fderiv ℝ r y := by
    filter_upwards [hg.eventually (by simp), hr.eventually (by simp)] with y h2 h3
    exact ((h2.differentiableAt two_ne_zero).hasFDerivAt.add
      ((h3.differentiableAt two_ne_zero).hasFDerivAt.const_mul ε)).fderiv
  have h2 := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := ((hr.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨h1.self_of_nhds, h1.fderiv_eq.trans (h2.fun_add (h3.fun_const_smul ε)).fderiv⟩

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
  {f ρ : V → ℝ}

/-- A function on a compact set with pseudoconvex levels has a strictly plurisubharmonic
exponential. -/
theorem eventually_isStrictlyPlurisubharmonicAt_exp (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    {S : Set V} (hS : IsCompact S) (h : ∀ x ∈ S, IsLeviPositiveAt f f x) :
    ∀ᶠ K in atTop, ∀ x ∈ S,
      IsSteinFillable.IsStrictlyPlurisubharmonicAt (fun y => Real.exp (K * f y)) x := by
  refine hS.eventually_forall_of_forall_prod fun x hx => ?_
  set e := chartAt (ℂ × ℂ) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have h1 : Tendsto (fun q : ℝ × V => (q.1, fderiv ℝ (f ∘ e.symm) (e q.2),
      fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e q.2))) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 _) :=
    tendsto_id.prodMap (continuousAt_fderiv_chartAt hf x)
  filter_upwards [h1.eventually (h x hx).eventually_add, tendsto_fst.eventually
    (eventually_gt_atTop 0), tendsto_snd.eventually (e.open_source.mem_nhds hxe)]
    with ⟨K, y⟩ hK hK0 hy
  replace hK0 : 0 < K := hK0
  have h2 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ fun y => Real.exp (K * f y) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hf
  have h3 : ContDiffAt ℝ 2 (f ∘ e.symm) (e y) :=
    (contDiffAt_comp_chartAt_symm hf hy).of_le (by norm_cast)
  rw [isStrictlyPlurisubharmonicAt_iff, isLeviPositiveAt_iff contMDiff_const h2 hy]
  intro v hv _ _
  have h4 := mul_pos (mul_pos hK0 (Real.exp_pos (K * (f ∘ e.symm) (e y)))) (hK v hv)
  refine h4.trans_eq (Eq.trans ?_ (congrArg₂ (· + ·) (fderiv_fderiv_exp h3 K v)
    (fderiv_fderiv_exp h3 K (Complex.I • v))).symm)
  ring

/-- **Perturbation of a function with pseudoconvex levels.**  Let the levels of `f` be pseudoconvex
at the regular points of the compact set `S`, and the critical points in `S` be non-degenerate and
interior points of `S`.  Let `q` be critical and strictly plurisubharmonic at these points.  Then
the Levi forms of the small perturbations `f + ε q` are positive on their complex tangencies at all
points of `S`. -/
theorem eventually_isLeviPositiveAt_add_mul {q : V → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hq : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ q) {S : Set V} (hS : IsCompact S)
    (hreg : ∀ x ∈ S, ¬Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x → IsLeviPositiveAt f f x)
    (hcrit : ∀ x ∈ S, Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x → S ∈ 𝓝 x ∧
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x ∧
      Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) q x ∧
      IsSteinFillable.IsStrictlyPlurisubharmonicAt q x) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ S,
      IsLeviPositiveAt (fun y => f y + ε * q y) (fun y => f y + ε * q y) x := by
  refine hS.eventually_forall_of_forall_prod fun x hx => ?_
  set e := chartAt (ℂ × ℂ) x with he
  have hxe : x ∈ e.source := mem_chart_source _ x
  obtain ⟨g, hg⟩ : ∃ g, g = f ∘ e.symm := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = q ∘ e.symm := ⟨_, rfl⟩
  have hg2 : ∀ y ∈ e.source, ContDiffAt ℝ 2 g (e y) := fun y hy =>
    hg ▸ (contDiffAt_comp_chartAt_symm hf hy).of_le (by norm_cast)
  have hr2 : ∀ y ∈ e.source, ContDiffAt ℝ 2 r (e y) := fun y hy =>
    hr ▸ (contDiffAt_comp_chartAt_symm hq hy).of_le (by norm_cast)
  suffices h : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (e x),
      IsLeviPositive (fderiv ℝ g p.2 + p.1 • fderiv ℝ r p.2)
        (fderiv ℝ (fderiv ℝ g) p.2 + p.1 • fderiv ℝ (fderiv ℝ r) p.2) by
    filter_upwards [(tendsto_id.prodMap (e.continuousAt hxe)).eventually h,
      tendsto_snd.eventually (e.open_source.mem_nhds hxe)] with ⟨ε, y⟩ hp hy
    have h1 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ fun y => f y + ε * q y :=
      hf.add ((contDiff_const.mul contDiff_id).contMDiff.comp hq)
    have h2 : (fun y => f y + ε * q y) ∘ e.symm = fun z => g z + ε * r z := by
      rw [hg, hr]
      rfl
    rw [isLeviPositiveAt_iff h1 h1 hy, h2, (fderiv_add_const_mul (hg2 y hy) (hr2 y hy) ε).1,
      (fderiv_add_const_mul (hg2 y hy) (hr2 y hy) ε).2]
    exact hp
  by_cases hc : Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x
  · obtain ⟨h1, h2, h3, h4⟩ := hcrit x hx hc
    rw [isNondegenerateCriticalPoint_iff_chartAt hf, ← he, ← hg] at h2
    rw [isCriticalPoint_iff_chartAt hq hxe, ← he, ← hr] at h3
    refine eventually_isLeviPositive_add_smul (hg2 x hxe) h2.1 h2.2 ?_ (hr2 x hxe) h3
      fun v hv _ _ => hr ▸ h4 v hv
    have h5 : Tendsto e.symm (𝓝[≠] e x) (𝓝 x) := by
      have h6 := (e.continuousAt_symm (e.map_source hxe)).tendsto
      rw [e.left_inv hxe] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    filter_upwards [SecondDerivative.eventually_fderiv_ne_zero (hg2 x hxe) h2.1 h2.2,
      h5.eventually h1, eventually_nhdsWithin_of_eventually_nhds
        (e.open_target.mem_nhds (e.map_source hxe))] with z hz hzS hze
    have h6 := e.map_target hze
    have h7 := hreg _ hzS fun h => hz (by
      rwa [isCriticalPoint_iff_chartAt hf h6, ← he, ← hg, e.right_inv hze] at h)
    rwa [isLeviPositiveAt_iff hf hf h6, ← he, ← hg, e.right_inv hze] at h7
  · have h1 := hreg x hx hc
    rw [IsLeviPositiveAt, ← he, ← hg] at h1
    have h2 := (hg2 x hxe).fderiv_right (m := 1) le_rfl
    have h3 := (hr2 x hxe).fderiv_right (m := 1) le_rfl
    have hc {W : Type} [TopologicalSpace W] {u : ℂ × ℂ → W} (hu : ContinuousAt u (e x)) :
        ContinuousAt (fun p : ℝ × (ℂ × ℂ) => u p.2) (0, e x) :=
      ContinuousAt.comp (x := ((0 : ℝ), e x)) hu continuousAt_snd
    have h4 : ContinuousAt (fun p : ℝ × (ℂ × ℂ) => (fderiv ℝ g p.2 + p.1 • fderiv ℝ r p.2,
        fderiv ℝ (fderiv ℝ g) p.2 + p.1 • fderiv ℝ (fderiv ℝ r) p.2)) (0, e x) :=
      ((hc h2.continuousAt).add (continuousAt_fst.smul (hc h3.continuousAt))).prodMk
        ((hc (h2.fderiv_right (m := 0) le_rfl).continuousAt).add
          (continuousAt_fst.smul (hc (h3.fderiv_right (m := 0) le_rfl).continuousAt)))
    have h5 := h4.eventually (p := fun p => IsLeviPositive p.1 p.2) (by
      convert h1.eventually using 3
      · exact ContinuousLinearMap.ext fun v => by simp
      · exact ContinuousLinearMap.ext fun v => by simp)
    rw [nhds_prod_eq] at h5
    exact h5.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl)

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- Strict plurisubharmonicity depends only on the function near the point. -/
theorem isStrictlyPlurisubharmonicAt_congr {x : V} (h : f =ᶠ[𝓝 x] ρ) :
    IsSteinFillable.IsStrictlyPlurisubharmonicAt f x ↔
      IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x := by
  have h1 : Tendsto (chartAt (ℂ × ℂ) x).symm (𝓝 (chartAt (ℂ × ℂ) x x)) (𝓝 x) := by
    have := ((chartAt (ℂ × ℂ) x).continuousAt_symm (mem_chart_target _ x)).tendsto
    rwa [(chartAt (ℂ × ℂ) x).left_inv (mem_chart_source _ x)] at this
  have h2 : f ∘ (chartAt (ℂ × ℂ) x).symm =ᶠ[𝓝 (chartAt (ℂ × ℂ) x x)]
    ρ ∘ (chartAt (ℂ × ℂ) x).symm := h1.eventually h
  rw [IsSteinFillable.IsStrictlyPlurisubharmonicAt, IsSteinFillable.IsStrictlyPlurisubharmonicAt,
    h2.fderiv.fderiv_eq]

/-- The square of the distance to a point, read in the chart there. -/
theorem exists_contMDiffOn_isStrictlyPlurisubharmonicAt (a : V) : ∃ p : V → ℝ,
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ p (chartAt (ℂ × ℂ) a).source ∧
      Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) p a ∧
        IsSteinFillable.IsStrictlyPlurisubharmonicAt p a := by
  let B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℂ ℂ) (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hB : ∀ v : ℂ × ℂ, v ≠ 0 → 0 < B v v := fun v hv => by
    have h1 : B v v = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 :=
      congrArg₂ (· + ·) (real_inner_self_eq_norm_sq v.1) (real_inner_self_eq_norm_sq v.2)
    rw [h1]
    by_contra! h2
    have h3 : ‖v.1‖ = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
    have h4 : ‖v.2‖ = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
    exact hv (Prod.ext (norm_eq_zero.1 h3) (norm_eq_zero.1 h4))
  set e := chartAt (ℂ × ℂ) a
  have hea : a ∈ e.source := mem_chart_source _ a
  let N : ℂ × ℂ → ℝ := fun z => B (z - e a) (z - e a)
  have hN : ContDiff ℝ ∞ N := by fun_prop
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (N ∘ e) e.source :=
    hN.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have h2 : (N ∘ e) ∘ e.symm =ᶠ[𝓝 (e a)] fun z => B (z - e a) (z - e a) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hea)] with z hz
    simp only [Function.comp_apply, e.right_inv hz, N]
  have h3 : fderiv ℝ (fun z => B (z - e a) (z - e a)) = fun z => (B + B.flip) (z - e a) := by
    funext z
    rw [fderiv_comp_sub (f := fun v => B v v), SecondDerivative.fderiv_bilin_self]
  refine ⟨N ∘ e, h1, ?_, fun v hv => ?_⟩
  · have h4 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e a :=
      (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hea)).mdifferentiableAt (n := ∞)
        (by simp)
    have h5 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) N (e a) :=
      hN.contMDiff.mdifferentiableAt (by simp)
    refine ⟨h5.comp a h4, ?_⟩
    rw [mfderiv_comp a h5 h4, mfderiv_eq_fderiv, show fderiv ℝ N (e a) = 0 from
      (congrFun h3 (e a)).trans (by simp only [sub_self, map_zero])]
    exact ContinuousLinearMap.zero_comp _
  · rw [h2.fderiv.fderiv_eq, h3, fderiv_comp_sub (f := B + B.flip), ContinuousLinearMap.fderiv]
    have := hB v hv
    have := hB (Complex.I • v) (smul_ne_zero Complex.I_ne_zero hv)
    simp only [add_apply, ContinuousLinearMap.flip_apply]
    linarith

/-- At finitely many points of an open set there is a smooth function with compact support in the
set that is critical and strictly plurisubharmonic. -/
theorem exists_isCriticalPoint_isStrictlyPlurisubharmonicAt [T2Space V] {C : Set V} (hC : C.Finite)
    {U : Set V} (hU : IsOpen U) (hCU : C ⊆ U) : ∃ q : V → ℝ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ q ∧
      HasCompactSupport q ∧ tsupport q ⊆ U ∧ ∀ x ∈ C,
        Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) q x ∧
          IsSteinFillable.IsStrictlyPlurisubharmonicAt q x := by
  induction C, hC using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, contMDiff_const, HasCompactSupport.zero, by simp, by simp⟩
  | @insert a C ha hC ih =>
    obtain ⟨q, hq, hqc, hqU, hqC⟩ := ih ((subset_insert _ _).trans hCU)
    obtain ⟨p, hp, hpa, hpa'⟩ := exists_contMDiffOn_isStrictlyPlurisubharmonicAt a
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, ℂ × ℂ))
      ((hU.inter hC.isClosed.isOpen_compl).mem_nhds ⟨hCU (mem_insert _ _), ha⟩)).ex_mem
    refine ⟨fun y => q y + χ y • (p y - q y), hq.add (χ.contMDiff_smul (hp.sub hq.contMDiffOn)),
      hqc.add χ.hasCompactSupport.smul_right, ?_, ?_⟩
    · refine closure_minimal (fun y hy => ?_) (isClosed_tsupport q |>.union
        (isClosed_tsupport χ)) |>.trans (union_subset hqU fun y hy => (hχ hy).1)
      by_contra h
      rw [mem_union, not_or] at h
      exact hy (by
        simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2])
    · have hgerm : ∀ x ∈ C, (fun y => q y + χ y • (p y - q y)) =ᶠ[𝓝 x] q := fun x hx => by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => (hχ h).2 hx] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      have hgerm' : (fun y => q y + χ y • (p y - q y)) =ᶠ[𝓝 a] p := by
        filter_upwards [χ.eventuallyEq_one] with y hy
        simp [hy]
      rintro x (rfl | hx)
      · rw [Manifold.isCriticalPoint_congr_of_eventuallyEq hgerm',
          isStrictlyPlurisubharmonicAt_congr hgerm']
        exact ⟨hpa, hpa'⟩
      · rw [Manifold.isCriticalPoint_congr_of_eventuallyEq (hgerm x hx),
          isStrictlyPlurisubharmonicAt_congr (hgerm x hx)]
        exact hqC x hx

/-- **Stein domains from Morse functions.**  Let `{f ≤ 1}` be compact, let the critical points of
`f` in it be non-degenerate and off the level `{f = 1}`, and let the levels be pseudoconvex at the
other points.  Then `{f ≤ 1}` is a Stein domain `{ρ ≤ c}`, and on the boundary the differential of
`ρ` is a positive multiple of that of `f`. -/
theorem exists_isSteinDomain [T2Space V] (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hcpt : IsCompact {x | f x ≤ 1})
    (hreg : ∀ x, f x ≤ 1 → ¬Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x → IsLeviPositiveAt f f x)
    (hcrit : ∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
      f x < 1 ∧ Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x) :
    ∃ (ρ : V → ℝ) (c k : ℝ), IsSteinFillable.IsSteinDomain ρ c ∧ 0 < k ∧
      {x | ρ x = c} = {x | f x = 1} ∧ ∀ x, f x = 1 →
        mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x = k • mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x := by
  have hU : IsOpen {x | f x < 1} := isOpen_lt hf.continuous continuous_const
  obtain ⟨q, hq, hqc, hqU, hqC⟩ := exists_isCriticalPoint_isStrictlyPlurisubharmonicAt
    (BordismPresentation.finite_setOf_isCriticalPoint_inter hf hcpt fun x hx h => (hcrit x hx h).2)
    hU fun x hx => (hcrit x hx.1 hx.2).1
  have h1 := eventually_isLeviPositiveAt_add_mul hf hq hcpt hreg fun x hx h =>
    ⟨mem_of_superset (hU.mem_nhds (hcrit x hx h).1) fun y (hy : f y < 1) => hy.le,
      (hcrit x hx h).2, hqC x ⟨hx, h⟩⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport q, f x + ε * q x < 1 := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (hqc.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_)
    have hc : Continuous fun p : ℝ × V => f p.2 + p.1 * q p.2 := by
      have := hf.continuous
      have := hq.continuous
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hqU hx))
  obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
  set F : V → ℝ := fun x => f x + ε * q x with hF
  have hFs : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ F :=
    hf.add ((contDiff_const.mul contDiff_id).contMDiff.comp hq)
  have hFq : ∀ x, x ∉ tsupport q → F x = f x := fun x hx => by
    simp [hF, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨K, hK, hK0⟩ := ((eventually_isStrictlyPlurisubharmonicAt_exp hFs hcpt h1).and
    (eventually_gt_atTop 0)).exists
  have hle : ∀ x, Real.exp (K * F x) ≤ Real.exp K ↔ f x ≤ 1 := fun x => by
    rw [Real.exp_le_exp, mul_le_iff_le_one_right hK0]
    by_cases hx : x ∈ tsupport q
    · exact iff_of_true (h2 x hx).le (hqU hx).le
    · rw [hFq x hx]
  have heq : ∀ x, Real.exp (K * F x) = Real.exp K ↔ f x = 1 := fun x => by
    rw [Real.exp_eq_exp, mul_eq_left₀ hK0.ne']
    by_cases hx : x ∈ tsupport q
    · exact iff_of_false (h2 x hx).ne (hqU hx).ne
    · rw [hFq x hx]
  have hd : ∀ x, f x = 1 → mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun x => Real.exp (K * F x)) x =
      (K * Real.exp K) • mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x := fun x hx => by
    have h3 : (fun x => Real.exp (K * F x)) =ᶠ[𝓝 x] (fun t => Real.exp (K * t)) ∘ f := by
      filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds fun h => (hqU h).ne hx] with y hy
      rw [hFq y hy, Function.comp_apply]
    have h4 : HasFDerivAt (fun t => Real.exp (K * t)) ((K * Real.exp K) • .id ℝ ℝ) (f x) := by
      have h5 := ((hasFDerivAt_id (f x)).const_mul K).exp
      rw [id_eq, hx, mul_one, smul_smul, mul_comm] at h5
      rwa [hx]
    exact h3.mfderiv_eq.trans
      (h4.hasMFDerivAt.comp x (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine ⟨fun x => Real.exp (K * F x), Real.exp K, K * Real.exp K, ⟨?_, ?_, fun x hx =>
    hK x ((hle x).1 hx), fun x hx h => ?_⟩, by positivity, ext heq, hd⟩
  · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hFs
  · exact (ext hle : {x | Real.exp (K * F x) ≤ Real.exp K} = {x | f x ≤ 1}) ▸ hcpt
  · have hx' := (heq x).1 hx
    rw [hd x hx'] at h
    refine (hcrit x hx'.le ⟨hf.mdifferentiableAt (by simp), ?_⟩).1.ne hx'
    exact (smul_eq_zero_iff_right (by positivity)).1 h

end Manifold3.SteinFillable

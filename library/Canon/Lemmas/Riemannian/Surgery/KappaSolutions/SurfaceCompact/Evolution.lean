/-
The evolution of the entropy of a Ricci flow of closed surfaces with positive curvature.
-/
import Canon.Lemmas.Riemannian.Global.CompactSupport
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.CurvatureMass
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceIdentities

/-!
# The entropy `∫ R log R` of surface flows

For `L = log R` on a closed surface:

* `Riemannian.Global.surfaceHarnack`: `Q = ΔL + R`.
* `Riemannian.Global.hessDefect`: `E = 2 |Hess L|² - (ΔL)²`, written by Bochner's formula without
  reference to charts, and nonnegative (`Riemannian.Global.hessDefect_eq`, `hessDefect_nonneg`).
* `Riemannian.IsRicciFlowOn.hasDerivWithinAt_area`, `hasDerivWithinAt_integral_scal`,
  `hasDerivWithinAt_surfaceEntropy`, `hasDerivWithinAt_entropyRate`: along the flow `area' = -∫ R`,
  `(∫ R)' = 0`, `(∫ R L)' = ∫ R Q` and `(∫ R Q)' = ∫ R Q² + ∫ R E`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
  {f h : M → ℝ} {F H : EuclideanSpace ℝ (Fin n) → ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- A function given by a coordinate expression on a chart agrees with it near each point. -/
theorem comp_symm_eventuallyEq_of_eqOn (hF : ∀ z ∈ e.target, f (e.symm z) = F z)
    (hy : y ∈ e.target) : f ∘ e.symm =ᶠ[𝓝 y] F :=
  (e.open_target.eventually_mem hy).mono fun z hz => hF z hz

/-- The Laplacian of a function given by a coordinate expression on a chart. -/
theorem lap_symm_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hF : ∀ z ∈ e.target, f (e.symm z) = F z)
    (hy : y ∈ e.target) : lap g f (e.symm y) = Coord.lap (chartMetric g.inner e) F y := by
  rw [lap_eq g he (e.map_target hy) (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    e.right_inv hy, Entropy.lap_congr (comp_symm_eventuallyEq_of_eqOn hF hy)]

/-- The inner product of differentials of functions given by coordinate expressions on a chart. -/
theorem gradInner_symm_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hF : ∀ z ∈ e.target, f (e.symm z) = F z)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hH : ∀ z ∈ e.target, h (e.symm z) = H z)
    (hy : y ∈ e.target) :
    gradInner g f h (e.symm y) = Coord.gradInner (chartMetric g.inner e) F H y := by
  rw [gradInner_eq g he (e.map_target hy) (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    (hh.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), e.right_inv hy]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl
    (congrArg₂ (· * ·) (Coord.pd_congr (comp_symm_eventuallyEq_of_eqOn hF hy) i)
      (Coord.pd_congr (comp_symm_eventuallyEq_of_eqOn hH hy) j))

/-- Where `u > 0`, the differential of `u` is `u` times that of `log u`. -/
theorem gradInner_eq_mul_gradInner_log {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) (h : M → ℝ) (x : M) :
    gradInner g u h x = u x * gradInner g (Real.log ∘ u) h x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hd := Coord.differentiableAt_of_contDiffOn c.open_target
    (contDiffOn_comp_symm (chart_mem_atlas _ x) hu) (chartPt_mem x)
  have hlog : HasDerivAt Real.log (u x)⁻¹ ((u ∘ c.symm) (chartPt x)) := by
    rw [Function.comp_apply, hl]
    exact Real.hasDerivAt_log (hpos x).ne'
  have e : gradInner g (Real.log ∘ u) h x = (u x)⁻¹ * gradInner g u h x := by
    rw [gradInner, Function.comp_assoc, Coord.gradInner_comp_left hd hlog]
    rfl
  rw [e, ← mul_assoc, mul_inv_cancel₀ (hpos x).ne', one_mul]

end Chart

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- Hamilton's Harnack quantity `Δ log R + R` of a surface. -/
noncomputable def surfaceHarnack (x : M) : ℝ :=
  lap g (Real.log ∘ scal g) x + scal g x

/-- `2 |Hess L|² - (ΔL)²` for `L = log R` on a surface, by Bochner's formula. -/
noncomputable def hessDefect (x : M) : ℝ :=
  lap g (gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g)) x
    - 2 * gradInner g (Real.log ∘ scal g) (lap g (Real.log ∘ scal g)) x
    - scal g x * gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) x
    - lap g (Real.log ∘ scal g) x ^ 2

variable {g} (hpos : ∀ x, 0 < scal g x)
include hpos

/-- The logarithm of a positive scalar curvature is smooth. -/
theorem contMDiff_log_scal : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ scal g) := fun z =>
  (Real.contDiffAt_log.2 (hpos z).ne').contMDiffAt.comp z (contMDiff_scal g z)

/-- The Harnack quantity is smooth. -/
theorem contMDiff_surfaceHarnack : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surfaceHarnack g) :=
  (contMDiff_lap g (contMDiff_log_scal hpos)).add (contMDiff_scal g)

/-- The defect of the Hessian is smooth. -/
theorem contMDiff_hessDefect : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (hessDefect g) := by
  have hL := contMDiff_log_scal hpos
  have hP := contMDiff_gradInner g hL hL
  exact (((contMDiff_lap g hP).sub
    (contMDiff_const.mul (contMDiff_gradInner g hL (contMDiff_lap g hL)))).sub
    ((contMDiff_scal g).mul hP)).sub ((contMDiff_lap g hL).pow 2)

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)}
  (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M)
include he

omit hpos in
/-- The logarithm of the scalar curvature in a chart. -/
theorem log_scal_symm (hy : y ∈ e.target) :
    (Real.log ∘ scal g) (e.symm y) = (Real.log ∘ Coord.scal (chartMetric g.inner e)) y := by
  simp only [Function.comp_apply, scal_eq g he (e.map_target hy), e.right_inv hy]

/-- The Harnack quantity in a chart. -/
theorem surfaceHarnack_symm (hy : y ∈ e.target) :
    surfaceHarnack g (e.symm y) = Coord.harnackQuantity (chartMetric g.inner e) y := by
  rw [surfaceHarnack, Coord.harnackQuantity,
    lap_symm_eq g he (contMDiff_log_scal hpos) (fun z hz => log_scal_symm he hz) hy,
    scal_eq g he (e.map_target hy), e.right_inv hy]

/-- **The defect in a chart** is `2 |Hess L|² - (ΔL)²`. -/
theorem hessDefect_eq (hy : y ∈ e.target) :
    hessDefect g (e.symm y) = 2 * Coord.tensorInner (chartMetric g.inner e)
        (Coord.hess (chartMetric g.inner e) (Real.log ∘ Coord.scal (chartMetric g.inner e)))
        (Coord.hess (chartMetric g.inner e) (Real.log ∘ Coord.scal (chartMetric g.inner e))) y
      - Coord.lap (chartMetric g.inner e) (Real.log ∘ Coord.scal (chartMetric g.inner e)) y ^ 2 := by
  set m := chartMetric g.inner e
  set L := Real.log ∘ Coord.scal m
  have hm : IsMetricOn m e.target := isMetricOn_chartMetric g he
  have hpos' : ∀ z ∈ e.target, 0 < Coord.scal m z := fun z hz => by
    have := hpos (e.symm z)
    rwa [scal_eq g he (e.map_target hz), e.right_inv hz] at this
  have hLs : ContDiffOn ℝ ∞ L e.target := Coord.contDiffOn_log_scal hm hpos'
  have hL := contMDiff_log_scal hpos
  have hLeq : ∀ z ∈ e.target, (Real.log ∘ scal g) (e.symm z) = L z := fun z hz =>
    log_scal_symm he hz
  have hlap : ∀ z ∈ e.target, lap g (Real.log ∘ scal g) (e.symm z) = Coord.lap m L z :=
    fun z hz => lap_symm_eq g he hL hLeq hz
  have hP : ∀ z ∈ e.target, gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) (e.symm z) =
      Coord.gradInner m L L z := fun z hz => gradInner_symm_eq g he hL hLeq hL hLeq hz
  rw [hessDefect, lap_symm_eq g he (contMDiff_gradInner g hL hL) hP hy,
    gradInner_symm_eq g he hL hLeq (contMDiff_lap g hL) hlap hy, hP y hy, hlap y hy,
    scal_eq g he (e.map_target hy), e.right_inv hy, Coord.bochner hm hLs hy]
  rw [Coord.tensorInner_eq_mul_trace hm hy (Coord.ric_eq_of_two hm hy)]
  change _ + 2 * (Coord.scal m y / 2 * Coord.gradInner m L L y) - _ - _ - _ = _
  ring

omit he in
/-- The defect of the Hessian is nonnegative. -/
theorem hessDefect_nonneg (x : M) : 0 ≤ hessDefect g x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  have h := hessDefect_eq hpos he (chartPt_mem (n := 2) x)
  rw [chartPt, (chartAt (EuclideanSpace ℝ (Fin 2)) x).left_inv (mem_chart_source _ x)] at h
  rw [h, sub_nonneg]
  exact_mod_cast Coord.sq_trace_le (isMetricOn_chartMetric g he) (chartPt_mem x) _

end Surface

end Global

namespace IsRicciFlowOn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)} {I : Set ℝ} {t : ℝ}

/-- The Harnack quantity of a positively curved surface flow is smooth in time and space. -/
theorem contDiffOn_surfaceHarnack_comp_symm (hg : IsRicciFlowOn g I)
    (hpos : ∀ s ∈ I, ∀ x, 0 < Global.scal (g s) x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Global.surfaceHarnack (g p.1) (e.symm p.2))
      (I ×ˢ e.target) := by
  have hG := (hg.isFlowOn_chart he).isMetricFamilyOn hg.ordConnected hg.nontrivial
  have hp : ∀ p ∈ I ×ˢ e.target, 0 < Coord.scal (chartMetric (g p.1).inner e) p.2 :=
    fun p hp => by
      have := hpos p.1 hp.1 (e.symm p.2)
      rwa [Global.scal_eq _ he (e.map_target hp.2), e.right_inv hp.2] at this
  exact ((hG.contDiffOn_lap (F := fun s => Real.log ∘ Coord.scal (chartMetric (g s).inner e))
    (hG.contDiffOn_scal.log fun p hp' => (hp p hp').ne')).add hG.contDiffOn_scal).congr
      fun p hp' => Global.surfaceHarnack_symm (hpos p.1 hp'.1) he hp'.2

/-- On a positively curved surface `∂ log R = Q + |d log R|²`. -/
theorem hasDerivWithinAt_log_scal (hg : IsRicciFlowOn g I)
    (hpos : ∀ s ∈ I, ∀ x, 0 < Global.scal (g s) x) (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun s => Real.log (Global.scal (g s) x)) (Global.surfaceHarnack (g t) x +
      Global.gradInner (g t) (Real.log ∘ Global.scal (g t)) (Real.log ∘ Global.scal (g t)) x)
      I t := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  have hy : Global.chartPt x ∈ e.target := Global.chartPt_mem x
  have hx : e.symm (Global.chartPt x) = x := e.left_inv (mem_chart_source _ x)
  have hp : ∀ s ∈ I, ∀ z ∈ e.target, 0 < Coord.scal (chartMetric (g s).inner e) z :=
    fun s hs z hz => by
      have := hpos s hs (e.symm z)
      rwa [Global.scal_eq _ he (e.map_target hz), e.right_inv hz] at this
  have h := (hg.isFlowOn_chart he).hasDerivWithinAt_log_scal hg.ordConnected hg.nontrivial hp ht hy
  have hL := Global.contMDiff_log_scal (hpos t ht)
  rw [← Global.surfaceHarnack_symm (hpos t ht) he hy, ← Global.gradInner_symm_eq (g t) he hL
    (fun z hz => Global.log_scal_symm he hz) hL
    (fun z hz => Global.log_scal_symm he hz) hy, hx] at h
  exact h

/-- **Evolution of the Harnack quantity**: `∂Q = ΔQ + 2⟨dL, dQ⟩ + Q² + E`. -/
theorem hasDerivWithinAt_surfaceHarnack (hg : IsRicciFlowOn g I)
    (hpos : ∀ s ∈ I, ∀ x, 0 < Global.scal (g s) x) (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun s => Global.surfaceHarnack (g s) x)
      (Global.lap (g t) (Global.surfaceHarnack (g t)) x +
        2 * Global.gradInner (g t) (Real.log ∘ Global.scal (g t)) (Global.surfaceHarnack (g t)) x +
        Global.surfaceHarnack (g t) x ^ 2 + Global.hessDefect (g t) x) I t := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  have hy : Global.chartPt x ∈ e.target := Global.chartPt_mem x
  have hx : e.symm (Global.chartPt x) = x := e.left_inv (mem_chart_source _ x)
  have hp : ∀ s ∈ I, ∀ z ∈ e.target, 0 < Coord.scal (chartMetric (g s).inner e) z :=
    fun s hs z hz => by
      have := hpos s hs (e.symm z)
      rwa [Global.scal_eq _ he (e.map_target hz), e.right_inv hz] at this
  have h := (hg.isFlowOn_chart he).hasDerivWithinAt_harnackQuantity hg.ordConnected hg.nontrivial
    hp ht hy
  have hL := Global.contMDiff_log_scal (hpos t ht)
  have hQ := Global.contMDiff_surfaceHarnack (hpos t ht)
  rw [← Global.surfaceHarnack_symm (hpos t ht) he hy, ← Global.hessDefect_eq (hpos t ht) he hy,
    ← Global.gradInner_symm_eq (g t) he hL
      (fun z hz => Global.log_scal_symm he hz) hQ
      (fun z hz => Global.surfaceHarnack_symm (hpos t ht) he hz) hy,
    ← Global.lap_symm_eq (g t) he hQ
      (fun z hz => Global.surfaceHarnack_symm (hpos t ht) he hz) hy, hx] at h
  refine h.congr (fun s hs => ?_) ?_
  · conv_lhs => rw [← hx]
    exact Global.surfaceHarnack_symm (hpos s hs) he hy
  · conv_lhs => rw [← hx]
    exact Global.surfaceHarnack_symm (hpos t ht) he hy

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- The area changes by `-∫ R`. -/
theorem hasDerivWithinAt_area (hg : IsRicciFlowOn g I) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => (Riemannian.volumeMeasure (g s)).real univ)
      (-∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) I t := by
  have h := hg.hasDerivWithinAt_integral_mul (φ := fun _ => (1 : ℝ)) contMDiff_const
    (HasCompactSupport.of_compactSpace _) ht
  simpa using h

/-- The total curvature of a closed surface is constant along the flow. -/
theorem hasDerivWithinAt_integral_scal (hg : IsRicciFlowOn g I) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => ∫ x, Global.scal (g s) x ∂(Riemannian.volumeMeasure (g s))) 0 I t := by
  have h := hg.hasDerivWithinAt_integral_mul_scal (φ := fun _ => (1 : ℝ)) contMDiff_const
    (HasCompactSupport.of_compactSpace _) ht
  simpa [Global.gradInner, Coord.gradInner, Coord.pd, Function.comp_def] using h

variable (hg : IsRicciFlowOn g I) (hpos : ∀ s ∈ I, ∀ x, 0 < Global.scal (g s) x)
include hg hpos

/-- **The entropy `∫ R log R` changes by `∫ R Q`.** -/
theorem hasDerivWithinAt_surfaceEntropy (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s => ∫ x, Global.scal (g s) x * Real.log (Global.scal (g s) x)
        ∂(Riemannian.volumeMeasure (g s)))
      (∫ x, Global.scal (g t) x * Global.surfaceHarnack (g t) x ∂(Riemannian.volumeMeasure (g t)))
      I t := by
  set G := g t
  have hL := Global.contMDiff_log_scal (hpos t ht)
  set L : M → ℝ := Real.log ∘ Global.scal G with hLdef
  set R := Global.scal G
  set Q := Global.surfaceHarnack G
  set P := Global.gradInner G L L
  set μ := Riemannian.volumeMeasure G
  have h := Global.hasDerivWithinAt_integral_of_isCompact
    (F := fun s x => Global.scal (g s) x * Real.log (Global.scal (g s) x))
    (F' := fun _ x => (Global.lap G R x + R x ^ 2) * L x + R x * (Q x + P x)) hg
    (fun e he => (hg.contDiffOn_scal_comp_symm he).mul ((hg.contDiffOn_scal_comp_symm he).log
      fun p hp => (hpos p.1 hp.1 _).ne'))
    isCompact_univ (fun _ _ x hx => absurd (mem_univ x) hx) ht
    fun x => (hg.hasDerivWithinAt_scal_of_two ht x).fun_mul (hg.hasDerivWithinAt_log_scal hpos ht x)
  refine h.congr_deriv ?_
  have hi : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    Global.integrable_of_hasCompactSupport G hF (HasCompactSupport.of_compactSpace _)
  have cR := (Global.contMDiff_scal G).continuous
  have cP := (Global.contMDiff_gradInner G hL hL).continuous
  have cQ := (Global.contMDiff_surfaceHarnack (hpos t ht)).continuous
  have cl := (Global.contMDiff_lap G (Global.contMDiff_scal G)).continuous
  have hgreen := Global.integral_mul_lap_of_hasCompactSupport G hL
    (HasCompactSupport.of_compactSpace L) (Global.contMDiff_scal G)
  have e : ∀ x, Global.gradInner G L R x = R x * P x := fun x => by
    rw [show Global.gradInner G L R x = Global.gradInner G R L x from
      Coord.gradInner_comm (Global.isMetricOn_chartG G x) _ _ _]
    exact Global.gradInner_eq_mul_gradInner_log G (Global.contMDiff_scal G) (hpos t ht) L x
  rw [integral_congr_ae (Eventually.of_forall e)] at hgreen
  rw [integral_congr_ae (g := fun x => L x * Global.lap G R x + (R x * P x + R x * Q x))
    (Eventually.of_forall fun x => by simp only [hLdef, Function.comp_apply]; ring),
    integral_add (f := fun x => L x * Global.lap G R x) (g := fun x => R x * P x + R x * Q x)
      (hi (hL.continuous.mul cl)) (hi ((cR.mul cP).add (cR.mul cQ))),
    integral_add (f := fun x => R x * P x) (g := fun x => R x * Q x)
      (hi (cR.mul cP)) (hi (cR.mul cQ)), hgreen]
  ring

/-- **The rate `∫ R Q` changes by `∫ R Q² + ∫ R E`.** -/
theorem hasDerivWithinAt_entropyRate (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s => ∫ x, Global.scal (g s) x * Global.surfaceHarnack (g s) x
        ∂(Riemannian.volumeMeasure (g s)))
      ((∫ x, Global.scal (g t) x * Global.surfaceHarnack (g t) x ^ 2
          ∂(Riemannian.volumeMeasure (g t))) +
        ∫ x, Global.scal (g t) x * Global.hessDefect (g t) x ∂(Riemannian.volumeMeasure (g t)))
      I t := by
  set G := g t
  have hL := Global.contMDiff_log_scal (hpos t ht)
  have hQ := Global.contMDiff_surfaceHarnack (hpos t ht)
  have hR := Global.contMDiff_scal G
  set L : M → ℝ := Real.log ∘ Global.scal G
  set R := Global.scal G
  set Q := Global.surfaceHarnack G
  set E := Global.hessDefect G
  set S := Global.gradInner G R Q
  set μ := Riemannian.volumeMeasure G
  have h := Global.hasDerivWithinAt_integral_of_isCompact
    (F := fun s x => Global.scal (g s) x * Global.surfaceHarnack (g s) x)
    (F' := fun _ x => (Global.lap G R x + R x ^ 2) * Q x +
      R x * (Global.lap G Q x + 2 * Global.gradInner G L Q x + Q x ^ 2 + E x)) hg
    (fun e he => (hg.contDiffOn_scal_comp_symm he).mul
      (hg.contDiffOn_surfaceHarnack_comp_symm hpos he))
    isCompact_univ (fun _ _ x hx => absurd (mem_univ x) hx) ht
    fun x => (hg.hasDerivWithinAt_scal_of_two ht x).fun_mul
      (hg.hasDerivWithinAt_surfaceHarnack hpos ht x)
  refine h.congr_deriv ?_
  have hi : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    Global.integrable_of_hasCompactSupport G hF (HasCompactSupport.of_compactSpace _)
  have cR := hR.continuous
  have cS := (Global.contMDiff_gradInner G hR hQ).continuous
  have cE := (Global.contMDiff_hessDefect (hpos t ht)).continuous
  have hg1 := Global.integral_mul_lap_of_hasCompactSupport G hQ
    (HasCompactSupport.of_compactSpace Q) hR
  have hg2 := Global.integral_mul_lap_of_hasCompactSupport G hR
    (HasCompactSupport.of_compactSpace R) hQ
  rw [integral_congr_ae (g := S) (Eventually.of_forall fun x => show Global.gradInner G Q R x = S x
    from Coord.gradInner_comm (Global.isMetricOn_chartG G x) _ _ _)] at hg1
  have e : ∀ x, R x * Global.gradInner G L Q x = S x := fun x =>
    (Global.gradInner_eq_mul_gradInner_log G hR (hpos t ht) Q x).symm
  rw [integral_congr_ae (g := fun x => (Q x * Global.lap G R x + S x) +
      ((R x * Global.lap G Q x + S x) + (R x * Q x ^ 2 + R x * E x)))
    (Eventually.of_forall fun x => by simp only [← e]; ring),
    integral_add (f := fun x => Q x * Global.lap G R x + S x)
      (g := fun x => (R x * Global.lap G Q x + S x) + (R x * Q x ^ 2 + R x * E x))
      (hi ((hQ.continuous.mul (Global.contMDiff_lap G hR).continuous).add cS))
      (hi (((cR.mul (Global.contMDiff_lap G hQ).continuous).add cS).add
        ((cR.mul (hQ.continuous.pow 2)).add (cR.mul cE)))),
    integral_add (f := fun x => R x * Global.lap G Q x + S x) (g := fun x => R x * Q x ^ 2 + R x * E x)
      (hi ((cR.mul (Global.contMDiff_lap G hQ).continuous).add cS))
      (hi ((cR.mul (hQ.continuous.pow 2)).add (cR.mul cE))),
    integral_add (f := fun x => Q x * Global.lap G R x)
      (hi (hQ.continuous.mul (Global.contMDiff_lap G hR).continuous)) (hi cS),
    integral_add (f := fun x => R x * Global.lap G Q x)
      (hi (cR.mul (Global.contMDiff_lap G hQ).continuous)) (hi cS),
    integral_add (f := fun x => R x * Q x ^ 2) (g := fun x => R x * E x)
      (hi (cR.mul (hQ.continuous.pow 2))) (hi (cR.mul cE)), hg1, hg2]
  ring

end IsRicciFlowOn

end Riemannian

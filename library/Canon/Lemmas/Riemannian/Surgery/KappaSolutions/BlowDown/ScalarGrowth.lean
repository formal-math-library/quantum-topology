/-
The growth of the largest scalar curvature of a kappa solution.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.MaximumPrinciple.CompleteFlow
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ScalarBounds

/-!
# The largest scalar curvature grows at most like the solution of `y' = y²`

* `Riemannian.KappaSolutions.IsKappaSolution.scal_le_div`: on a kappa solution of dimension three
  `R(a) ≤ K` gives `R(t) ≤ K / (1 - K (t - a))`.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

omit [T2Space M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- With nonnegative curvature in dimension three, `2 |Ric|² ≤ R²`. -/
theorem HasNonnegSectionalCurvature.two_mul_ricNormSq_le
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (hh : HasNonnegSectionalCurvature h) (x : M) :
    2 * Global.ricNormSq h x ≤ Global.scal h x ^ 2 := by
  have hm := Global.isMetricOn_chartG h x
  obtain ⟨-, h2, -⟩ := ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg hm
    (Global.chartPt_mem x) fun u v => hm.apply_curvature_nonneg (Global.chartPt_mem x) (hh x) u v
  have : Global.ricNormSq h x ≤ Global.scal h x ^ 2 / 2 := h2
  linarith

/-- **Growth of the largest scalar curvature.** If `R ≤ K` at time `a`, then
`R ≤ K / (1 - K (t - a))` at the later times `t ≤ 0` with `K (t - a) < 1`. -/
theorem IsKappaSolution.scal_le_div (h : IsKappaSolution κ g) {a t K : ℝ} (hat : a ≤ t)
    (ht : t ≤ 0) (hK : ∀ x, Global.scal (g a) x ≤ K) (hlt : K * (t - a) < 1) (x : M) :
    Global.scal (g t) x ≤ K / (1 - K * (t - a)) := by
  rcases hat.eq_or_lt with rfl | hat'
  · simpa using hK x
  have hK0 : 0 ≤ K := ((h.nonneg a (by linarith)).scal_nonneg x).trans (hK x)
  obtain ⟨K₁, hK₁⟩ := h.bounded
  obtain ⟨B, hB⟩ := h.exists_scal_le
  have hI : Icc a t ⊆ Iic (0 : ℝ) := fun s hs => hs.2.trans ht
  have hg := h.flow.mono hI ordConnected_Icc ⟨a, left_mem_Icc.2 hat, t, right_mem_Icc.2 hat,
    hat'.ne⟩
  have hden : ∀ s ∈ Icc a t, 0 < 1 - K * (s - a) := fun s hs => by
    linarith [mul_le_mul_of_nonneg_left (show s - a ≤ t - a by linarith [hs.2]) hK0]
  set φ : ℝ → ℝ := fun s => K / (1 - K * (s - a)) with hφ
  have hφd : ∀ s ∈ Icc a t, HasDerivAt φ (φ s ^ 2) s := fun s hs => by
    refine ((hasDerivAt_const s K).fun_div
      ((((hasDerivAt_id s).sub_const a).const_mul K).const_sub 1) (hden s hs).ne').congr_deriv ?_
    simp only [hφ, id]
    field_simp
    ring
  have hφ0 : ∀ s ∈ Icc a t, 0 ≤ φ s ∧ φ s ≤ φ t := fun s hs =>
    ⟨div_nonneg hK0 (hden s hs).le, div_le_div_of_nonneg_left hK0
      (hden t (right_mem_Icc.2 hat)) (by
        linarith [mul_le_mul_of_nonneg_left (show s - a ≤ t - a by linarith [hs.2]) hK0])⟩
  set v : ℝ → M → ℝ := fun s y => Global.scal (g s) y - φ s
  have hv : ContinuousOn (uncurry v) (Icc a t ×ˢ univ) := by
    have hφc : ContinuousOn φ (Icc a t) := fun s hs =>
      (hφd s hs).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun q : ℝ × M => φ q.1) (Icc a t ×ˢ (univ : Set M)) :=
      hφc.comp continuous_fst.continuousOn fun q hq => hq.1
    exact hg.continuousOn_scal.sub h1
  have hlap : ∀ s y, Global.lap (g s) (v s) y = Global.lap (g s) (Global.scal (g s)) y := by
    intro s y
    have hpd : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) (k : Fin 3),
        Coord.pd k (fun z => f z - c) = Coord.pd k f := fun f c k => by
      funext z
      simp [Coord.pd, fderiv_sub_const]
    show Coord.lap _ (fun z => Global.scal (g s) ((chartAt _ y).symm z) - φ s) _ = _
    simp only [Global.lap, Coord.lap, Coord.hess, hpd, Function.comp_def]
  have key := hg.nonpos_of_isComplete (fun s hs => h.isComplete s (hI hs))
    (fun s hs => (h.nonneg s (hI hs)).ricciTensor_nonneg) (K := K₁ ^ 2)
    (fun s hs y => by
      have h1 := hK₁ s (hI hs) y
      rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
      calc Global.derivSq (g s) 0 y = √(Global.derivSq (g s) 0 y) ^ 2 :=
            (Real.sq_sqrt (Global.derivSq_nonneg _ _ _)).symm
        _ ≤ K₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)
    (v' := fun s y => Global.lap (g s) (Global.scal (g s)) y + 2 * Global.ricNormSq (g s) y -
      φ s ^ 2)
    (B := B) (L := B + φ t) hv
    (fun s _ => ((Global.contMDiff_scal (g s)).sub contMDiff_const).of_le
      (WithTop.coe_le_coe.2 le_top))
    (fun s hs y => by linarith [hB s (hI hs) y, (hφ0 s hs).1])
    (fun s hs y => ((hg.hasDerivWithinAt_scal (Ioc_subset_Icc_self hs) y).mono
      (Icc_subset_Icc le_rfl hs.2)).fun_sub (hφd s (Ioc_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs y hpos => by
      have hs' := Ioc_subset_Icc_self hs
      have h1 := (h.nonneg s (hI hs')).two_mul_ricNormSq_le y
      have h2 : 0 ≤ Global.scal (g s) y - φ s := hpos.le
      have h3 : Global.scal (g s) y + φ s ≤ B + φ t :=
        add_le_add (hB s (hI hs') y) (hφ0 s hs').2
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      rw [hlap]
      linarith)
    (fun y => by simpa [v, hφ] using hK y) (right_mem_Icc.2 hat) x
  simpa [v, hφ] using key

end Riemannian.KappaSolutions

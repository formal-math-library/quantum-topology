/-
The factor of a three-dimensional kappa solution with a potential is a shrinking round surface.
-/
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.LevelSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Surface

/-!
# The round factor

Surface kappa solutions are round, so along a three-dimensional kappa solution with a parallel
potential the scalar curvature is a function `R` of the time alone, with `R' = R²`, and the levels
are compact.  A compact solution with such curvature is collapsed as `t → -∞`, since then `R` times
the volume is constant.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_round_scal`: the function `R`.
* `Riemannian.KappaSolutions.IsKappaSolution.isCompact_level`: the levels are compact.
* `Riemannian.KappaSolutions.IsKappaSolution.false_of_scal_eq`: such a solution is not compact.
-/

open Bundle Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.KappaSolutions

open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {φ : M → ℝ}

/-- **The levels are compact.** -/
theorem IsKappaSolution.isCompact_level (h : IsKappaSolution κ g) (hp : IsParallelPotential g φ)
    (c : ℝ) : IsCompact {x | φ x = c} := by
  obtain ⟨_, _, gS, hS, hc, -⟩ := h.exists_factor (n := 2) hp c
  exact isCompact_iff_compactSpace.2 hS.compactSpace_of_surface

/-- **The scalar curvature.** It depends on the time alone and satisfies `R' = R²`. -/
theorem IsKappaSolution.exists_round_scal (h : IsKappaSolution κ g)
    (hp : IsParallelPotential g φ) :
    ∃ R : ℝ → ℝ, (∀ t ≤ 0, 0 < R t ∧ ∀ x, Global.scal (g t) x = R t) ∧
      ∀ t ≤ 0, HasDerivWithinAt R (R t ^ 2) (Iic 0) t := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨_, _, gS, hS, hc, -, -, hval, hall, -⟩ := h.exists_factor (n := 2) hp (φ x₀)
  set p₀ : {x // φ x = φ x₀} := ⟨x₀, rfl⟩
  refine ⟨fun t => Global.scal (gS t) p₀, ?_⟩
  have hround : ∀ t ≤ 0, ∃ k, 0 < k ∧ ∀ p, Global.scal (gS t) p = 2 * k := fun t ht => by
    obtain ⟨k, hk, hK⟩ := hS.exists_hasConstantCurvature ht
    refine ⟨k, hk, fun p => ?_⟩
    have hm := Global.isMetricOn_chartG (gS t) p
    have hind : LinearIndependent ℝ ![Coord.vec (0 : Fin 2), Coord.vec (1 : Fin 2)] :=
      LinearIndependent.pair_iff.2 fun a b hab =>
        ⟨by simpa using congrArg (fun v : Space 2 => v 0) hab,
          by simpa using congrArg (fun v : Space 2 => v 1) hab⟩
    have h1 := hK _ (chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) p) _ (Global.chartPt_mem p)
      (Coord.vec 0) (Coord.vec 1) hind
    have h2 := Coord.sectionalCurvature_eq_half_scal hm (Global.chartPt_mem p) hind
    have h3 : Coord.scal (Global.chartG (gS t) p) (Global.chartPt p) / 2 = k := h2.symm.trans h1
    show Coord.scal (Global.chartG (gS t) p) (Global.chartPt p) = 2 * k
    linarith
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨k, hk, hK⟩ := hround t ht
    refine ⟨(mul_pos two_pos hk).trans_eq (hK p₀).symm, fun x => ?_⟩
    obtain ⟨p, hp', -⟩ := hall t ht x
    exact hp'.trans ((hK p).trans (hK p₀).symm)
  · obtain ⟨k, hk, hK⟩ := hround t ht
    refine (hS.flow.hasDerivWithinAt_scal (mem_Iic.2 ht) p₀).congr_deriv ?_
    rw [show Global.scal (gS t) = fun _ => 2 * k from funext hK, Global.lap_const,
      Global.ricNormSq_eq_sq_div_two]
    simp only [hK]
    ring

/-- **Collapse.** A kappa solution on a closed three-manifold has no scalar curvature that is
constant in space and satisfies `R' = R²`. -/
theorem IsKappaSolution.false_of_scal_eq [CompactSpace M] (h : IsKappaSolution κ g) {R : ℝ → ℝ}
    (hR : ∀ t ≤ 0, 0 < R t ∧ ∀ x, Global.scal (g t) x = R t)
    (hd : ∀ t ≤ 0, HasDerivWithinAt R (R t ^ 2) (Iic 0) t) : False := by
  set V : ℝ → ℝ := fun t => (Riemannian.volumeMeasure (g t)).real univ
  have hfin := fun t => isFiniteMeasure_volumeMeasure (g t)
  have hV : ∀ t ≤ 0, HasDerivWithinAt V (-(R t * V t)) (Iic 0) t := fun t ht => by
    refine (Global.hasDerivWithinAt_volume h.flow (mem_Iic.2 ht)).congr_deriv ?_
    rw [integral_congr_ae (Eventually.of_forall (hR t ht).2), integral_const, smul_eq_mul]
    ring
  -- `1 / R` decreases with slope one, `R V` is constant
  have hinv : ∀ t ≤ 0, (R t)⁻¹ + t = (R 0)⁻¹ := fun t ht => by
    have := (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (f := fun s => (R s)⁻¹ + s) (fun s hs =>
        (((hd s hs).inv (hR s hs).1.ne').add (hasDerivWithinAt_id s _)).differentiableWithinAt)
      (fun s hs => by
        have h1 : HasDerivWithinAt (fun s => (R s)⁻¹ + s) 0 (Iic 0) s :=
          (((hd s hs).inv (hR s hs).1.ne').add (hasDerivWithinAt_id s _)).congr_deriv
            (by field_simp [(hR s hs).1.ne']; ring)
        ext
        simp [h1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 s hs)])
      ht (self_mem_Iic (a := (0 : ℝ)))
    simpa using this
  have hVR : ∀ t ≤ 0, R t * V t = R 0 * V 0 := fun t ht =>
    (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero (f := fun s => R s * V s)
      (fun s hs => ((hd s hs).mul (hV s hs)).differentiableWithinAt)
      (fun s hs => by
        have h1 : HasDerivWithinAt (fun s => R s * V s) 0 (Iic 0) s :=
          ((hd s hs).mul (hV s hs)).congr_deriv (by ring)
        ext
        simp [h1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 s hs)])
      ht (self_mem_Iic (a := (0 : ℝ)))
  -- noncollapsing at the radius `(√3 R)^{-1/2}`
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have key : ∀ t ≤ 0, κ * (√(√3 * R t))⁻¹ ^ 3 ≤ V t := fun t ht => by
    have hs : 0 < √3 * R t := mul_pos (by positivity) (hR t ht).1
    have h1 := h.noncollapsed t ht x₀ (√(√3 * R t))⁻¹ (inv_pos.2 (Real.sqrt_pos.2 hs)) fun y _ => by
      rw [inv_pow, Real.sq_sqrt hs.le, inv_inv, ← (hR t ht).2 y]
      exact (h.nonneg t ht).curvatureNorm_le y
    have h2 := h1.trans (measure_mono (subset_univ _))
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  -- at a time where `R` is small this fails
  set ε : ℝ := (κ / (√3 * (R 0 * V 0 + 1))) ^ 2 / (√3 + 1)
  have hVR0 : 0 ≤ R 0 * V 0 := mul_nonneg (hR 0 le_rfl).1.le measureReal_nonneg
  have hε : 0 < ε := by
    have := h.kappa_pos
    positivity
  set t : ℝ := min 0 ((R 0)⁻¹ - ε⁻¹)
  have ht : t ≤ 0 := min_le_left _ _
  have hRt : R t ≤ ε := by
    rw [← inv_le_inv₀ hε (hR t ht).1]
    linarith [hinv t ht, min_le_right (0 : ℝ) ((R 0)⁻¹ - ε⁻¹)]
  have hs : 0 < √3 * R t := mul_pos (by positivity) (hR t ht).1
  have h3 := key t ht
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3
  have h4 : κ ≤ √3 * (R 0 * V 0) * √(√3 * R t) := by
    calc κ ≤ V t * √(√3 * R t) ^ 3 := h3
      _ = √3 * (R t * V t) * √(√3 * R t) := by
        rw [show √(√3 * R t) ^ 3 = √(√3 * R t) ^ 2 * √(√3 * R t) by ring, Real.sq_sqrt hs.le]
        ring
      _ = _ := by rw [hVR t ht]
  have h5 : √(√3 * R t) < κ / (√3 * (R 0 * V 0 + 1)) := by
    rw [Real.sqrt_lt' (div_pos h.kappa_pos (by positivity))]
    calc √3 * R t ≤ √3 * ε := by gcongr
      _ < (κ / (√3 * (R 0 * V 0 + 1))) ^ 2 := by
        simp only [ε]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm]
        have := pow_pos (div_pos h.kappa_pos (show 0 < √3 * (R 0 * V 0 + 1) by positivity)) 2
        nlinarith
  rw [lt_div_iff₀ (by positivity)] at h5
  nlinarith [h.kappa_pos, Real.sqrt_nonneg (√3 * R t),
    Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]

end Riemannian.KappaSolutions

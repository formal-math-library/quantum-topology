/-
The edge over a hemisphere.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatFormula
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.FlatComposite
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.HemisphereValue

/-!
# The edge over a hemisphere

For a radial weight and a frame which carries the seam orthogonally to the normal, the universal
edge has half of the total weight over the directions of a hemisphere, on the vectors of the seam.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.integral_universalEdge_hemisphere`
-/

open MeasureTheory Metric Set Filter AngularForm Module
open scoped ContDiff Topology RealInnerProductSpace
open QuantisationTheory.BVBFV.ClusterLimit QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N}

/-- **Half of the weight over a hemisphere.** -/
theorem integral_universalEdge_hemisphere (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hrad : ∀ x y : Coord N, ‖x‖ = ‖y‖ → g x = g y) (hA : A ∈ immersive)
    (horth : ∀ v, v 0 = 0 → ⟪A v, A normalVector⟫ = 0) :
    ∫ θ : EuclideanSpace ℝ (Fin n), universalEdge g A (A (normalVector + seamInclusion θ))
        (fun i => (0, A (seamInclusion (seamFrame i)))) = 2⁻¹ * ∫ x, g x := by
  set δ : Jet (n + 1) N := (A, 0, 0)
  set d : Coord (n + 1) → ℝ := fun b => ∫ x, weight g δ (A b) x
  have hvert : ∀ u (w : Fin (n + 1) → Coord (n + 1)), thomValue g δ u (fun i => (0, A (w i))) =
      (∫ x, weight g δ u x) * (stdBasis (n + 1)).det w := fun u w => by
    rw [thomValue_vertical hg hε (δ := δ) hA, detForm_apply]
  have hpt : ∀ u (w : Fin (n + 1) → Coord (n + 1)),
      universalThom g A u (fun i => (0, A (w i))) =
        (∫ x, weight g δ u x) * (stdBasis (n + 1)).det w := fun u w => by
    rw [← hvert, thomValue_eq_universalThom hg hε (δ := δ) hA rfl]
    simp [δ]
  have hcont : Continuous d := by
    have h : d = fun b => universalThom g A (A b) fun i => (0, A (stdBasis (n + 1) i)) :=
      funext fun b => by rw [hpt, Basis.det_self, mul_one]
    rw [h]
    exact (ContinuousAlternatingMap.apply ℝ ((Coord N →L[ℝ] Coord (n + 1)) × Coord N) ℝ
      _).continuous.comp ((continuous_universalThom hg hε).comp A.continuous)
  have hsupp : HasCompactSupport d := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (‖leftInv A‖ * ε)) fun b hb => ?_
    by_contra h
    refine hb (mem_closedBall_zero_iff.2 ?_)
    have h1 : thomValue g δ (A b) ≠ 0 := fun h0 => h <| by
      have h2 := hvert (A b) (stdBasis (n + 1))
      rw [h0, Basis.det_self, mul_one] at h2
      exact h2.symm
    have h2 : ‖A b‖ ≤ ε := by
      simpa [δ, rangeProj_apply_self hA] using thomValue_ne_zero hε (δ := δ) hA h1
    calc ‖b‖ = ‖leftInv A (A b)‖ := by rw [leftInv_apply_self hA]
      _ ≤ ‖leftInv A‖ * ‖A b‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖leftInv A‖ * ε := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have hinv : ∀ b, d (mirror b) = d b := fun b => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [weight]
    congr 1
    refine hrad _ _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    have hperp : ∀ v, ⟪A v, normalPart δ x⟫ = 0 := fun v =>
      (real_inner_comm _ _).trans (inner_sub_rangeProj hA x v)
    have hsplit : ∀ v : Coord (n + 1), ‖A v‖ ^ 2 =
        (v 0) ^ 2 * ‖A normalVector‖ ^ 2 + ‖A (seamInclusion (horizontal v))‖ ^ 2 := fun v => by
      conv_lhs => rw [eq_height_add_horizontal v, map_add, map_smul]
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm,
        horth _ (seamInclusion_zero _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hh : horizontal (mirror b) = horizontal b := by ext i; simp
    show ‖A (mirror b) - 0 + normalPart δ x‖ ^ 2 = ‖A b - 0 + normalPart δ x‖ ^ 2
    simp only [sub_zero, norm_add_sq_real, hperp]
    rw [hsplit (mirror b), hsplit b, hh, mirror_zero, neg_sq]
  have hray : ∀ θ : EuclideanSpace ℝ (Fin n),
      universalEdge g A (A (normalVector + seamInclusion θ))
          (fun i => (0, A (seamInclusion (seamFrame i)))) =
        ∫ s in Ioi (0 : ℝ), s ^ n * d (s • polarPoint 1 θ) := fun θ => by
    have hp : polarPoint 1 θ = normalVector + seamInclusion θ := by simp [polarPoint]
    rw [universalEdge_apply hg hε hA (by
      rw [rangeProj_apply_self hA]
      refine (map_ne_zero_iff A (injective_of_mem_immersive hA)).2 fun h => ?_
      simpa using congrArg (fun v : Coord (n + 1) => v 0) h)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hw : (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), A (normalVector + seamInclusion θ))
        fun i => ((0 : Coord N →L[ℝ] Coord (n + 1)), s • A (seamInclusion (seamFrame i)))) =
        fun i => (0, A ((Fin.cons (polarPoint 1 θ) fun i => s • seamInclusion (seamFrame i) :
          Fin (n + 1) → Coord (n + 1)) i)) := funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hp]
    have hsc : (Fin.cons (polarPoint 1 θ) fun i => s • seamInclusion (seamFrame i) :
        Fin (n + 1) → Coord (n + 1)) = fun i => (Fin.cons 1 fun _ => s : Fin (n + 1) → ℝ) i •
          (Fin.cons (polarPoint 1 θ) fun i => seamInclusion (EuclideanSpace.single i 1) :
            Fin (n + 1) → Coord (n + 1)) i := funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [seamFrame]
    rw [hw, ← map_smul, hpt, hsc, AlternatingMap.map_smul_univ, det_polarPoint_seamFrame]
    simp [d, hp, Fin.prod_univ_succ, mul_comm]
  simp only [hray]
  rw [← setIntegral_halfSpace_eq hcont hsupp, setIntegral_halfSpace_eq_half hcont hsupp hinv]
  exact congrArg _ (integral_density hg hε (δ := δ) hA)

end QuantisationTheory.BVBFV.CrossPropagator

end

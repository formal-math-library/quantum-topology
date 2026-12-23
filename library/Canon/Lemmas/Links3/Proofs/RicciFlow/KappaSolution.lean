/-
The kappa solutions of the proofs and those of the literature.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.CurvatureOperator
import Canon.Lemmas.Links3.Proofs.Riemannian.CurvatureOperatorAt
import Canon.Lemmas.Links3.Proofs.Riemannian.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.Harnack.Ancient
import Canon.Lemmas.Riemannian.Surgery.Harnack.OperatorNorm
import Canon.Lemmas.Riemannian.Surgery.Harnack.SectionalThree
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Scalar
import Canon.Published3.RicciFlow.KappaSolution

/-!
# Kappa solutions

The proofs ask of a `κ`-solution that its sectional curvatures are nonnegative, that its scalar
curvature is positive somewhere at every time, and that one number bounds its curvature at all
times; the official notion asks for a nonnegative curvature operator, for a scalar curvature that is
positive everywhere, and for bounds of the curvature on compact intervals of time. By Hamilton's
Harnack inequality the scalar curvature does not decrease in time, which gives the common bound, and
by the strong maximum principle it is positive everywhere if it is positive somewhere. So on
connected manifolds up to dimension three the two notions agree, and in every dimension an official
`κ`-solution is one in the sense of the proofs.

## Main results

* `Published3.Links.KappaSolution.isKappaSolution_iff`: the two notions up to dimension three.
* `Published3.Links.KappaSolution.isKappaSolution_iff_and`: in every dimension the official notion
  is that of the proofs with nonnegative curvature operators.
* `Published3.Links.KappaSolution.monotoneOn_scal`: the scalar curvature of an official
  `κ`-solution does not decrease in time.
-/

open Set TensorCalc
open scoped Manifold ContDiff

namespace Published3.Links.KappaSolution

open _root_.Riemannian

section Coordinates

variable {n : ℕ} {m : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ}
  {U : Set (Coord.Space n)} {y : Coord.Space n}

/-- The quadratic form of the curvature operator at a simple bivector. -/
theorem quadForm_rmComp (h : IsMetricOn m U) (hy : y ∈ U) (u v : Coord.Space n) :
    quadForm (fun i j k l => Coord.rmComp m ![i, j, k, l] y) (fun i j => u i * v j - u j * v i) =
      4 * m y (curvature m y u v v) u := by
  have hop := Coord.isOperator_rmComp h hy
  rw [hop.quadForm_simple u v]
  congr 1
  conv_rhs => rw [← curvatureLM_apply h hy, ← Coord.sum_smul_vec u, ← Coord.sum_smul_vec v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hop.pair i j k l, hop.antisymm k l, hop.antisymm_right l k]
  simp only [curvatureLM_apply, Coord.rmComp_eq, Matrix.cons_val]
  ring

end Coordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The curvature operator of the proofs is nonnegative exactly when the official one is. -/
theorem isNonnegOperator_curvatureOperator_iff {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)} {x : M} :
    IsNonnegOperator (Global.curvatureOperator g x) ↔
      Riemannian.IsNonnegCurvatureOperator (Riemannian.curvatureOperatorAt g x) := by
  rw [CurvatureOperator.isNonnegOperator_iff]
  exact iff_of_eq (congrArg _ (funext fun I => CurvatureOperator.curvatureOperator_eq g x _ _ _ _))

/-- A nonnegative curvature operator has nonnegative sectional curvatures. -/
theorem hasNonnegSectionalCurvature {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)}
    (h : ∀ x, Riemannian.IsNonnegCurvatureOperator (Riemannian.curvatureOperatorAt g x)) :
    KappaSolutions.HasNonnegSectionalCurvature g := fun x u v huv => by
  have hm := Global.isMetricOn_chartG g x
  have hy := Global.chartPt_mem (n := n) x
  have h1 := (isNonnegOperator_curvatureOperator_iff.2 (h x)).nonneg
    (fun i j => u i * v j - u j * v i) fun i j => by ring
  rw [sectionalCurvature, hm.apply_curvature_swap hy, neg_neg]
  refine div_nonneg ?_ (gram_pos _ (hm.symm _) (hm.pos _ hy) huv).le
  exact nonneg_of_mul_nonneg_right ((quadForm_rmComp hm hy u v).symm ▸ h1) four_pos

variable [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The slices are noncollapsed on all scales in the two senses at once. -/
theorem isNoncollapsed_iff {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)} :
    (∀ ρ, RicciFlow.IsNoncollapsed g κ ρ) ↔ ∀ (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) →
        ENNReal.ofReal (κ * r ^ n) ≤ _root_.Riemannian.volumeMeasure g (ball g x r) := by
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  exact ⟨fun h x r hr => h r x r hr le_rfl, fun h _ x r hr _ => h x r hr⟩

section Monotone

variable [T2Space M]

omit [MeasurableSpace M] [BorelSpace M]

/-- **Hamilton's Harnack inequality**: the scalar curvature of an official `κ`-solution does not
decrease in time. -/
theorem monotoneOn_scal (h : RicciFlow.IsKappaSolution κ g) (x : M) :
    MonotoneOn (fun t => Global.scal (g t) x) (Iic 0) := by
  have := h.connectedSpace
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
    (fun _ ht => (h.isRicciFlowOn.hasDerivWithinAt_scal ht x).continuousWithinAt)
    (fun _ ht => (h.isRicciFlowOn.hasDerivWithinAt_scal (interior_subset ht) x).mono
      interior_subset) fun t ht => ?_
  replace ht : t ≤ 0 := interior_subset (s := Iic (0 : ℝ)) ht
  have hlim : Filter.Tendsto (fun s : ℝ => Global.lap (g t) (Global.scal (g t)) x +
      2 * Global.ricNormSq (g t) x + Global.scal (g t) x / s) Filter.atTop
      (nhds (Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x + 0)) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).const_add _
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with s hs
  have hsub : Icc (t - s) t ⊆ Iic 0 := fun r hr => hr.2.trans ht
  obtain ⟨C, hC⟩ := h.hasBoundedCurvature _ hsub isCompact_Icc
  have h1 := Global.trace_harnack_of_nonneg (h.isRicciFlowOn.mono hsub ordConnected_Icc
    (nontrivial_of_lt (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (sub_lt_self t hs))) (fun r hr => h.isComplete r (hsub hr)) hC
    (fun r hr y => isNonnegOperator_curvatureOperator_iff.2
      (h.isNonnegCurvatureOperator r (hsub hr) y)) (right_mem_Ioc.2 (sub_lt_self t hs)) x 0
  simpa using h1

/-- The curvature of an official `κ`-solution is bounded by one number at all times. -/
theorem exists_curvatureNorm_le (h : RicciFlow.IsKappaSolution κ g) :
    ∃ C, ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ C := by
  obtain ⟨C, hC⟩ := h.hasBoundedCurvature {0} (by simp) isCompact_singleton
  refine ⟨n ^ 2 * C, fun t ht x => ?_⟩
  calc curvatureNorm (g t) x ≤ Global.scal (g t) x :=
        Global.curvatureNorm_le_scal (isNonnegOperator_curvatureOperator_iff.2
          (h.isNonnegCurvatureOperator t ht x))
    _ ≤ Global.scal (g 0) x := monotoneOn_scal h x ht self_mem_Iic ht
    _ ≤ n ^ 2 * curvatureNorm (g 0) x := (le_abs_self _).trans
        (Coord.abs_scal_le (Global.isMetricOn_chartG (g 0) x) (Global.chartPt_mem x))
    _ ≤ n ^ 2 * C := mul_le_mul_of_nonneg_left (hC 0 rfl x) (sq_nonneg _)

end Monotone

/-- **An official `κ`-solution is one in the sense of the proofs**, in every dimension. -/
theorem isKappaSolution_of_curvatureOperator [T2Space M] (h : RicciFlow.IsKappaSolution κ g) :
    KappaSolutions.IsKappaSolution κ g where
  flow := h.isRicciFlowOn
  isComplete := h.isComplete
  bounded := exists_curvatureNorm_le h
  nonneg t ht := hasNonnegSectionalCurvature (h.isNonnegCurvatureOperator t ht)
  scal_pos t ht :=
    have ⟨x⟩ := h.connectedSpace.toNonempty
    ⟨x, (h.scalarCurvatureAt_pos t ht x).trans_eq (scal_eq_scalarCurvatureAt _ _).symm⟩
  kappa_pos := h.kappa_pos
  noncollapsed t ht := isNoncollapsed_iff.1 (h.isNoncollapsed t ht)

variable [T2Space M] [ConnectedSpace M]

/-- **The official `κ`-solutions are those of the proofs whose curvature operators are
nonnegative**, on connected manifolds of every dimension. -/
theorem isKappaSolution_iff_and : RicciFlow.IsKappaSolution κ g ↔
    KappaSolutions.IsKappaSolution κ g ∧ ∀ t ∈ Iic (0 : ℝ), ∀ x,
      Riemannian.IsNonnegCurvatureOperator (Riemannian.curvatureOperatorAt (g t) x) := by
  refine ⟨fun h => ⟨isKappaSolution_of_curvatureOperator h, h.isNonnegCurvatureOperator⟩,
    fun ⟨h, hop⟩ => ⟨h.kappa_pos, inferInstance, h.flow,
      fun J hJ _ => h.bounded.imp fun C hC t ht => hC t (hJ ht), h.isComplete, hop,
      fun t ht x => ?_, fun t ht => isNoncollapsed_iff.2 (h.noncollapsed t ht)⟩⟩
  have ht1 : t - 1 ≤ 0 := by linarith [mem_Iic.1 ht]
  obtain ⟨y, hy⟩ := h.scal_pos (t - 1) ht1
  rw [← scal_eq_scalarCurvatureAt]
  exact h.flow.scal_pos_of_scal_pos (fun s hs => (h.nonneg s hs).scal_nonneg) ht1 hy ht
    (by linarith) x

/-- **On connected manifolds up to dimension three the two notions of a `κ`-solution agree.** -/
theorem isKappaSolution_iff (hn : n ≤ 3) :
    KappaSolutions.IsKappaSolution κ g ↔ RicciFlow.IsKappaSolution κ g :=
  ⟨fun h => isKappaSolution_iff_and.2 ⟨h, fun t ht x => isNonnegOperator_curvatureOperator_iff.1
    (Global.isNonnegOperator_curvatureOperator_of_le_three hn (h.nonneg t ht x))⟩,
    isKappaSolution_of_curvatureOperator⟩

end Published3.Links.KappaSolution

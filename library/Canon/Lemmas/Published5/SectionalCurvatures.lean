/-
Sectional curvatures of a metric at a point.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# Sectional curvatures at a point

* `Published5.scal_eq_sum_sectionalCurvature`: the scalar curvature is the sum of the sectional
  curvatures of the pairs of vectors of an orthogonal basis.
* `Published5.isCompact_setOf_sectionalCurvature`: the sectional curvatures at a point form a
  compact set.
* `Published5.setOf_sectionalCurvature_eq`: a local isometry preserves the sectional curvatures at a
  point, in all coordinates.
-/

open scoped Manifold ContDiff
open Bundle Module Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The scalar curvature is the sum of the sectional curvatures of the ordered pairs of different
vectors of an orthogonal basis. -/
theorem scal_eq_sum_sectionalCurvature (hg : IsMetricOn g U) (hy : y ∈ U)
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (hb : ∀ i j, i ≠ j → g y (b i) (b j) = 0) :
    Coord.scal g y = ∑ i, ∑ j, if i = j then 0 else sectionalCurvature g y (b i) (b j) := by
  rw [hg.scal_eq_sum hy b hb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg.ricci_eq_sum hy b hb, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hij
  · subst hij
    simp [curvature]
  · rw [sectionalCurvature, hb i j hij, hg.apply_curvature_swap hy, div_div]
    congr 1
    ring

set_option maxSynthPendingDepth 3 in
/-- The sectional curvature of a plane does not depend on the vectors that span it. -/
theorem sectionalCurvature_smul_add (hg : IsMetricOn g U) (hy : y ∈ U) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (c : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    sectionalCurvature g y (a • v) (b • (w + c • v)) = sectionalCurvature g y v w := by
  have h1 : g y (curvature g y v w v) v = 0 := self_eq_neg.1 (hg.apply_curvature_swap hy v w v v)
  have h3 : curvature g y (a • v) (b • (w + c • v)) (a • v) = (a ^ 2 * b) • curvature g y v
    w v := by
    simp only [hg.curvature_eq hy, map_add, map_smul, add_apply, smul_apply]
    module
  have h4 : (g y (a • v) (a • v) * g y (b • (w + c • v)) (b • (w + c • v)) -
      g y (a • v) (b • (w + c • v)) ^ 2) = (a * b) ^ 2 * (g y v v * g y w w - g y v w ^ 2) := by
    simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul, hg.symm y w v]
    ring
  have h5 : g y ((a ^ 2 * b) • curvature g y v w v) (b • (w + c • v)) =
      (a * b) ^ 2 * g y (curvature g y v w v) w := by
    simp only [map_smul, map_add, smul_apply, smul_eq_mul, h1]
    ring
  rw [sectionalCurvature, sectionalCurvature, h3, h4, h5, ← mul_neg,
    mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero ha hb))]

/-- A plane is spanned by orthonormal vectors. -/
theorem exists_orthonormal_sectionalCurvature_eq (hg : IsMetricOn g U) (hy : y ∈ U)
    {v w : EuclideanSpace ℝ (Fin n)} (hvw : LinearIndependent ℝ ![v, w]) :
    ∃ p q, g y p p = 1 ∧ g y q q = 1 ∧ g y p q = 0 ∧
      sectionalCurvature g y p q = sectionalCurvature g y v w := by
  have hv0 := hg.pos y hy v (hvw.ne_zero 0)
  set u := w + (-(g y v w / g y v v)) • v with hu
  have hu0 := hg.pos y hy u fun h => one_ne_zero (LinearIndependent.pair_iff.1 hvw
    (-(g y v w / g y v v)) 1 (by rw [one_smul, add_comm, ← hu, h])).2
  have hvu : g y v u = 0 := by
    rw [hu, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  refine ⟨(√(g y v v))⁻¹ • v, (√(g y u u))⁻¹ • u, ?_, ?_, ?_, sectionalCurvature_smul_add hg hy
    (inv_ne_zero (Real.sqrt_pos.2 hv0).ne') (inv_ne_zero (Real.sqrt_pos.2 hu0).ne') _ v w⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hv0.le, inv_mul_cancel₀ hv0.ne']
  · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hu0.le, inv_mul_cancel₀ hu0.ne']
  · simp only [map_smul, smul_apply, smul_eq_mul, hvu, mul_zero]

set_option maxSynthPendingDepth 3 in
/-- The set of the sectional curvatures of a metric at a point is compact. -/
theorem isCompact_setOf_sectionalCurvature (hg : IsMetricOn g U) (hy : y ∈ U) :
    IsCompact {κ | ∃ v w, LinearIndependent ℝ ![v, w] ∧ sectionalCurvature g y v w = κ} := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g y p.1 p.2 := (g y).continuous₂
  have hc1 : Continuous fun v : EuclideanSpace ℝ (Fin n) => g y v v :=
    hc.comp (continuous_id.prodMk continuous_id)
  obtain ⟨c, hc0, hlo⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_forall_le'
    hc1.continuousOn (a := 0) fun v hv => hg.pos y hy v fun h => by simp [h] at hv
  have hlo' (v : EuclideanSpace ℝ (Fin n)) (hv : g y v v = 1) : ‖v‖ ^ 2 ≤ c⁻¹ := by
    rcases eq_or_ne v 0 with rfl | h0
    · simp [hc0.le]
    have := hlo (‖v‖⁻¹ • v) (by simp [norm_smul, h0])
    simp only [map_smul, smul_apply, smul_eq_mul, hv, mul_one, ← sq, inv_pow] at this
    exact (le_inv_comm₀ hc0 (pow_pos (norm_pos_iff.2 h0) 2)).1 this
  -- the planes are spanned by orthonormal pairs of vectors
  have hS : IsCompact {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      g y p.1 p.1 = 1 ∧ g y p.2 p.2 = 1 ∧ g y p.1 p.2 = 0} := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (hc1.comp continuous_fst)
      continuous_const).inter ((isClosed_eq (hc1.comp continuous_snd) continuous_const).inter
        (isClosed_eq hc continuous_const))) ?_
    refine (Metric.isBounded_closedBall (x := 0) (r := √c⁻¹)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (Real.le_sqrt_of_sq_le (hlo' _ hp.1)) (Real.le_sqrt_of_sq_le (hlo' _ hp.2.1))
  convert hS.image_of_continuousOn (f := fun p => sectionalCurvature g y p.1 p.2) ?_ using 1
  · ext κ
    constructor
    · rintro ⟨v, w, hvw, rfl⟩
      obtain ⟨p, q, h1, h2, h3, h4⟩ := exists_orthonormal_sectionalCurvature_eq hg hy hvw
      exact ⟨(p, q), ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨p.1, p.2, LinearIndependent.pair_iff.2 fun s t hst => ?_, rfl⟩
      have h4 := congrArg (g y p.1) hst
      have h5 := congrArg (g y p.2) hst
      simp only [map_add, map_smul, smul_eq_mul, h1, h2, h3, hg.symm y p.2 p.1, map_zero] at h4 h5
      exact ⟨by linarith, by linarith⟩
  · refine ContinuousOn.congr (f := fun p => -g y (curvature g y p.1 p.2 p.1) p.2)
      (Continuous.continuousOn ?_) fun p ⟨h1, h2, h3⟩ => ?_
    · simp only [hg.curvature_eq hy]
      fun_prop
    · simp only [sectionalCurvature, h1, h2, h3]
      norm_num

/-- The curvature tensor in terms of its components. -/
theorem sum_prod_mul_rmComp (hg : IsMetricOn g U) (hy : y ∈ U)
    (v : Fin 4 → EuclideanSpace ℝ (Fin n)) :
    ∑ I : Fin 4 → Fin n, (∏ s, v s (I s)) * Coord.rmComp g I y =
      g y (curvature g y (v 0) (v 1) (v 2)) (v 3) := by
  have hsum (F : (Fin 4 → Fin n) → ℝ) : ∑ a, F a = ∑ i, ∑ j, ∑ k, ∑ l, F ![i, j, k, l] := by
    simp only [Coord.sum_cons_index, Fintype.sum_unique]
    rfl
  conv_rhs => rw [← Coord.sum_smul_vec (v 0), ← Coord.sum_smul_vec (v 1),
    ← Coord.sum_smul_vec (v 2), ← Coord.sum_smul_vec (v 3)]
  simp only [← curvatureLM_apply hg hy, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [← (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin n))).sum_comp, hsum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [Coord.rmComp_eq, Fin.prod_univ_four, curvatureLM_apply]
  change v 0 l * v 1 k * v 2 j * v 3 i *
    g y (curvature g y (Coord.vec l) (Coord.vec k) (Coord.vec j)) (Coord.vec i) = _
  ring

/-- The sectional curvatures are bounded by the norm of the curvature tensor. -/
theorem sq_sectionalCurvature_le (hg : IsMetricOn g U) (hy : y ∈ U)
    {v w : EuclideanSpace ℝ (Fin n)} (hvw : LinearIndependent ℝ ![v, w]) :
    sectionalCurvature g y v w ^ 2 ≤ curvatureNormSq g y := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := exists_orthonormal_sectionalCurvature_eq hg hy hvw
  have h := Coord.sq_sum_le hg hy (Coord.rmComp g) ![p, q, p, q]
  rw [sum_prod_mul_rmComp hg hy, Fin.prod_univ_four] at h
  rw [Coord.curvatureNormSq_eq_derivSq_zero hg hy, ← h4, sectionalCurvature, h1, h2, h3]
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · change _ = g y (curvature g y p q p) q ^ 2
    norm_num
  · simp [h1, h2]
    rfl

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A local isometry preserves the sectional curvatures at a point, in whatever coordinates. -/
theorem setOf_sectionalCurvature_eq
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {f : N → M} {V : Set N} (hV : IsOpen V) (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f V)
    (hG : ∀ z ∈ V, ∀ v w, g.inner z v w =
      h.inner (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) (mfderiv (𝓡 n) (𝓡 n) f z w))
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))} (he : e ∈ atlas _ N)
    {e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (he' : e' ∈ atlas _ M) {x : N}
    (hx : x ∈ e.source) (hxV : x ∈ V) (hx' : f x ∈ e'.source) :
    {κ | ∃ v w, LinearIndependent ℝ ![v, w] ∧
        sectionalCurvature (chartMetric h.inner e') (e' (f x)) v w = κ} =
      {κ | ∃ v w, LinearIndependent ℝ ![v, w] ∧
        sectionalCurvature (chartMetric g.inner e) (e x) v w = κ} := by
  have hl := e.left_inv hx
  have hm := isMetricOn_chartMetric g he
  have hm' := isMetricOn_chartMetric h he'
  have hex := e.map_source hx
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap (fun z => g.inner z)
    (fun z => h.inner z) he he'
    hex (hl.symm ▸ hx') hV (hl.symm ▸ hxV) hf hG
  have hy : (e' ∘ f ∘ e.symm) (e x) = e' (f x) := congrArg (fun z => e' (f z)) hl
  set L := fderiv ℝ (e' ∘ f ∘ e.symm) (e x) with hL
  have hK (v w : EuclideanSpace ℝ (Fin n)) :
      sectionalCurvature (chartMetric h.inner e') (e' (f x)) (L v) (L w) =
        sectionalCurvature (chartMetric g.inner e) (e x) v w :=
    hy ▸ sectionalCurvature_pullback hm hm' hex (hy ▸ e'.map_source hx')
      (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp v w
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun a ha => by_contra
    fun h0 => by
    refine (hm.pos _ hex a h0).ne' ((hp.self_of_nhds a a).trans ?_)
    rw [← hL, ha, map_zero]
  have hli (v w : EuclideanSpace ℝ (Fin n)) :
      LinearIndependent ℝ ![L v, L w] ↔ LinearIndependent ℝ ![v, w] := by
    rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
    refine forall₂_congr fun s t => ?_
    rw [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff L hinj]
  ext κ
  constructor
  · rintro ⟨v, w, hvw, rfl⟩
    obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective (f := (L : _ →ₗ[ℝ] _)) hinj v
    obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective (f := (L : _ →ₗ[ℝ] _)) hinj w
    exact ⟨v, w, (hli v w).1 hvw, (hK v w).symm⟩
  · rintro ⟨v, w, hvw, rfl⟩
    exact ⟨L v, L w, (hli v w).2 hvw, hK v w⟩

end Published5

/-
The trace-free part of a two-tensor and the Laplacian at a minimum.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Geometrisation.EinsteinThree
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# The inequality `R² ≤ n |Ric|²` and the rigidity case

* `Riemannian.Coord.lap_nonneg_of_isLocalMin`: the Laplacian is nonnegative at a local minimum.
* `Riemannian.Coord.sq_trace_le`: the square of the trace of a symmetric two-tensor is at most `n`
  times its squared norm.
* `Riemannian.Coord.eq_of_sq_trace_eq`: with equality the tensor is a multiple of the metric.
* `Riemannian.Coord.ricci_self_eq_of_sq_scal_eq`: `R² = n |Ric|²` makes the Ricci tensor a multiple
  of the metric.
* `Riemannian.Coord.sectionalCurvature_eq_of_sq_scal_eq`: in dimension three `R² = 3 |Ric|²`
  forces the sectional curvatures `R / 6`.
-/

open Matrix Finset
open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n} {f : Space n → ℝ}

/-- The inverse metric is a positive semidefinite matrix. -/
theorem posSemidef_ginv (hg : IsMetricOn g U) (hy : y ∈ U) :
    (Matrix.of fun i j => ginv g i j y).PosSemidef :=
  (posDef_gram hg hy).inv.posSemidef

/-- The Laplacian of a smooth function is nonnegative at a local minimum. -/
theorem lap_nonneg_of_isLocalMin (hg : IsMetricOn g U) (hy : y ∈ U) (hf : ContDiffAt ℝ 2 f y)
    (hmin : IsLocalMin f y) : 0 ≤ lap g f y := by
  have h0 : fderiv ℝ f y = 0 := hmin.fderiv_eq_zero
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hh : ∀ i j, hess g f i j y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := by
    intro i j
    have e : pd i (pd j f) y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := by
      show fderiv ℝ (fun z => fderiv ℝ f z (vec j)) y (vec i) = _
      rw [(hd.clm_apply (hasFDerivAt_const (vec j) y)).fderiv]
      simp
    have e0 : ∀ k, pd k f y = 0 := fun k => by simp [pd, h0]
    simp [hess, cov1, e, e0]
  simp only [lap, hh]
  exact hmin.sum_mul_fderiv_fderiv_nonneg hf (posSemidef_ginv hg hy) vec

/-- The squared norm of a two-tensor is a sum of squares of linear forms in its components, and
vanishes only for the zero tensor. -/
theorem exists_tensorInner_eq_sum_sq (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ (m : ℕ) (w : Fin m → Fin n → ℝ),
      (∀ i j, ginv g i j y = ∑ a, w a i * w a j) ∧
      ∀ S : Fin n → Fin n → Space n → ℝ,
        tensorInner g S S y = ∑ a, ∑ b, (∑ i, ∑ j, w a i * w b j * S i j y) ^ 2 := by
  obtain ⟨m, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (posSemidef_ginv hg hy)
  have hgi : ∀ i j, ginv g i j y = ∑ a, w a i * w a j := fun i j => by
    have := congrFun (congrFun hw i) j
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  refine ⟨m, w, hgi, fun S => ?_⟩
  have key : ∀ a b, (∑ i, ∑ j, w a i * w b j * S i j y) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, (w a i * w a k) * (w b j * w b l) * (S i j y * S k l y) := by
    intro a b
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp only [key, tensorInner]
  symm
  rw [← Finset.sum_product']
  simp only [sum_comm (s := (univ : Finset (Fin m)) ×ˢ univ)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  rw [hgi, hgi, Finset.sum_mul_sum, sum_mul, Finset.sum_product]
  simp only [sum_mul]

/-- The squared norm of the trace-free part `S - (tr S / n) g` of a two-tensor. -/
theorem tensorInner_traceFree (hg : IsMetricOn g U) (hy : y ∈ U)
    (S : Fin n → Fin n → Space n → ℝ) (c : ℝ) :
    tensorInner g (fun i j z => S i j z - c * gram g z i j)
        (fun i j z => S i j z - c * gram g z i j) y =
      tensorInner g S S y - 2 * c * (∑ i, ∑ j, ginv g i j y * S i j y) + c ^ 2 * n := by
  have hL : ∀ i j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * gram g y k l = ginv g i j y := by
    intro i j
    have : ∀ k, ∑ l, ginv g i k y * ginv g j l y * gram g y k l =
        ginv g i k y * (if k = j then 1 else 0) := by
      intro k
      rw [← sum_gram_mul_ginv hg hy k j, mul_sum]
      exact sum_congr rfl fun l _ => by rw [ginv_symm hg y j l]; ring
    simp [this]
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (S i j y * gram g y k l) =
      ∑ i, ∑ j, ginv g i j y * S i j y := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hL i j, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun l _ => by ring
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (gram g y i j * S k l y) =
      ∑ i, ∑ j, ginv g i j y * S i j y := by
    rw [← h1]
    conv_lhs =>
      rw [sum_comm_cycle]
      enter [2, k]
      rw [sum_comm_cycle]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => ?_
    rw [ginv_symm hg y k i, ginv_symm hg y l j]
    ring
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (gram g y i j * gram g y k l) =
      (n : ℝ) := by
    have : ∀ i j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (gram g y i j * gram g y k l) =
        gram g y i j * ginv g j i y := by
      intro i j
      rw [ginv_symm hg y j i, ← hL i j, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    simp [this, sum_gram_mul_ginv hg hy]
  simp only [tensorInner, sub_mul, mul_sub, sum_sub_distrib]
  have e1 : ∑ i, ∑ j, ∑ k, ∑ l,
      ginv g i k y * ginv g j l y * (c * gram g y i j * S k l y) =
      c * ∑ i, ∑ j, ginv g i j y * S i j y := by
    rw [← h2]
    simp only [mul_sum]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    ring
  have e2 : ∑ i, ∑ j, ∑ k, ∑ l,
      ginv g i k y * ginv g j l y * (S i j y * (c * gram g y k l)) =
      c * ∑ i, ∑ j, ginv g i j y * S i j y := by
    rw [← h1]
    simp only [mul_sum]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    ring
  have e3 : ∑ i, ∑ j, ∑ k, ∑ l,
      ginv g i k y * ginv g j l y * (c * gram g y i j * (c * gram g y k l)) = c ^ 2 * n := by
    rw [← h3]
    simp only [mul_sum]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    ring
  rw [e1, e2, e3]
  ring

/-- The square of the trace of a two-tensor is at most `n` times its squared norm. -/
theorem sq_trace_le (hg : IsMetricOn g U) (hy : y ∈ U) (S : Fin n → Fin n → Space n → ℝ) :
    (∑ i, ∑ j, ginv g i j y * S i j y) ^ 2 ≤ n * tensorInner g S S y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨m, w, -, hsq⟩ := exists_tensorInner_eq_sum_sq hg hy
  set T := ∑ i, ∑ j, ginv g i j y * S i j y
  have h := tensorInner_traceFree hg hy S (T / n)
  rw [hsq] at h
  have h0 : 0 ≤ tensorInner g S S y - 2 * (T / n) * T + (T / n) ^ 2 * n :=
    h ▸ sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
  have e : (n : ℝ) * (tensorInner g S S y - 2 * (T / n) * T + (T / n) ^ 2 * n) =
      n * tensorInner g S S y - T ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hn'.le h0]

/-- If the square of the trace of a two-tensor is `n` times its squared norm, the tensor is
`(tr S / n) g`. -/
theorem eq_of_sq_trace_eq (hg : IsMetricOn g U) (hy : y ∈ U) (S : Fin n → Fin n → Space n → ℝ)
    (h : (∑ i, ∑ j, ginv g i j y * S i j y) ^ 2 = n * tensorInner g S S y) (p q : Fin n) :
    S p q y = (∑ i, ∑ j, ginv g i j y * S i j y) / n * gram g y p q := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos p).ne'
  obtain ⟨m, w, hgi, hsq⟩ := exists_tensorInner_eq_sum_sq hg hy
  set c := (∑ i, ∑ j, ginv g i j y * S i j y) / n with hc
  set T : Fin n → Fin n → Space n → ℝ := fun i j z => S i j z - c * gram g z i j with hT
  have h0 : tensorInner g T T y = 0 := by
    rw [hT, tensorInner_traceFree hg hy S c, hc]
    field_simp
    linarith
  rw [hsq] at h0
  have hA : ∀ a b, ∑ i, ∑ j, w a i * w b j * T i j y = 0 := fun a b => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _).mp h0 a
      (mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp h1 b (mem_univ _))
  -- raise both indices, then lower them again
  have hup : ∀ r s, ∑ i, ∑ j, ginv g r i y * ginv g s j y * T i j y = 0 := by
    intro r s
    calc ∑ i, ∑ j, ginv g r i y * ginv g s j y * T i j y
        = ∑ a, ∑ b, w a r * w b s * ∑ i, ∑ j, w a i * w b j * T i j y := by
          simp only [hgi, mul_sum, sum_mul]
          rw [← Finset.sum_product', ← Finset.sum_product']
          conv_rhs => rw [← Finset.sum_product']
          simp only [← Finset.sum_product']
          refine Finset.sum_bij' (fun x _ => ((x.2, x.1.2 ), x.1.1)) (fun x _ => ((x.2, x.1.2), x.1.1))
            (by simp) (by simp) (by simp) (by simp) ?_
          intros
          ring
      _ = 0 := by simp [hA]
  have key : T p q y = ∑ r, ∑ s, gram g y p r * gram g y q s *
      ∑ i, ∑ j, ginv g r i y * ginv g s j y * T i j y := by
    symm
    calc _ = ∑ i, ∑ j, (∑ r, gram g y p r * ginv g r i y) *
          (∑ s, gram g y q s * ginv g s j y) * T i j y := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm_cycle]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm_cycle]
          exact sum_congr rfl fun j _ =>
            sum_comm.trans (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)
      _ = T p q y := by simp [sum_gram_mul_ginv hg hy]
  simp only [hup, mul_zero, sum_const_zero] at key
  exact sub_eq_zero.mp key

/-- The Ricci tensor of two vectors in terms of its components. -/
theorem ricci_eq_sum_ric (hg : IsMetricOn g U) (hy : y ∈ U) (a b : Space n) :
    ricci g y a b = ∑ i, ∑ j, a i * b j * ric g i j y := by
  have hA : ∀ u : Space n, curvature g y u a b =
      ∑ i, ∑ j, (a i * b j) • curvature g y u (vec i) (vec j) := fun u => by
    conv_lhs => rw [← sum_smul_vec a, ← sum_smul_vec b]
    simp only [hg.curvature_eq hy, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_sum,
      smul_sub, smul_add, ← sum_sub_distrib, ← sum_add_distrib, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    module
  simp only [ricci, hA, ric, riem, mul_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

/-- `R² = n |Ric|²` at a point makes the Ricci tensor there `(R / n) g`. -/
theorem ricci_self_eq_of_sq_scal_eq (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : scal g y ^ 2 = n * tensorInner g (ric g) (ric g) y) (v : Space n) :
    ricci g y v v = scal g y / n * g y v v := by
  have hr : ∀ p q, ric g p q y = scal g y / n * gram g y p q := eq_of_sq_trace_eq hg hy (ric g) h
  rw [ricci_eq_sum_ric hg hy, bilin_eq_sum (g y)]
  simp only [hr, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hv : g y (vec i) v = ∑ j, v j * g y (vec i) (vec j) := by
    conv_lhs => rw [← sum_smul_vec v]
    simp
  rw [hv]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show v i * v j * (scal g y / n * g y (vec i) (vec j)) = _
  ring

/-- In dimension three `R² = 3 |Ric|²` at a point forces every sectional curvature there to be
`R / 6`. -/
theorem sectionalCurvature_eq_of_sq_scal_eq {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {U : Set (Space 3)} {y : Space 3} (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : scal g y ^ 2 = 3 * tensorInner g (ric g) (ric g) y) {u v : Space 3}
    (huv : LinearIndependent ℝ ![u, v]) : sectionalCurvature g y u v = scal g y / 6 := by
  rw [hg.sectionalCurvature_eq_of_ricci_eq hy (l := scal g y / 3) (fun v => ?_) huv]
  · ring
  · simpa using ricci_self_eq_of_sq_scal_eq hg hy (by exact_mod_cast h) v

end Coord

end Riemannian

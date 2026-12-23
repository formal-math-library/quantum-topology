/-
The curvature of a metric in dimension two.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature

/-!
# The curvature of surfaces

In dimension two the curvature tensor is determined by the scalar curvature: `Ric = R/2 g`,
`|Ric|² = R²/2` and `|Rm| = |R|`, in coordinates and on a manifold; every sectional curvature
is `R/2`.
-/

open scoped Manifold ContDiff
open Bundle Module

namespace Riemannian

namespace Coord

variable {g : Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ} {U : Set (Space 2)} {y : Space 2}

/-- An orthonormal frame in which the curvature tensor of a surface is `R/2` times the unit one. -/
theorem exists_frame_curvature (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ (E : Matrix (Fin 2) (Fin 2) ℝ) (b : Basis (Fin 2) ℝ (Space 2)),
      (∀ i j, ginv g i j y = ∑ p, E i p * E j p) ∧ (∀ p, b p = ∑ i, E i p • vec i) ∧
      (∀ p q, g y (b p) (b q) = if p = q then 1 else 0) ∧
      ∀ p q r : Fin 2, curvature g y (b p) (b q) (b r) = (scal g y / 2) •
        ((if q = r then (1 : ℝ) else 0) • b p - (if p = r then (1 : ℝ) else 0) • b q) := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_frame hg hy
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Space 2, ∀ p, e p = ∑ i, E i p • vec i := ⟨_, fun _ => rfl⟩
  have hFE : (F : Matrix (Fin 2) (Fin 2) ℝ) * E = 1 :=
    mul_eq_one_comm.1 (by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using hEF i j)
  have horth : ∀ p q, g y (e p) (e q) = if p = q then 1 else 0 := fun p q => by
    calc g y (e p) (e q) = ∑ i, E i p * ∑ j, E j q * gram g y i j := by
          simp only [he, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, gram,
            Matrix.of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r, (F * E) r p * (F * E) r q := by
          simp only [hF, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
          simp only [Fin.sum_univ_two]
          ring
      _ = _ := by simp [hFE, Matrix.one_apply, eq_comm]
  have hli : LinearIndependent ℝ e := Fintype.linearIndependent_iff.2 fun c hc i => by
    have := congrArg (g y (e i)) hc
    simp only [map_sum, map_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, map_zero] at this
    exact this
  obtain ⟨b, hbi⟩ : ∃ b : Basis (Fin 2) ℝ (Space 2), ∀ p, b p = e p :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun p => by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩
  have hext : ∀ v, v = g y (e 0) v • e 0 + g y (e 1) v • e 1 := fun v => by
    have h2 : ∀ i, g y (e i) v = b.repr v i := fun i => by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hbi, horth, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    conv_lhs => rw [← b.sum_repr v]
    simp [h2, hbi, Fin.sum_univ_two]
  have hanti : ∀ a c d, curvature g y a c d = -curvature g y c a d := fun a c d => by
    simp only [hg.curvature_eq hy]
    abel
  have hswap := hg.apply_curvature_swap hy
  have hpp : ∀ (v d : Space 2), curvature g y v v d = 0 := fun v d => by
    simp only [hg.curvature_eq hy]
    abel
  obtain ⟨K, hK⟩ : ∃ K, g y (curvature g y (e 0) (e 1) (e 1)) (e 0) = K := ⟨_, rfl⟩
  have h01 : ∀ r, curvature g y (e 0) (e 1) (e r) =
      K • ((if (1 : Fin 2) = r then (1 : ℝ) else 0) • e 0 -
        (if (0 : Fin 2) = r then (1 : ℝ) else 0) • e 1) := fun r => by
    have hs : ∀ d, g y (curvature g y (e 0) (e 1) d) d = 0 := fun d => by
      linarith [hswap (e 0) (e 1) d d]
    have h10 : g y (curvature g y (e 0) (e 1) (e 0)) (e 1) = -K := by rw [hswap, hK]
    rw [hext (curvature g y (e 0) (e 1) (e r)), hg.symm y (e 0), hg.symm y (e 1)]
    fin_cases r <;> simp [hs, h10, hK]
  have key : ∀ p q r, curvature g y (e p) (e q) (e r) =
      K • ((if q = r then (1 : ℝ) else 0) • e p - (if p = r then (1 : ℝ) else 0) • e q) := by
    intro p q r
    fin_cases p <;> fin_cases q
    · simp [hpp]
    · exact h01 r
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
      rw [hanti, h01 r, ← smul_neg, neg_sub]
    · simp [hpp]
  have hscal : scal g y = 2 * K := by
    have hric : ∀ j, ricci g y (e j) (e j) = K := fun j => by
      rw [hg.ricci_eq_sum hy b (fun i k hik => by rw [hbi, hbi, horth, if_neg hik])]
      simp only [hbi, Fin.sum_univ_two, key]
      fin_cases j <;> simp [horth]
    have hr : ∀ a c, ric g a c y = ricci g y (vec a) (vec c) := fun _ _ => rfl
    have hexp : ∀ j, ricci g y (e j) (e j) = ∑ a, E a j * ∑ c, E c j * ric g a c y := fun j => by
      simp only [hr, he, ← Plane.ricciLM_apply hg hy, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [scal, sum_frame hE]
    have e0 := hexp 0
    have e1 := hexp 1
    simp only [hric, Fin.sum_univ_two] at e0 e1 ⊢
    linear_combination -e0 - e1
  refine ⟨E, b, hE, fun p => (hbi p).trans (he p), fun p q => by rw [hbi, hbi, horth],
    fun p q r => ?_⟩
  rw [hscal, mul_div_cancel_left₀ K two_ne_zero, hbi, hbi, hbi]
  exact key p q r

/-- On a surface `Ric = R/2 g`. -/
theorem ricci_eq_half_scal_mul (hg : IsMetricOn g U) (hy : y ∈ U) (v w : Space 2) :
    ricci g y v w = scal g y / 2 * g y v w := by
  obtain ⟨E, b, -, -, horth, hC⟩ := exists_frame_curvature hg hy
  suffices h : Plane.ricciLM hg hy = (scal g y / 2) • (g y).toLinearMap₁₂ by
    rw [← Plane.ricciLM_apply hg hy, h]
    rfl
  refine b.ext fun p => b.ext fun q => ?_
  rw [Plane.ricciLM_apply, hg.ricci_eq_sum hy b (fun i k hik => by simp [horth, hik])]
  simp only [Fin.sum_univ_two, hC]
  fin_cases p <;> fin_cases q <;> simp [horth]

/-- On a surface `|Ric|² = R²/2`. -/
theorem tensorInner_ric_self_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    tensorInner g (ric g) (ric g) y = scal g y ^ 2 / 2 := by
  have h : ∀ i j, ric g i j y = scal g y / 2 * gram g y i j := fun i j =>
    ricci_eq_half_scal_mul hg hy (vec i) (vec j)
  have hc : ∀ i l, ∑ j, gram g y i j * ginv g j l y = if i = l then (1 : ℝ) else 0 :=
    sum_gram_mul_ginv hg hy
  calc tensorInner g (ric g) (ric g) y
      = (scal g y / 2) ^ 2 * ∑ i, ∑ k, ginv g i k y *
          ∑ l, (∑ j, gram g y i j * ginv g j l y) * gram g y k l := by
        simp only [tensorInner, h, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (scal g y / 2) ^ 2 * ∑ i : Fin 2, (1 : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simpa using sum_ginv_mul_gram hg hy i i
    _ = _ := by simp; ring

/-- On a surface `|Rm|² = R²`. -/
theorem curvatureNormSq_eq_sq (hg : IsMetricOn g U) (hy : y ∈ U) :
    curvatureNormSq g y = scal g y ^ 2 := by
  obtain ⟨E, b, hE, hb, horth, hC⟩ := exists_frame_curvature hg hy
  set V : Fin 2 → Fin 2 → Fin 2 → Space 2 := fun i j k =>
    curvature g y (vec i) (vec j) (vec k) with hV
  have hlin : ∀ p q r, curvature g y (∑ i, E i p • vec i) (∑ i, E i q • vec i)
      (∑ i, E i r • vec i) = ∑ i, E i p • ∑ j, E j q • ∑ k, E k r • V i j k := fun p q r => by
    simp only [hV, ← curvatureLM_apply hg hy, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring_nf
  have hN : curvatureNormSq g y = ∑ r, ∑ q, ∑ p,
      g y (curvature g y (∑ i, E i p • vec i) (∑ i, E i q • vec i) (∑ i, E i r • vec i))
        (curvature g y (∑ i, E i p • vec i) (∑ i, E i q • vec i) (∑ i, E i r • vec i)) := by
    simp only [hlin]
    set X : Fin 2 → Fin 2 → Fin 2 → Space 2 := fun i j r => ∑ k, E k r • V i j k
    set Y : Fin 2 → Fin 2 → Fin 2 → Space 2 := fun i q r => ∑ j, E j q • X i j r
    have h1 : ∀ i a j b, ∑ k, ∑ c, ginv g k c y * g y (V i j k) (V a b c) =
        ∑ r, g y (X i j r) (X a b r) := fun i a j b =>
      sum_frame_bilin hE (g y) (V i j) (V a b)
    have h2 : ∀ i a, ∑ j, ∑ b, ginv g j b y * ∑ r, g y (X i j r) (X a b r) =
        ∑ r, ∑ q, g y (Y i q r) (Y a q r) := fun i a => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm_cycle]
      exact Finset.sum_congr rfl fun r _ =>
        sum_frame_bilin hE (g y) (fun j => X i j r) (fun b => X a b r)
    show ∑ i, ∑ a, ginv g i a y * ∑ j, ∑ b, ginv g j b y *
      ∑ k, ∑ c, ginv g k c y * g y (V i j k) (V a b c) = _
    simp only [h1]
    simp only [h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun q _ =>
      sum_frame_bilin hE (g y) (fun i => Y i q r) fun i => Y i q r
  rw [hN]
  simp only [← hb, hC, Fin.sum_univ_two]
  simp [horth]
  ring

/-- On a surface the sectional curvature is half the scalar curvature. -/
theorem sectionalCurvature_eq_half_scal
    {m : Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ}
    (hm : IsMetricOn m U) (hy : y ∈ U) {u v : Space 2}
    (huv : LinearIndependent ℝ ![u, v]) : sectionalCurvature m y u v = scal m y / 2 := by
  obtain ⟨E, b, -, -, horth, hC⟩ := exists_frame_curvature hm hy
  have hK : ∀ a c, curvature m y a c a =
      (scal m y / 2) • (m y c a • a - m y a a • c) := by
    intro a c
    rw [← curvatureLM_apply hm hy]
    conv_lhs => rw [← b.sum_repr a, ← b.sum_repr c]
    conv_rhs => rw [← b.sum_repr a, ← b.sum_repr c]
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      curvatureLM_apply hm hy, hC, _root_.add_apply, _root_.smul_apply, smul_eq_mul, horth]
    norm_num
    module
  have hden : 0 < m y u u * m y v v - m y u v ^ 2 := by
    have hvv := hm.pos y hy v (huv.ne_zero 1)
    have hne : m y v v • u - m y u v • v ≠ 0 := fun h => by
      obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 huv (m y v v) (-(m y u v))
        (by rw [neg_smul, ← sub_eq_add_neg, h])
      exact hvv.ne' h1
    have hp := hm.pos y hy _ hne
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      hm.symm y v u] at hp
    nlinarith
  rw [sectionalCurvature, hK]
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hm.symm y v u]
  field_simp
  ring

end Coord

namespace Global

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- On a surface `|Ric|² = R²/2`. -/
theorem ricNormSq_eq_sq_div_two (x : M) : ricNormSq g x = scal g x ^ 2 / 2 :=
  Coord.tensorInner_ric_self_eq (isMetricOn_chartG g x) (chartPt_mem x)

/-- On a surface `|Rm| = |R|`. -/
theorem curvatureNorm_eq_abs_scal (x : M) : curvatureNorm g x = |scal g x| :=
  (congrArg Real.sqrt (Coord.curvatureNormSq_eq_sq (isMetricOn_chartG g x) (chartPt_mem x))).trans
    (Real.sqrt_sq_eq_abs _)

/-- On a surface `Ric = R/2 g`. -/
theorem ricciTensor_eq_half_scal_mul (x : M) (v w : TangentSpace (𝓡 2) x) :
    ricciTensor g x v w = scal g x / 2 * g.inner x v w := by
  refine (Coord.ricci_eq_half_scal_mul (isMetricOn_chartG g x) (chartPt_mem x) v w).trans ?_
  rw [show chartG g x (chartPt x) = g.inner x from LocalModels.chartMetric_chartAt g.inner x]
  rfl

end Global

end Riemannian
